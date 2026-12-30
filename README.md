# RoundAudit

**RoundAudit is a Python tool for finding 8-bit arithmetic errors in
ONNX Runtime on CPUs.** It checks one matrix multiplication against the
exact answer without needing a model. It can also scan your own INT8
model for layers worth comparing across machines.

## Why this exists

Move an image classifier to a new CPU and it can give the same picture
a different label. **How often?** In [our MobileNet V2 test](evidence/README.md),
an Intel Xeon and an Apple M4 Pro picked different top classes for
**30 of 100 images** despite identical inputs. When we changed the weight
encoding in the Xeon’s copy of the model while keeping the values the
same, the two agreed on all 100. [These counts](evidence/mobilenetv2.csv)
measure agreement on this sample. They don’t tell us which prediction was
correct or how often other models will disagree.

Before debugging every layer, try a calculation whose answer you already
know. [ONNX Runtime documents](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html#when-and-why-do-i-need-to-try-u8u8)
how some CPU instructions can clip an intermediate sum.

RoundAudit multiplies each of three numbers by 127, adds the products,
then divides by 256 and rounds. Both `[255, 255, 0]` and `[255, 0, 255]`
should give **253**. In [one recorded run](evidence/triplet.json), ONNX
Runtime returned **128** for the first input and **253** for the second.

A runtime maintainer can investigate that arithmetic mismatch with just
this program and three bytes of input. Your model stays private. Finding
the cause of a changed prediction still takes a comparison on the model itself.

## What's inside

- The [Python command and library](src/roundaudit_onnx.py) run the test
  and compare the CPU outputs with exact arithmetic.
- The [model scanner](docs/MODEL.md) reads a local model without running it.
  It lists layers where an intermediate sum could overflow and can write
  a separate model for comparison.
- [Recorded runs](#recorded-results) show where the three-byte test differed.
  [Lean 4 proofs](formal/README.md) establish the arithmetic limits and
  when rounding rules disagree. The actual CPU instructions remain unknown.

[Which check fits my problem?](APPLICATIONS.md) · [Integration guide](AGENTS.md)

## Where could 128 come from?

An INT8 model stores numbers in eight bits to save space. A layer can
multiply these small numbers, add the products and scale the result back
down to fit in a byte. The intermediate sums need more room.

Our test multiplies one row by one column (`QLinearMatMul`). The exact
sum is `(255 + 255) × 127 = 64,770` in both cases. The column contains
three identical weights, so the order of the inputs cannot change the sum.

Now suppose the CPU adds the first two products in a signed 16-bit slot.
Its largest value is 32,767. If the CPU clips the pair to that limit
before adding the third product, the order matters.

```text
input           first pair     clamp       add third     ÷ 256, round
[255,255,  0]     64,770   →   32,767   →    32,767   →       128
[255,  0,255]     32,385   →   32,385   →    64,770   →       253
```

Each product fits. Only the first pair in the top row gets clipped.
This explains how the pattern can arise. To establish what ran on a
particular CPU, you would need an instruction trace.

## Run the probe

From the repository root in a POSIX shell, use Python 3.10+ with compatible
NumPy, ONNX and ONNX Runtime wheels.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install '.[onnx]'
roundaudit-onnx --probe
```

Look for three lists of numbers in the JSON output. The entries follow
the input order in the table above.

| Field | What it tells you |
|---|---|
| `expected` | The exact answer for each input, `[253, 253]`. |
| `native` | What the CPU returned with signed weights. |
| `unsigned` | What the CPU returned with the same weights encoded as unsigned bytes. |

The signed version stores 127. The unsigned version stores 255 and
subtracts 128, giving the same weight. Changing the storage can make
the runtime choose a different implementation.

- If both arrays equal `expected` (`[253, 253]`), this test agrees with
  the exact calculation. Check your actual graph next.
- If `native` is `[128, 253]` and `unsigned` is `[253, 253]`, you reproduced
  the pattern above. Save both arrays and the runtime version.
- Report any other mismatch separately. `observed_pair_pattern: false`
  covers these cases too. Add `--require-clear` to exit 1 for any mismatch.

## Inspect a model

For a [CPU migration](APPLICATIONS.md#cpu-migration), compare the probe
on both hosts. To [choose nodes to test](APPLICATIONS.md#before-deployment),
scan a trusted, flat ONNX graph with embedded weights. This reads the
file without running it.

```sh
roundaudit-onnx model.onnx --require-clear
```

Only explicit quantized convolution (`QLinearConv`) and matrix multiplication
(`QLinearMatMul`) nodes are in scope. The pair check needs constant signed
weights. If `complete` is false or `screened` is zero, stop and inspect
[coverage](docs/MODEL.md). Even exit code 0 can mean the graph contained
only unsigned targets.

Otherwise, look up each `exposed` node by its graph index. Compare those
layers on both machines with the same real inputs. A flagged pair could
overflow for *some* inputs. Your data may never trigger it. To test whether
weight storage matters, [make a comparison copy](docs/MODEL.md#make-a-control)
and keep the original intact.

## Recorded results

All three default runs used ONNX Runtime 1.32.0 and `CPUExecutionProvider`.
The exact reference is `[253, 253]` for both storage choices.

| Host | `native` | `unsigned` |
|---|---|---|
| [Xeon, VNNI hidden or absent](evidence/triplet.json) | `[128, 253]` | `[253, 253]` |
| [Xeon, AVX-512 VNNI visible](evidence/xeon-vnni.json) | `[253, 253]` | `[253, 253]` |
| [Apple M4 Pro](evidence/apple-probe.json) | `[253, 253]` | `[253, 253]` |

Run the test on the hosts you plan to use. Save the runtime version and
CPU features alongside each result. Even a perfect match here leaves
other layer shapes and your model’s actual predictions to check.

## When does a pair fit?

For signed byte weights `a,b` and independent unsigned bytes `u,v`,
`a*u + b*v` fits in signed 16 bits for every input exactly when
`abs(a+b) <= 128`. The [Lean proof](formal/Reach/Pairs.lean) also shows
why the exact sum alone cannot recover the paired result on all triples.
The [other proofs](formal/README.md) cover
[rounding disagreements](APPLICATIONS.md#rounding-changes) and reachable sums.

The [runtime guide](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html)
describes saturation with `VPMADDUBSW`. We did not trace instructions.
The probe covers one shape and process. Your model may pack weights
differently, restrict its inputs or hide a difference through clipping.
The proofs cover integer arithmetic. They leave graph parsing and execution
unchecked.

## Check the result

Reduce the first pair to 32,512 so both arithmetic rules agree.

```sh
roundaudit-onnx --probe --input 128 128 0
python -m unittest discover -s tests -v
```

Expect `[127, 127]` for both graphs, as in the [smaller-input control](evidence/xeon-vnni-control.json).
The [tests](tests/test_onnx.py) independently check all 65,536 weight pairs
at the four input corners. Try [the model export example](examples/check_export.py).
[AGENTS.md](AGENTS.md) covers integration, package checks and Lean replay.

## Credit and use

Research software by **Nick Oak**. OpenAI Codex assisted with research,
implementation, experiments, proof development and drafting. No claim
of priority or peer review. [Cite this version](CITATION.cff).

Code and proofs are source-available under [PolyForm Noncommercial 1.0.0](LICENSE).
Original explanations use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See [NOTICE.md](NOTICE.md) for upstream work, records and exceptions.
For a [commercial software license](https://github.com/btw-research/roundaudit/issues),
post only a non-confidential request to connect.
