# RoundAudit · Why INT8 inference can change across CPUs

Take three weights, all 127. Swap the last two bytes of the input from
`[255, 255, 0]` to `[255, 0, 255]`. The dot product stays at 64,770.
Divide by 256 and round. Both answers should be 253.

On one Xeon, ONNX Runtime 1.32.0 returned **128 and 253**. On Apple silicon
it returned **253 twice**. Try the same test on each side of a CPU migration.
It runs one `QLinearMatMul` and needs no model download. Your model may take
a different path.

## Run the probe

From the repository root, use Python 3.10+ with compatible NumPy, ONNX and
ONNX Runtime wheels. These commands assume a POSIX shell.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install '.[onnx]'
roundaudit-onnx --probe
```

Read the JSON on stdout in input order. Both graphs use unsigned input
and output bytes. The `native` graph stores each weight as a signed byte
127 with zero point 0. The `unsigned` control stores 255 with zero point
128. Subtract the zero point and you get 127 either way. The change in
storage can change which kernel the runtime selects.

| Recorded CPU run | `native` | `unsigned` | `observed_pair_pattern` |
|---|---|---|---|
| [Intel Xeon](evidence/triplet.json) | `[128, 253]` | `[253, 253]` | `true` |
| [Apple M4 Pro](evidence/apple-probe.json) | `[253, 253]` | `[253, 253]` | `false` |

The Xeon result fits an intermediate clamp. The Apple result agrees with
the exact calculation. If you get something else, compare both arrays
with `expected`. A false flag alone can hide other mismatches.
Add `--require-clear` to exit 1 if either array differs from `expected`.
A completed probe otherwise exits 0 even when the answers differ.

Both records use ONNX Runtime 1.32.0 and `CPUExecutionProvider`. The Xeon
ran in a Linux x86-64 VM reporting AVX2 and AVX-512BW with no VNNI feature
visible. The M4 Pro ran macOS 15.4.1 on arm64. These host details come
from the experiment notes. The JSON records the runtime and outputs.
The installation above may resolve a different runtime version.

A third run on a Linux x86-64 VM reporting a 3.10 GHz Intel Xeon with
AVX-512 VNNI visible returned [253 twice](evidence/xeon-vnni.json) for
both graphs. The [changed input](evidence/xeon-vnni-control.json) below
returned 127 twice for each graph. This run used Python 3.12.3 and the
same runtime version and CPU provider. A processor brand alone cannot
predict the outcome.

## Where could 128 come from?

Suppose the kernel adds the first two products and clamps that sum to a
signed 16-bit integer before adding the third product.

Each individual product fits. For example, `255 × 127 = 32,385`. The
**pair sum** `32,385 + 32,385` overflows a signed 16-bit lane. For three
input bytes `x, y, z` the proposed arithmetic is

```text
first_pair  = 127*x + 127*y
accumulator = min(first_pair, 32767) + 127*z
output      = round(accumulator / 256)
```

All three products are nonnegative in this probe. When reading a trace,
check both the pair sum and the value just before division. The JSON
field `math_accumulator` reports the exact mathematical sum. It cannot
tell you which intermediate values the CPU stored.

| Input | First pair | After clamping | Add third product | Divide by 256 and round |
|---|---:|---:|---:|---:|
| `[255, 255, 0]` | 64,770 | 32,767 | 32,767 | 128 |
| `[255, 0, 255]` | 32,385 | 32,385 | 64,770 | 253 |

A final rule that sees only the exact dot product gets 64,770 both times.
It cannot produce two different answers. The [ONNX Runtime quantization
guide](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html)
discusses saturation with `VPMADDUBSW`. We did not trace instructions.
The kernel and cause of the observed split remain open.

Change the inputs to bring both first pairs inside the 16-bit range.

```sh
roundaudit-onnx --probe --input 128 128 0
```

This also runs `[128, 0, 128]`. Both arithmetic rules predict `[127, 127]`.
Passing three bytes to `--input` adds `paired_prediction` to the report.
The pattern flag requires that prediction to differ from `expected`, the
signed result to match the prediction and the unsigned result to match
`expected`.

The [probe](python/roundaudit_onnx.py) builds a 1×3 by 3×1 graph with opset
12, IR 8, input scale 1/256, weight and output scales 1, and input and
output zero points 0. The reference rounds to nearest with ties to even
and clips to 0–255. Both sessions use one intra-op thread and one inter-op
thread. Results apply to this shape, provider, build and process.

## Inspect a model

For a trusted, valid, flat inference graph with embedded dense tensors, run

```sh
roundaudit-onnx model.onnx
roundaudit-onnx model.onnx --emit control.onnx
```

The first command reads the model. The second writes a new comparison
file, shifting signed weights and their zero points by 128 on exposed
nodes. If no nodes match, it exits 2 without creating a file. It refuses
to overwrite an existing file. Compare both graphs on identical inputs
on your target CPU.

For signed weights `a,b` and independent unsigned bytes `u,v`, the raw sum
`a*u + b*v` fits signed 16 bits for every input exactly when `abs(a+b) <= 128`.
The screen assumes this pairing happens before offset correction.
An exposed pair may be unreachable in your graph or invisible after clipping.
See [coverage and exit codes](MODEL.md) before relying on a scan.

## Check the result

Run `python -m unittest discover -s tests -v` after installation. The
[tests](tests/test_onnx.py) exercise the CPU probe, file controls and
all signed weight pairs against the four input corners. The [Lean proofs](formal/README.md)
cover the arithmetic. Runtime behavior, graph parsing and kernel selection
remain outside the proofs.

For a wheel and source archive, install `build` and run `python -m build`.
The wheel installs the Python command. The source archive also contains
the tests, records and Lean projects. [Agent entry points](AGENTS.md).

## Credit and use

Research software by **Nick Oak**, with OpenAI Codex used for research,
implementation, experiments, proof development and drafting. This work
makes no claim of priority or peer review. [Citation](CITATION.cff).

The code is source-available under [PolyForm Noncommercial 1.0.0](LICENSE).
Original explanations use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See [scope, exceptions and separate commercial licensing](NOTICE.md).
For a [commercial software license](https://github.com/btw-research/roundaudit/issues), post only a non-confidential request to connect.
