# Working with RoundAudit

A team moving a model to a different CPU needs to know which calculation
changed and what to test next. Aim for the smallest example they can share
without disclosing their model. If the three-byte test already reproduces
the discrepancy they care about, keep the weights private and stop there.

## Choose the question before you run anything

- **Did this CPU disagree with exact arithmetic?** Run the probe. Return
  the input, expected and observed arrays, unsigned control, runtime
  version and host features. A match covers just that operation and shape.
- **Which layers deserve a comparison?** [Scan the export](#integrate-a-model-export)
  locally. Return coverage gaps and graph indices. A possible overflow
  is a reason to measure a layer on real inputs.
- **Did the migration preserve predictions?** Compare the real model on
  identical inputs. In the [MobileNet V2 comparison](evidence/README.md)
  we checked input hashes before counting disagreements. Use your own
  representative inputs and ground truth to measure accuracy.

Start at the repository root. Use [applications](APPLICATIONS.md) to find
the relevant evidence. Keep observed outputs, model risks and theorems
separate in your report.

## Install and establish a baseline

Use a POSIX shell and Python 3.10+ with compatible wheels for NumPy ≥1.24,
ONNX ≥1.18 and ONNX Runtime ≥1.20. Include the `onnx` extra for Python
and CLI use.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install '.[onnx]'
roundaudit-onnx --probe
roundaudit-onnx --probe --input 128 128 0
```

Installation may download dependencies and populate caches. Both probes
build and run graphs in memory and print JSON to stdout.

1. Compare `native` and `unsigned` independently against `expected`, initially
   `[253, 253]`. The [recorded split](evidence/triplet.json) occurred on
   one [host configuration](README.md#recorded-results).
2. `--input U V W` accepts three integers in 0–255 and also runs `U W V`.
   The changed input gives `127 × 256 = 32,512`. Both rules predict
   `[127, 127]`, as in the [control run](evidence/xeon-vnni-control.json).
   A mismatch here needs investigation beyond first-pair saturation.

## Follow the implementation

[`pyproject.toml`](pyproject.toml) maps `roundaudit-onnx` to `main` in
[`src/roundaudit_onnx.py`](src/roundaudit_onnx.py). Import `roundaudit_onnx`
to call these functions directly.

| Call | Input, output and invariant |
|---|---|
| [`triplet()`](src/roundaudit_onnx.py#L180-L205) | Builds one 1×3 by 3×1 `QLinearMatMul`, opset 12, IR 8. Input and output are unsigned bytes with zero point 0. Their scales are 1/256 and 1. Signed weights are 127 with scale 1 and zero point 0. |
| [`probe(first=None)`](src/roundaudit_onnx.py#L208-L258) | Runs that graph and its unsigned control with one intra-op and one inter-op thread on `CPUExecutionProvider`. Returns a dict with arrays in input order. `math_accumulator` is the exact sum, independent of runtime intermediates. |
| [`analyze(model)`](src/roundaudit_onnx.py#L56-L126) | Accepts a trusted ONNX `ModelProto` and returns one record per explicit target with its zero-based graph index. [`pairing(w)`](src/roundaudit_onnx.py#L31-L40) returns a Boolean mask per output and disjoint pair. Widen before addition. A pair is exposed if `abs(a+b) >= 129`. |
| [`summarize(records)`](src/roundaudit_onnx.py#L261-L274) | Returns coverage counts, exposed node count and `nodes`. `complete` requires at least one target and no skipped targets. Unsigned nodes count toward coverage. Only `screened` counts signed nodes checked. |
| [`recode(model, selection="exposed")`](src/roundaudit_onnx.py#L129-L177) | Returns a checked copy and selected indices. Adds 128 to each selected weight and weight zero point, preserving scales and centered products. Shared consumers keep their old tensors. Empty selection or unsupported scope raises `ValueError`. |

The probe divides the exact sum by 256, rounds ties to even and clips to
0–255. Its second prediction clamps the first pair to 32,767 before adding
the third product. Only an explicit input includes `paired_prediction` in
the JSON. `observed_pair_pattern` requires the predictions to differ,
`native` to match the paired one and `unsigned` to match the exact one.
A false flag can hide other mismatches. The [Lean example](formal/Reach/Pairs.lean#L70-L99)
uses half-up rounding without final byte clipping. The two default cases
avoid ties and clipping. Other triples may differ.

## Integrate a model export

Run [the example](examples/check_export.py) without external data.

```sh
python examples/check_export.py
```

```text
(64, 64) -> compare nodes []
(64, 65) -> compare nodes [0]
Unsigned control declined: Need complete coverage and a signed target
```

Increasing one weight by one moves the maximum from `255 × 128 = 32,640`
to `255 × 129 = 32,895`. The example makes a control for the second graph,
checks the source bytes and declines the unsigned control. It writes no files.

In another project's environment, install the checkout with
`python -m pip install '/absolute/path/to/roundaudit[onnx]'`. Adapt
`comparison_for` from the source example and pass your exporter's
`ModelProto`. It returns `(None, [])` when no comparison is needed
or `(control, indices)` for exposed nodes. Keep its coverage check.

For files, run `roundaudit-onnx model.onnx --require-clear` first.
In CI, capture the exit code **and** JSON. Exit 1 can mean a control
would help, so handle it before a shell running with `set -e` exits.
For automation prefer the in-memory example above. It checks coverage
and creates a control from the same input.

Supply a trusted, valid, flat model with embedded dense weights.
Follow the [model contract](docs/MODEL.md) for constants, shapes, domains
and groups. Each output pairs along K for `QLinearMatMul` or in height,
width, channel order for `QLinearConv`. An unpaired product always fits.
Only explicit nodes count. Fusions and quantize/dequantize sequences fall
outside scope. If you need coverage of the whole export, compare the
reported node indices with the targets your exporter intended to test.

- If `complete` is false or `screened` is zero, report the gap. Include
  skipped indices and reasons. Stop this signed-layer comparison.
- With coverage, `exposed` counts candidate nodes. Zero ends this check.
  For a positive count, find `nodes[].index` where `status` is `exposed`.
  Run `roundaudit-onnx model.onnx --emit control.onnx` on the same
  unchanged input to create a comparison model. It refuses an
  existing path or a selection with no eligible nodes. See
  [`first` and `all`](docs/MODEL.md#make-a-control) before changing selection.
- JSON describes the source. Verify `edited_nodes`, `source_sha256` and
  `output_sha256`. Run the original and control with identical inputs in
  your target runtime and compare outputs. Neither scan executes the model.
  A changed output warrants investigation of packing and dispatch.

## Handle failures

| Command | Default status | With `--require-clear` |
|---|---|---|
| Completed probe | 0 | 1 if either array differs from `expected`, otherwise 0 |
| Model scan | 2 for no explicit targets or an unsupported target, otherwise 0 | 2 for incomplete coverage, then 1 for exposure, otherwise 0 |

Read stdout even on nonzero status. Strict mode can return 1 or 2 **after**
writing a control. A skipped depthwise node makes coverage incomplete.
Handled argument, decoding, file, selection and checker errors return 2
with stderr. Treat missing JSON or an unexpected runtime exception as a
failed run. Never accept a result based only on the exit code.

## Verify changes

Keep the CLI name, import path and JSON fields stable. Reinstall after edits.
Update [the tests](tests/test_onnx.py) for changed behavior. They check
every signed pair at four corners, pair order, shared constants, source
preservation and failure exits.

```sh
python -m unittest discover -s tests -v
python -m pip install build
python -m build
python -m tarfile -l dist/roundaudit-0.2.0.tar.gz
python -m zipfile -l dist/roundaudit-0.2.0-py3-none-any.whl
```

Builds can fetch dependencies and write `dist/`, `build/` and package
metadata. Verify the wheel has the module, entry point and notices. The
[source archive](MANIFEST.in) also carries guides, the example, tests,
evidence and both Lean projects. Check the wheel outside the checkout
in a temporary directory.

```sh
(
  set -e
  repo=$PWD
  cd "$(mktemp -d)"
  python3 -m venv verify
  . verify/bin/activate
  python -m pip install "$repo/dist/roundaudit-0.2.0-py3-none-any.whl[onnx]"
  roundaudit-onnx --probe
  roundaudit-onnx --probe --input 128 128 0 --require-clear
  python "$repo/examples/check_export.py"
)
```

For proof changes, use Git and elan with Lean 4.19.0 and Lake. See
[the proof map](formal/README.md) for core [rounding counts](formal/RoundAudit.lean#L22-L35)
and the Reach project's [pair criterion](formal/Reach/Pairs.lean#L10-L44).

```sh
(cd formal/Reach && lake exe cache get)
python formal/check.py
```

Lake may fetch toolchains, Mathlib and caches and write `.lake/` directories
and a core manifest. Expect `Verified 44 declarations` followed by
`Verified 36 declarations`. Preserve [the pinned dependencies](formal/Reach/lake-manifest.json)
and [axiom checks](formal/check.py). Lean does not verify the parser or CPU.

## Report and credit

Record revision, CPU and visible features, OS, package versions, provider,
inputs, both observed arrays, predictions and status. Keep reruns, models,
weights and user data outside the repository. Preserve the four probe
records and [image comparison](evidence/README.md). Identify a runtime instruction only with separate
trace evidence.

Credit Nick Oak and retain the OpenAI Codex disclosure. Follow
[CITATION.cff](CITATION.cff), [NOTICE.md](NOTICE.md) and [LICENSE](LICENSE).
Software and proofs use PolyForm Noncommercial 1.0.0. Original explanations
use CC BY 4.0. Use the [commercial contact](NOTICE.md#software) for separate
software terms.
