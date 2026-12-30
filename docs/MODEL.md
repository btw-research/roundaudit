# What a model scan covers

Run `roundaudit-onnx model.onnx` on a trusted, valid ONNX model. The
[scanner](../src/roundaudit_onnx.py) reads bytes locally and reports JSON.
It does not run the supplied graph. Use a flat inference graph without
external tensors, sparse initializers, nested graphs, local functions,
training metadata or quantization annotations. The scanner rejects these
features and assumes valid shapes and types elsewhere.

Only explicit `QLinearConv` and `QLinearMatMul` nodes count. The scanner
accepts the default domain (`""`) and `"ai.onnx"` for these nodes. Other operator
types, including quantize/dequantize sequences and potential fusions,
are outside the report. The scanner requires constant, non-overridable
initializers for the weights and all three zero points. Activations and
outputs must use unsigned bytes.

| Status | Interpretation |
|---|---|
| `exposed` | At least one assumed pair can exceed signed 16 bits for some input bytes. |
| `within_range` | Every assumed pair fits signed 16 bits. |
| `already_unsigned` | Unsigned weights and weight zero points. No signed pair screen. |
| `depthwise` | One input and output channel per group with multiple groups. Skipped. |
| `unsupported` | A target fails the domain, constant, type, shape or grouping requirements. |

For signed weights the zero point must be zero. Matrix weights are K×N,
paired along K. Ordinary convolution filters are flattened by height,
width and input channel, in that order. Each row starts a new sequence of
disjoint pairs. A leftover product always fits. Opposite signs cannot
exceed the range. For like signs, setting both inputs to 255 attains the
largest absolute sum. The [proof](../formal/Reach/Pairs.lean) gives the
exact condition under these assumptions. Real packing, activation
constraints, clipping and offsets can change what reaches the output.

`complete` requires at least one explicit target and zero skipped targets.
`exposed` counts nodes. Per-node records count pairs and affected output
channels. An empty scope or unsupported node gives exit 2. Other scans
exit 0. Adding `--require-clear` gives exit 2 for any incomplete scope,
then 1 for any exposure, otherwise 0. Argument and file errors exit 2.

## Make a control

`roundaudit-onnx model.onnx --emit control.onnx` uses exclusive creation.
It refuses empty or unsupported scopes. If the selection matches no
signed nodes, the command exits 2 with an error on stderr and creates
no file. The Python function `recode` raises `ValueError` in that case.

The default selection changes only exposed nodes. A model containing
only within-range or skipped depthwise nodes therefore produces no
default control. Use `--selection first` for the first eligible signed
node in graph order or `--selection all` for all eligible signed nodes.
Both include within-range and signed depthwise nodes. A graph with only
unsigned targets has no candidates under any selection.

The new graph keeps scales and preserves centered weights by adding 128
to both the stored weight and its zero point. Other consumers keep their
original tensors. The ONNX checker validates the copy. The JSON describes
the **source** even when writing a control. Review `edited_nodes` and
both SHA-256 values. A strict scan can return a nonzero exit after writing
the copy. Keep the original and measure both on your own inputs.
