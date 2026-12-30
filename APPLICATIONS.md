# Where to use RoundAudit

[Install and try the probe](README.md#run-the-probe) · [Integrate it into a project](AGENTS.md)

## CPU migration

**Can I reproduce a difference without sharing my model?** Run
`roundaudit-onnx --probe` on both hosts with the same ONNX Runtime build
where possible. Compare each array with `[253, 253]`. A split on the signed
graph gives you a two-input case to send to a runtime maintainer. Include
the unsigned control, CPU features and build details.

[One Xeon](evidence/triplet.json) returned `[128, 253]` on the signed graph.
[Another Xeon](evidence/xeon-vnni.json) and an [M4 Pro](evidence/apple-probe.json)
returned `[253, 253]`. These observations cover one small matrix product.
For model equivalence, compare the actual execution paths on identical data.

## Before deployment

**Which layers should I compare on the target CPU?** Scan a trusted
ONNX export with `roundaudit-onnx model.onnx --require-clear`. Check
[coverage](docs/MODEL.md) first. Use the `index` of each `exposed` node
to locate it in the source graph. Under the assumed pairing, some byte
inputs could push a pair outside signed 16 bits. Your inputs may never do so.

The [exit-code tests](tests/test_onnx.py#L277-L292) distinguish exposed,
unsigned and skipped examples. Only explicit `QLinearConv` and
`QLinearMatMul` count. If coverage is incomplete or `screened` is zero,
the scan cannot clear your signed layers. For quantize/dequantize sequences
inspect the runtime's optimized graph separately.

## Comparison model

**Can I change weight storage while keeping the same centered values?**
For a supported graph with exposed nodes, use
[`--emit`](docs/MODEL.md#make-a-control) to write a separate comparison
model. The [copy and shared-weight tests](tests/test_onnx.py#L294-L316)
check that the source stays intact and other consumers keep their tensors.
The [offset identity](formal/Reach/Pairs.lean#L46-L47) explains why the
centered products agree.

Compare both files on identical inputs. Differences justify inspecting
the execution paths. Re-encoding can change dispatch, so the comparison
alone cannot identify a CPU instruction or certify a replacement model.

## Kernel design

**Can I add two raw products in a signed 16-bit lane?** For signed byte
weights `a,b` and independent unsigned byte inputs, the
[proved condition](formal/Reach/Pairs.lean#L10-L44) is `abs(a+b) <= 128`.
At `(64,64)` the maximum is 32,640. At `(64,65)` it reaches 32,895.
Try [the boundary example](examples/check_export.py) or
[replay the proof](formal/README.md#check-both-projects).

Apply this to the pair the kernel actually adds, before offset correction.
A kernel that widens each product before summing in 32 bits avoids this
particular 16-bit limit.

## Rounding changes

**Can I replace two rounding steps with one?** For a positive Q31 multiplier,
negative shift, output offset and ordered clip bounds, Lean's
[`auditCount`](formal/RoundAudit.lean#L22-L35) counts differences between
[the two integer rules](formal/Rounding.lean#L13-L19) over an inclusive
accumulator interval. A count of zero means they agree throughout it.

Take accumulator 1, multiplier `2^30`, shift −1, offset 0 and output
range 0–255. Rounding a quarter once gives 0. The two stages round a half
to 1 and then another half to 1. That single input rules out the change.
The theorem assumes mathematical integers. Check machine overflow and
the actual tie policy separately.
