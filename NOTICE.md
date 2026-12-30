# Credit and licensing

RoundAudit is research software by Nick Oak. OpenAI Codex assisted with
research, implementation, experiments, proof development and drafting.

## Software

The original Python, Lean proofs, tests, build configuration, checker and
code snippets in the documentation are source-available under the
[PolyForm Noncommercial License 1.0.0](LICENSE). The terms permit
noncommercial use. They also permit use by charitable organizations,
educational institutions, public research organizations, public safety
or health organizations, environmental protection organizations and
government institutions regardless of funding source or obligations
resulting from funding.

The license includes a patent grant for covered claims the licensor can
license or becomes able to license, subject to its terms, including patent
defense. Pass on the terms or their URL and any required notices when
distributing software. The full license governs.

For a separate commercial software license, open a
[public issue](https://github.com/btw-research/roundaudit/issues) with
only a non-confidential request to connect. Keep private details out of
the issue.

## Explanations and records

Original explanatory prose and tables in this repository are under
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
You may share and adapt them, including commercially. Credit Nick Oak,
link to the source and license, and indicate changes. Code snippets use
the software terms above.

The four JSON files in `evidence/` record numerical observations from
RoundAudit. The [MobileNet V2 comparison](evidence/README.md) reports
results on a sample from [Imagenette](https://github.com/fastai/imagenette).
No exclusive rights are asserted over the underlying facts.

## Upstream work

The probe uses [ONNX](https://onnx.ai/), [ONNX Runtime](https://onnxruntime.ai/),
[NumPy](https://numpy.org/) and [Protocol Buffers](https://protobuf.dev/).
The [runtime quantization guide](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html)
describes the saturation concern. The companion integer rules draw on
[gemmlowp](https://github.com/google/gemmlowp), [TensorFlow Lite](https://github.com/tensorflow/tensorflow)
and [TOSA](https://www.mlplatform.org/tosa/tosa_spec_1_0_2.html).

[Lean](https://lean-lang.org/), [Mathlib](https://github.com/leanprover-community/mathlib4)
and the dependencies listed in the Lake manifest are obtained separately.
All prior rights and upstream terms remain with their respective owners.
These grants cover only original RoundAudit material. No third-party
model, image or trained weight is distributed. No endorsement is implied.
