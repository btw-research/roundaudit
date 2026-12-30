# RoundAudit for tools and agents

Read [the probe contract](README.md). Install with
`python -m pip install '.[onnx]'` in a fresh Python 3.10+ environment.

| Task | Command |
|---|---|
| Observe the CPU result | `roundaudit-onnx --probe` |
| Change the input and compare the two predictions | `roundaudit-onnx --probe --input 128 128 0` |
| Screen a trusted graph | `roundaudit-onnx model.onnx --require-clear` |
| Run the Python tests | `python -m unittest discover -s tests -v` |
| Check the arithmetic | Follow [both Lean audits](formal/README.md) |

Report the CPU, OS, runtime version, provider, inputs, `native`,
`unsigned` and `expected`. Keep observed values separate from hypotheses
about the executing instructions. Preserve the two [original records](evidence/).
Save reruns elsewhere.

Read [model limits](MODEL.md) before scanning. Preserve inputs. Use
`--emit` only for a new comparison copy. Report skipped nodes explicitly.
Keep any models, weights and images outside the repository.
