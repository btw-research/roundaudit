# What the Lean proofs establish

Start with [Pairs.lean](Reach/Pairs.lean). For independent unsigned input
bytes and signed weights, `pair_safe_iff` characterizes when every raw
two-product sum fits signed 16 bits. `offset_recode` proves that adding
128 to a weight and its zero point preserves the centered product.

`three_inputs` computes the exact sums and the two predictions after
clamping the first pair. Neither example lands on a rounding tie.
`no_scalar_repair` rules out reproducing the paired rule from the exact
sum alone on the entire three-byte domain. The function `paired3` uses a
half-up formula. Its tie behavior can differ from nearest-even on other
inputs. These results cannot identify a runtime kernel.

## Check both projects

Use Python 3.10+, Git, and Lean with Lake via elan. Both projects pin
Lean 4.19.0. The second uses Mathlib v4.19.0 and the revisions in its
[manifest](Reach/lake-manifest.json). The first build needs network
access unless dependencies and caches are available. From the repository
root run

```sh
(cd formal/Reach && lake exe cache get)
python formal/check.py
```

The [checker](check.py) builds each project, runs Lean on its audit list
and checks declaration names, order and axiom dependencies. Expect
`Verified 44 declarations` for [core](Verify.lean) and
`Verified 36 declarations` for [Reach](Reach/Verify.lean). Only
`propext`, `Classical.choice` and `Quot.sound` are allowed dependencies.
The lists cover mathematical statements. No model-specific certificates
or trained weights are included.

| Question | Files |
|---|---|
| How many integers give different clipped results under one or two rounding stages? | [Rounding](Rounding.lean), [Kernel](Kernel.lean), [Audit](Audit.lean), [RoundAudit](RoundAudit.lean) |
| How are floor sums, residue counts and first hits calculated? | [Floor](Floor.lean), [Count](Count.lean), [Endpoints](Endpoints.lean) |
| When does a bounded sum fill an interval in a residue class? | [Progressions](Reach/Progressions.lean), [Supply](Reach/Supply.lean) |
| Which ties change the rounded integer? When do neighboring outputs suffice under a given error bound? | [Policies](Reach/Policies.lean), [Bracket](Reach/Bracket.lean) |

These companion results have their own hypotheses. They do not certify
machine overflow behavior, the Python implementation or ONNX Runtime.
