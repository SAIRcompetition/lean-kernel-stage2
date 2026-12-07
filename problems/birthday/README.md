# Birthday bound — participant workspace

Edit `Submission.lean` and prove `theorem main : Statement`. See the
[problem statement](../../rules/problems/birthday.md) for the theorem, the Lean
statement, and scoring.

## Quick start

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.9+. From
the repository root:

```bash
cd problems/birthday
python3 setup.py
lake build
```

Setup prepares the pinned VCVio and Mathlib dependencies and initially needs
network access; it downloads the complete Mathlib cache. The first `lake build`
compiles the VCVio modules that `Spec.lean` imports, which takes a few minutes.
Keep `Spec.lean` and the environment files unchanged; submit only
`Submission.lean`. Warnings are errors in this package, so the starter's `sorry`
makes `lake build` fail until the proof is complete. `lake build` checks the
proof, not official acceptance or score. For optional local evaluation, see the
[evaluator guide](../../evaluation/README.md). A complete example proof is in
[`examples/birthday/Submission.lean`](../../examples/birthday/Submission.lean).
