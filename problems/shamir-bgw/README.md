# Shamir sharing and the BGW multiplication gate — participant workspace

Edit `Submission.lean` and prove `theorem main : Statement`. See the
[problem statement](../../rules/problems/shamir-bgw.md) for the theorem, the Lean
statement, and scoring.

## Quick start

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.9+. From
the repository root:

```bash
cd problems/shamir-bgw
python3 setup.py
lake build
```

This package uses Lean 4.37.0; elan installs it on first use. Setup prepares
the pinned cslib-frontier, CSLib and Mathlib dependencies and initially needs
network access; it downloads the complete Mathlib cache. The first `lake build`
compiles the CSLib and cslib-frontier modules that `Spec.lean` imports, which
takes several minutes.
Keep `Spec.lean` and the environment files unchanged; submit only
`Submission.lean`. Warnings are errors in this package, so the starter's `sorry`
makes `lake build` fail until the proof is complete. `lake build` checks the
proof, not official acceptance or score. For optional local evaluation, see the
[evaluator guide](../../evaluation/README.md). A complete example proof is in
[`examples/shamir-bgw/Submission.lean`](../../examples/shamir-bgw/Submission.lean).
