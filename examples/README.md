# Example submissions

Each problem has one complete example in `<problem>/Submission.lean`: an
implementation and universal proof for a computation problem, a proof of
`Statement` for a proof problem. Examples may exceed performance limits.

| Problem | Example |
| --- | --- |
| [Keccak-256](keccak256/Submission.lean) | The 25 lanes in a structure, with one fused round |
| [Shamir sharing and BGW](shamir-bgw/Submission.lean) | The four library theorems, cited from CSLib and cslib-frontier |
| [Shannon](shannon/Submission.lean) | Finite sums and a pigeonhole bijection |
| [BFT](bft/Submission.lean) | The Fischer–Lynch–Merritt covering argument and the oral-messages protocol `OM(t)`, ported from cslib-frontier |
| [GGM](ggm/Submission.lean) | The library theorem, cited from cslib-frontier |
| [OT completeness](ot-complete/Submission.lean) | The library theorem, cited from cslib-frontier |
| [Birthday bound](birthday/Submission.lean) | VCVio's union-bound induction and cslib-frontier's Maclaurin-type inequality, ported |

## Use an example

Examples are single files, not standalone Lean packages. Back up your work,
then copy an example to `problems/<id>/Submission.lean`. Keep `Spec.lean` and
environment files unchanged and follow the [quick start](../README.md#quick-start).

Or evaluate it without replacing your code, from the repository root:

```bash
bash evaluation/setup.sh --problem keccak256
python3 evaluation/run.py --problem keccak256 --submission examples/keccak256/Submission.lean
```

Replace `keccak256` with your problem ID. This checks correctness and kernel wall time,
not official scores. See [local evaluation](../evaluation/README.md) and
[problem statements](../rules/problems/README.md).
