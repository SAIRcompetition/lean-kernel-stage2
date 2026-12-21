# Ramanujan's tau function (`tau`)

*Stage 2 initial problem.*

## Problem Statement

Compute Ramanujan's tau function `τ(n)`, the coefficient of `q^n` in the modular
discriminant

```text
Δ = q ∏_{k ≥ 1} (1 - q^k)^24 = q - 24 q^2 + 252 q^3 - 1472 q^4 + 4830 q^5 - ...
```

The trusted function is `tauSpec` in
[`Spec.lean`](../../evaluation/problems/tau/Spec.lean). It reads `Δ` as a formal
power series over the integers (Mathlib's `PowerSeries ℤ`) and takes the
coefficient of `X^n` in

```text
X * (1 - X)^24 * (1 - X^2)^24 * ... * (1 - X^n)^24
```

The factors with `k > n` do not change this coefficient. In particular
`τ(0) = 0` and `τ(1) = 1`.

## Input

One argument `n : Nat`, the index. The judge calls `impl n` directly; there is
no standard input or input file.

## Output

Return the exact `τ(n)` as an `Int`, without modular reduction. Many values are
negative.

## Examples

| Input `n` | Output `impl n` |
| ---: | ---: |
| 0 | 0 |
| 1 | 1 |
| 2 | -24 |
| 3 | 252 |
| 4 | -1472 |
| 5 | 4830 |
| 10 | -115920 |
| 12 | -370944 |

For `n = 2`, the coefficient of `X^2` in `X (1 - X)^24 (1 - X^2)^24` is the
coefficient of `X` in `(1 - X)^24`, which is `-24`. These examples are not the
hidden plan.

## Constraints and Scoring

The [test plan](../../evaluation/problems/tau/config.json) selects two distinct
inputs per group, for <!-- c:derived.case_count.tau words -->six<!-- /c --> hidden cases:

| Group | Inclusive input range | Hidden cases | Target watchdog per repetition |
| --- | ---: | ---: | ---: |
| T1 | <!-- c:problems.tau.groups.0.sampling.min comma -->10,000<!-- /c -->–<!-- c:problems.tau.groups.0.sampling.max comma -->20,000<!-- /c --> | <!-- c:problems.tau.groups.0.sampling.count -->2<!-- /c --> | <!-- c:problems.tau.groups.0.limits.timeout_seconds s -->30 s<!-- /c --> |
| T2 | <!-- c:problems.tau.groups.1.sampling.min comma -->50,000<!-- /c -->–<!-- c:problems.tau.groups.1.sampling.max comma -->100,000<!-- /c --> | <!-- c:problems.tau.groups.1.sampling.count -->2<!-- /c --> | <!-- c:problems.tau.groups.1.limits.timeout_seconds s -->60 s<!-- /c --> |
| T3 | <!-- c:problems.tau.groups.2.sampling.min comma -->200,000<!-- /c -->–<!-- c:problems.tau.groups.2.sampling.max comma -->400,000<!-- /c --> | <!-- c:problems.tau.groups.2.sampling.count -->2<!-- /c --> | <!-- c:problems.tau.groups.2.limits.timeout_seconds s -->120 s<!-- /c --> |

Each group uses `geometric_range`: two distinct, increasing values with
deterministic <!-- c:problems.tau.groups.0.sampling.jitter percent -->15%<!-- /c --> seed-derived jitter inward from the endpoints. Unseeded local
plans use the endpoints; official values remain hidden during evaluation.

These are the input sizes of the real-time leaderboard. The extended
leaderboard uses larger inputs, whose sizes are not published before the
submission deadline. See [Scoring](README.md#scoring).

Memory: **<!-- c:problems.tau.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with these declarations inside `namespace Submission`:

```text
impl : Nat → Int
impl_correct : ∀ n, impl n = tauSpec n
```

Prove equality for **every `n : Nat`**, including untested values.
This problem uses Mathlib; the permitted modules are the import closure of
`Spec.lean`, which imports `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`,
and the [shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

Start from the [starter](../../problems/tau/Submission.lean). A
[complete example](../../examples/tau/Submission.lean) is also provided.

Install `elan`, Git, and Python 3.9+, then run from the repository root:

```bash
cd problems/tau
python3 setup.py
lake build
```

Setup prepares the pinned dependencies. Edit only `Submission.lean`.
`lake build` checks compilation and proofs, not official acceptance or performance.
See the [participant guide](../../problems/tau/README.md) and
[optional kernel evaluation](../../evaluation/README.md).

## Existing Formalizations

| Item | Library | Link |
| --- | --- | --- |
| Definition | Mathlib | [`ModularForm.discriminant`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ModularForms/Discriminant.lean#L48) |
| Theorem | Mathlib | [`ModularForm.discriminant_eq_q_prod`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ModularForms/Discriminant.lean#L113) |
| Theorem | Mathlib | [`PowerSeries.WithPiTopology.tprod_one_sub_X_pow`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean#L190) |
