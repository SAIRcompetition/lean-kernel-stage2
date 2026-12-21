import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Lean Kernel Challenge problem `tau` — SPEC (trusted, locked)

Ramanujan's tau function. `τ(n)` is the coefficient of `q^n` in the modular discriminant

  `Δ = q ∏_{k ≥ 1} (1 - q^k)^24 = q - 24 q^2 + 252 q^3 - 1472 q^4 + 4830 q^5 - ⋯`,

read as a formal power series over `ℤ` (Mathlib's `PowerSeries ℤ`). Mathlib defines `Δ` as a
function on the upper half-plane (`ModularForm.discriminant`, with the product formula
`ModularForm.discriminant_eq_q_prod`) but has no `τ`, so it is defined here.

The factors with `k > n` are `1` modulo `X^(n+1)`, so the product is taken over `k = 1, …, n`.
Without the exponent 24, it has the same coefficients up to `X^n` as Mathlib's formal infinite
product `∏' k, (1 - X ^ (k + 1))`, which Euler's pentagonal number theorem identifies with
`PowerSeries.pentagonalSeries` (`PowerSeries.WithPiTopology.tprod_one_sub_X_pow`,
`PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`). That theorem is in the import closure
of this file.

`tauSpec` is noncomputable: submissions compute `τ(n)` by a kernel-reducible function and prove
it equal to `tauSpec n` for every `n`.
-/

open PowerSeries

/-- Ramanujan's `τ(n)`: the coefficient of `X^n` in `X ∏_{k=1}^{n} (1 - X^k)^24` over `ℤ`. -/
noncomputable def tauSpec (n : ℕ) : ℤ :=
  coeff n (X * ∏ k ∈ Finset.range n, (1 - X ^ (k + 1)) ^ 24 : ℤ⟦X⟧)
