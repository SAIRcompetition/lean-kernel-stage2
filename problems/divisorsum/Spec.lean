import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Lean Kernel Challenge problem `divisorsum` — SPEC (trusted, locked)

Dirichlet's divisor summatory function

  D(n) = σ₀(1) + σ₀(2) + ⋯ + σ₀(n),   D(0) = 0,

where σ₀(k) is the number of positive divisors of `k`. Equivalently, D(n) is the
number of pairs `(a, b)` of positive integers with `a * b ≤ n`.

The number of divisors is Mathlib's `ArithmeticFunction.sigma 0`
(`Mathlib/NumberTheory/ArithmeticFunction/Misc.lean`), and the sum is written over
`Finset.Ioc 0 n`, as in Mathlib's `ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div`:
`∑ n ∈ Ioc 0 N, sigma 0 n = ∑ n ∈ Ioc 0 N, (N / n)`.
-/

/-- Dirichlet's divisor summatory function: `σ₀(1) + ⋯ + σ₀(n)`. -/
def divisorSumSpec (n : Nat) : Nat :=
  ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.sigma 0 k
