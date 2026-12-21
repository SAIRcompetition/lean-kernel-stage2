import Spec

namespace Submission

/-- `sumDiv n m = n / 1 + n / 2 + ⋯ + n / m`. -/
def sumDiv (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumDiv n m + n / (m + 1)

theorem sumDiv_eq (n m : Nat) : sumDiv n m = ∑ k ∈ Finset.Ioc 0 m, n / k := by
  induction m with
  | zero => simp [sumDiv]
  | succ m ih => rw [sumDiv, ih, Finset.sum_Ioc_succ_top (Nat.zero_le m)]

/-- TODO 1: Optimize this implementation, which adds up `n / k` for `1 ≤ k ≤ n`
(Mathlib's `ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div`). Keep it total and
kernel-reducible. -/
def impl (n : Nat) : Nat := sumDiv n n

/-- TODO 2: Prove equality with `divisorSumSpec` for every natural number n.
Keep the theorem statement unchanged. -/
theorem impl_correct : ∀ n, impl n = divisorSumSpec n := by
  intro n
  rw [impl, sumDiv_eq, divisorSumSpec, ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div]

end Submission
