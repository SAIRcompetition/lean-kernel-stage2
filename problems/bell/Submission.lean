import Spec

namespace Submission

/-- TODO 1: Optimize this implementation. Keep it total and kernel-reducible.
The specification computes `Nat.bell m` exactly, which is hopeless for `m ≈ 10^18`. -/
def impl : Nat → Nat := bellSpec

/-- TODO 2: Prove that `impl n` equals `bellSpec n` for every natural number n.
Keep the theorem statement unchanged. -/
theorem impl_correct : ∀ n, impl n = bellSpec n := fun _ => rfl

end Submission
