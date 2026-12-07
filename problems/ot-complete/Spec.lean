import CslibFrontier.Crypto.Protocols.MPC.PolyTime

/-!
# Lean Kernel Challenge problem `ot-complete` — SPEC (trusted, locked)

Oblivious transfer is complete for secure multi-party computation in the
semi-honest model: every polynomial-time functionality of `m` parties is
privately computed by a polynomial-time protocol whose only joint resource is
1-out-of-4 oblivious transfer (O. Goldreich, *Foundations of Cryptography,
Volume 2*, Section 7.5.2.4, Theorem 7.5.12, generalizing Theorem 7.3.11; after
Goldreich–Micali–Wigderson 1987 and Kilian 1988).

The statement is copied verbatim from cslib-frontier: the hypotheses and the
conclusion are unchanged. It is written here as a definition of type `Prop`,
so the theorem's binders become `∀`/`→`, and the library's namespace is
replaced by `open` lines. The definitions are imported from the library, not
copied.

Source: cslib-frontier (https://github.com/cslib-community/cslib-frontier),
commit `af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, theorem
`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`
in `CslibFrontier/Crypto/Protocols/MPC/PolyTime.lean` (Copyright (c) 2026
Samuel Schlesinger, released under the Apache 2.0 license).

The setting. A parameter `a : α` (for example a security parameter or an input
length) is encoded as a word by `enc`. For each `a` there are `m` parties;
each holds `n a` input bits and receives `k a` output bits, and the
functionality may use `coins a` random bits. `F` computes the outputs: on
`a` and the word of all input bits followed by the random bits, it returns
the word of all output bits. The hypotheses say that `coins`, `n` and `k`
are computable in polynomial time with unary output and that `F` is
computable in polynomial time.

The conclusion gives a family `C` of Boolean circuits and states that:

1. the code of `C a` is computable from `a` in polynomial time;
2. `C a` computes `F` on the inputs of parameter `a`;
3. for every `a`, the protocol `gmwOT14RandomizedProtocol … (C a)`, which
   evaluates `C a` gate by gate on XOR shares and calls only 1-out-of-4
   oblivious transfer (`ot14World`), privately computes the randomized
   functionality of `F` against every coalition other than the set of all
   parties: the joint distribution of the coalition's views and all outputs
   equals the distribution produced by the simulator `gmwOT14RandomizedSim`
   from the coalition's inputs and outputs (`PerfectSemiHonestPrivateProper`);
4. the protocol family runs in probabilistic polynomial time with oracle
   access to oblivious transfer;
5. for every such coalition the simulator family runs in probabilistic
   polynomial time.

Privacy is perfect: the two distributions are equal. Goldreich's theorem
quantifies over all coalitions; the library proves the case of proper
coalitions and explains in the source why the full coalition is excluded for
randomized functionalities.
-/

section

open Cslib Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Circuits Turing.MultiTapeTM

/-- **Completeness of 1-out-of-4 oblivious transfer** (cslib-frontier,
`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`; Goldreich,
Theorem 7.5.12 for proper coalitions). Every polynomial-time `m`-party randomized functionality
family `F` has a polynomial-time uniform circuit family `C` such that the GMW protocol on `C a`
with ideal 1-out-of-4 oblivious transfer privately computes `F` against every proper coalition,
and the protocols and the coalition simulators run in probabilistic polynomial time. -/
def Statement : Prop :=
  ∀ {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) [NeZero m] {coins n k : α → ℕ} {F : α × List Bool → List Bool},
    ComputableInPolyTime coins enc encUnary →
    ComputableInPolyTime n enc encUnary →
    ComputableInPolyTime k enc encUnary →
    ComputableInPolyTime F (encProd enc encBits) encBits →
    ∃ C : (a : α) → Circuit Boolean.signature (m * n a + coins a) (m * k a),
      ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode ∧
      (∀ a (xr : Fin (m * n a + coins a) → Bool) (j : Fin (m * k a)),
        (C a).eval Boolean.interpretation xr j =
          (F (a, List.ofFn xr)).getD j.val false) ∧
      (∀ a, PerfectSemiHonestPrivateProper
        (gmwOT14RandomizedProtocol m (coins a) (n a) (k a) (C a)) ot14World
        (wordRandomizedFunctionality m coins n k F a)
        (gmwOT14RandomizedSim m (coins a) (n a) (k a) (C a))) ∧
      Protocol.Family.IsOraclePPT enc m n
        (fun a => gmwOT14RandomizedProtocol m (coins a) (n a) (k a) (C a))
        (fun a => encGMWPartyView m (coins a) (n a) (k a) (C a)) (fun _ _ y => List.ofFn y) ∧
      (∀ (I : Finset (Fin m)), I ≠ Finset.univ →
        CoalitionSimulator.Family.IsPPT enc m n k I
          (fun a => encGMWPartyView m (coins a) (n a) (k a) (C a))
          (fun a => gmwOT14RandomizedSim m (coins a) (n a) (k a) (C a) I))

end
