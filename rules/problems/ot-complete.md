# Oblivious transfer completeness (`ot-complete`)

*Stage 2 initial problem.*

## Problem Statement

Prove that oblivious transfer is complete for secure multi-party computation
in the semi-honest model (Goldreich, *Foundations of Cryptography, Volume 2*,
Section 7.5.2.4, Theorem 7.5.12, which generalizes the two-party Theorem
7.3.11; after Goldreich, Micali and Wigderson 1987 and Kilian 1988): every
polynomial-time functionality of `m` parties is privately computed by a
polynomial-time protocol whose only joint resource is 1-out-of-4 oblivious
transfer.

In a 1-out-of-4 oblivious transfer the sender holds four bits and the receiver
an index; the receiver learns the bit at its index and nothing else, and the
sender learns nothing. A protocol privately computes a functionality against
a coalition of parties that follow the protocol when everything the coalition
sees can be produced by a simulator from the coalition's inputs and outputs
alone.

The setting is a family of functionalities indexed by a parameter `a` (for
example an input length). The number of parties `m ≥ 1` is the same for the
whole family. For each `a`, each of the `m` parties holds
`n(a)` input bits and receives `k(a)` output bits, and the functionality may
use `coins(a)` random bits. The theorem: if the three lengths and the
function `F` that computes all outputs are computable in polynomial time,
then there is a family of Boolean circuits `C(a)`, constructible in
polynomial time, such that the Goldreich–Micali–Wigderson protocol on `C(a)`,
with ideal 1-out-of-4 oblivious transfer,

1. computes `F`,
2. is perfectly private against every coalition other than the set of all
   parties, and
3. runs in probabilistic polynomial time, as do the simulators.

The statement is fixed and general: every number of parties `m ≥ 1`, every
parameter type and encoding, and every polynomial-time functionality.

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/ot-complete/Spec.lean). It uses Lean
4.37.0 with the pinned libraries cslib-frontier, CSLib and Mathlib.

## The Lean Statement

The statement is copied verbatim from cslib-frontier (see
[Source of the Statement](#source-of-the-statement)). With the docstring
omitted:

```lean
import CslibFrontier.Crypto.Protocols.MPC.PolyTime

section

open Cslib Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Circuits Turing.MultiTapeTM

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
```

The definitions are cslib-frontier's; they are imported, not copied.

**Hypotheses.**

- `enc : α ↪ List Bool` encodes a parameter as a bit string.
  `ComputableInPolyTime f enc enc'` says that a deterministic multi-tape
  Turing machine computes `f` on these encodings in polynomial time.
- `coins`, `n` and `k` are computable in polynomial time with the result in
  unary (`encUnary`), so the three lengths are polynomially bounded.
- `F` is computable in polynomial time. Its input is the parameter with a bit
  string: the `n a` input bits of party `0`, then those of party `1`, and so
  on, followed by the `coins a` random bits. Its result is the bit string of
  all outputs: the output of party `i` is bits `i · k a` to
  `i · k a + k a − 1`. A missing result bit is read as `false` (`getD`).

**Conclusion.** `C a` is a Boolean circuit with `m * n a + coins a` inputs and
`m * k a` outputs.

1. `(C a).code`, the description of the circuit, is computable from `a` in
   polynomial time.
2. `C a` computes `F` at parameter `a`, bit by bit.
3. The protocol privately computes the functionality. The three objects are:
   - `gmwOT14RandomizedProtocol m coins n k C`: the `m` parties share their
     inputs and their coin contributions by XOR, evaluate `C` gate by gate on
     the shares, and reconstruct the outputs. The only interaction besides
     sending shares is the 1-out-of-4 oblivious transfer `ot14Spec`, answered
     by the ideal `ot14World`: the sender submits four bits and receives
     nothing, the receiver submits an index and receives that bit.
   - `wordRandomizedFunctionality m coins n k F a`: the functionality. It
     draws `coins a` uniform bits and gives each party its `k a` output bits
     of `F`.
   - `gmwOT14RandomizedSim m coins n k C I`: the simulator for coalition `I`.
     It receives the inputs and the outputs of the parties in `I` and samples
     their views.

   `PerfectSemiHonestPrivateProper` is the library's definition:

   ```lean
   def PerfectSemiHonestPrivateProper {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
       {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
       (W : MultiOracleWorld spec) (f : Functionality m In Out)
       (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) : Prop :=
     ∀ (I : Finset (Fin m)), I ≠ Finset.univ → ∀ (x : (i : Fin m) → In i),
       ProbComp.eval (idealJoint f I (S I) x) = proto.realJoint W I x
   ```

   `proto.realJoint W I x` is the joint distribution, in a run of the protocol
   on inputs `x`, of the views of the parties in `I` and the outputs of all
   parties. A view is a party's input, its random bits and everything it
   receives. `idealJoint f I (S I) x` draws all outputs `y` from the
   functionality, gives the simulator the inputs and the outputs of `I`, and
   returns the simulated views with `y`. The two distributions are equal.
4. `Protocol.Family.IsOraclePPT`: one probabilistic polynomial-time oracle
   machine, given `a` and all inputs, runs the whole protocol with oracle
   access to oblivious transfer and writes all views and outputs, encoded as
   bit strings (`encGMWPartyView` encodes a view).
5. `CoalitionSimulator.Family.IsPPT`: for every coalition `I` other than the
   set of all parties, one probabilistic polynomial-time machine, given `a`
   and the inputs and outputs of `I`, samples the encoded simulated views.

## Source of the Statement

`Statement` is copied verbatim from cslib-frontier.

| Item | Library | Link |
| --- | --- | --- |
| Statement and proof | cslib-frontier | [`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/PolyTime.lean#L123) |

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the library lemmas and
tactic-generated helpers a proof uses; the closure of `Statement` and the fixed
set form a floor that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.ot-complete.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
You may use the import closure of the module that `Spec.lean` imports, from
the pinned cslib-frontier, CSLib and Mathlib, and no imports outside it.

That closure contains the library's own proof,
`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`.
Citing it is a valid submission; it is the complete example, and it scores
what the example scores. A better score needs a proof that the kernel checks
with less work. The
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/ot-complete/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/ot-complete/Submission.lean) cites the library
theorem.

Install Git, Python 3.9+, and `elan`, then run from the repository root:

```bash
cd problems/ot-complete
python3 setup.py
lake build
```

Setup prepares the pinned dependencies and initially needs network access; it
downloads the complete Mathlib cache. The first `lake build` compiles the CSLib
and cslib-frontier modules that `Spec.lean` imports, which takes several
minutes.
Edit only `Submission.lean`. Warnings are errors in the participant package, so
the starter's `sorry` fails `lake build` until the proof is complete.
`lake build` checks the proof, not official acceptance or score. See the
[participant guide](../../problems/ot-complete/README.md) and
[optional kernel evaluation](../../evaluation/README.md).
