import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-!
# Lean Kernel Challenge problem `bft` — SPEC (trusted, locked)

Synchronous Byzantine agreement, for any number of processes `n` and any number
of Byzantine faults `t`: for `R ≥ t + 1` rounds, some deterministic protocol on
`n` processes solves Byzantine agreement against `t` faults exactly when
`n ≤ 1` or `n > 3t` (Pease–Shostak–Lamport 1980; Lamport–Shostak–Pease 1982;
Fischer–Lynch–Merritt 1986).

The definitions and the statement are copied verbatim from cslib-frontier
(https://github.com/cslib-community/cslib-frontier, commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`; Copyright (c) 2026 Samuel
Schlesinger, released under the Apache 2.0 license):

* `Cslib.Distributed.Byzantine.Protocol`, `Protocol.state`, `Protocol.decision`,
  `Protocol.SolvesByzantineAgreement` from
  `CslibFrontier/Computability/Distributed/Byzantine/Basic.lean`;
* `Statement` is the statement of
  `Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff` from
  `CslibFrontier/Computability/Distributed/Byzantine/RecursiveOralMessages.lean`.

Two things differ from the source. The module-system keywords (`@[expose]`,
`public section`) are dropped, and the theorem's binders
`(n t : ℕ) {R : ℕ} (hR : t + 1 ≤ R)` become `∀ (n t : ℕ) {R : ℕ}, t + 1 ≤ R →`,
with the equivalence in parentheses (`→` binds tighter than `↔`), because
`Statement` is a definition of type `Prop`. cslib-frontier is not a
dependency: the copied definitions use only Mathlib's `Finset`.
-/

namespace Cslib.Distributed.Byzantine

/-- A deterministic synchronous message-passing protocol on the complete graph of processes `P`.

Process `i` with input bit `b` starts in state `init i b`. In round `r + 1` it sends
`send r i s j` to every process `j` (itself included) and then moves to `update r i s m`, where
`s` is its state and `m j` the message it received from `j`. Its decision in state `s` is
`output i s`. -/
structure Protocol (P State Msg : Type*) where
  /-- The initial state of a process with a given input bit. -/
  init : P → Bool → State
  /-- `send r i s j`: the message process `i` in state `s` sends to `j` in round `r + 1`. -/
  send : ℕ → P → State → P → Msg
  /-- `update r i s m`: the state of `i` after round `r + 1`, where `m j` came from `j`. -/
  update : ℕ → P → State → (P → Msg) → State
  /-- The decision of a process in a given state. -/
  output : P → State → Bool

namespace Protocol

variable {P S M : Type*} [DecidableEq P] (π : Protocol P S M)

/-- The state of process `i` after `r` rounds on inputs `x` when the processes in `F` are
faulty and a faulty `j` sends `adv r j i` to `i` in round `r + 1`. A faulty process's own state
evolves by the protocol, but nobody sees it: only its messages matter. -/
def state (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i => π.update r i (state F adv x r i)
      (fun j => if j ∈ F then adv r j i else π.send r j (state F adv x r j) i)

/-- The decision of process `i` after `R` rounds. -/
def decision (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) (R : ℕ) (i : P) :
    Bool :=
  π.output i (π.state F adv x R i)

/-- `π` solves Byzantine agreement against at most `t` faults in `R` rounds: whenever at most
`t` processes are faulty, whatever they send, the correct processes agree after `R` rounds, and
they decide `v` when all of them have input `v`
[Fischer, Lynch and Merritt, §3][FischerLynchMerritt1985]. -/
structure SolvesByzantineAgreement (t R : ℕ) : Prop where
  /-- Agreement: all correct processes decide the same value. -/
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → Bool),
    ∀ i ∉ F, ∀ j ∉ F, π.decision F adv x R i = π.decision F adv x R j
  /-- Validity: if all correct processes have input `v`, they decide `v`. -/
  validity : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → Bool) (v : Bool),
    (∀ i ∉ F, x i = v) → ∀ i ∉ F, π.decision F adv x R i = v


end Protocol

end Cslib.Distributed.Byzantine

open Cslib.Distributed.Byzantine in
/-- **Byzantine agreement is solvable exactly when `n ≤ 1` or `n > 3t`.** For `R ≥ t + 1`, some
protocol on `n` processes solves Byzantine agreement against `t` faults in `R` rounds exactly when
`n ≤ 1` or `3t < n`. This is the statement of
`Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff` in cslib-frontier. -/
def Statement : Prop :=
  ∀ (n t : ℕ) {R : ℕ}, t + 1 ≤ R →
    ((∃ (S M : Type) (π : Protocol (Fin n) S M), π.SolvesByzantineAgreement t R) ↔
      n ≤ 1 ∨ 3 * t < n)
