import Spec

/-!
# Lean Kernel Challenge problem `bft` — complete example

A complete proof of `Statement` (see `Spec.lean`): for `R ≥ t + 1`, some deterministic
synchronous protocol on `n` processes solves Byzantine agreement against `t` Byzantine faults in
`R` rounds exactly when `n ≤ 1` or `3 * t < n`.

## Source

The proof is ported from cslib-frontier (https://github.com/cslib-community/cslib-frontier,
commit `af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, Apache 2.0 license, author Samuel
Schlesinger), where the statement is
`Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff`. The source files, all under
`CslibFrontier/`, are:

* `Foundations/Data/BitString/Threshold.lean`: `strictMajorityOn` and
  `card_filter_eq_le_half_of_strictMajorityOn_ne`;
* `Foundations/Data/BitString/MajorityVote.lean`: `strictMajorityOn_congr` and
  `strictMajorityOn_eq_of_forall_notMem`;
* `Computability/Distributed/Byzantine/Basic.lean`: `ownInput`,
  `solvesByzantineAgreement_ownInput`, `coverState` and `state_eq_coverState`;
* `Computability/Distributed/Byzantine/NodeBound.lean`:
  `not_solvesByzantineAgreement_of_partition` and `not_solvesByzantineAgreement`;
* `Computability/Distributed/Byzantine/RecursiveOralMessages.lean`: everything from `omResolve`
  to `exists_solvesByzantineAgreement_iff`.

The definitions `Protocol`, `Protocol.state`, `Protocol.decision` and
`Protocol.SolvesByzantineAgreement` are those of `Spec.lean` and are not repeated here.

## Changes made in the port

* The source is written for Lean 4.37.0-rc1 with the module system. This file is a plain file
  for Lean 4.33.1 and Mathlib v4.33.1: the keywords `module`, `public import`, `@[expose]`,
  `public section` and `private` are dropped.
* Everything lives in the namespace `Submission`, in one file whose only import is `Spec`. The
  source declares `ownInput`, `coverState` and the lemmas about them in the namespace
  `Cslib.Distributed.Byzantine.Protocol` and calls them with dot notation (`π.coverState …`).
  Here they are `Submission.coverState` and so on, so `π` is passed as an ordinary argument
  (`coverState π …`), and `Protocol.state`, `Protocol.decision` are written with their prefix.
* The source closes four cardinality goals with the tactic `finset_card` of cslib-frontier
  (`CslibFrontier/Tactic/FinsetCard.lean`), which is not available here. Each call is replaced
  by a direct proof from `List.toFinset_cons`, `Finset.compl_insert`, `Finset.sdiff_insert` and
  the cardinality lemmas for `Finset.erase`, followed by `omega` where arithmetic remains. The
  places are marked with a comment naming `finset_card`: `card_compl_toFinset_cons_le`, and three
  steps in `omResolve_eq_omResolve`.
* `ite_eq_right` is not available in this toolchain; its two uses (`om_state_freeze`,
  `tree_cons`) are `if_neg`.
* The three lemmas that are `private` and undocumented in the source
  (`card_compl_toFinset_cons_le`, `tree_cons`, `omResolve_state_eq_tree`) get a one-line
  docstring.
* Declarations of the source files that the statement does not need are left out
  (`SolvesByzantineAgreement.mono`, the rushing adversary `adaptiveState` and its two lemmas,
  `not_solvesByzantineAgreement_three`, `strictMajorityOn_const`, the threshold functions, and
  the comparison of `om1` with `OM(1)`).

## Outline

* `n ≤ 1`: every process decides its own input, without communication (`ownInput`,
  `solvesByzantineAgreement_ownInput`).
* `2 ≤ n ≤ 3t`: no protocol works, by the covering argument of Fischer, Lynch and Merritt.
  Split the processes into three groups of at most `t` processes, take two copies of the
  network, one with all inputs `0` and one with all inputs `1`, and let the edges between the
  first and the last group cross between the copies. Any two groups that are adjacent in this
  covering network see what they would see in a run of the original network in which the third
  group is faulty and replays the messages of the covering network (`state_eq_coverState`).
  Validity then fixes two decisions, and agreement between them fails
  (`not_solvesByzantineAgreement_of_partition`, `not_solvesByzantineAgreement`).
* `n > 3t`: the oral-messages algorithm `OM(t)` of Lamport, Shostak and Pease, run by every
  process as commander in parallel by exponential information gathering (`om`). Every process
  keeps a tree `List P → Bool` of relayed values and after `t + 1` rounds evaluates it by
  recursive strict majority (`omResolve`). Lemma 1 (`omResolve_eq_of_notMem`) says that every
  correct process obtains the value of a correct commander, and Theorem 1
  (`omResolve_eq_omResolve`) that all correct processes obtain the same value for every
  commander. Together they give validity and agreement (`solvesByzantineAgreement_om`).

The three cases are combined in `exists_solvesByzantineAgreement_iff`, which is `main`.

## References

The docstrings below cite these papers by the keys of the source's bibliography.

* [PeaseShostakLamport1980] M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence
  of faults*, Journal of the ACM 27(2), 1980.
* [LamportShostakPease1982] L. Lamport, R. Shostak, M. Pease, *The Byzantine generals problem*,
  ACM Transactions on Programming Languages and Systems 4(3), 1982.
* [FischerLynchMerritt1985] M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs
  for distributed consensus problems*, PODC 1985; journal version in Distributed Computing 1(1),
  1986.
-/

namespace Submission

open Cslib.Distributed.Byzantine

/-! ## Strict majority votes

From `Foundations/Data/BitString/Threshold.lean` and
`Foundations/Data/BitString/MajorityVote.lean`. -/

section StrictMajority

open Finset

variable {ι : Type*}

/-- Strict majority of the coordinates in `s`, choosing `false` on a tie. -/
def strictMajorityOn (s : Finset ι) (vote : ι → Bool) : Bool :=
  decide (s.card / 2 < (s.filter fun i => vote i).card)

/-- If strict majority is wrong, at most half of the votes are correct. -/
theorem card_filter_eq_le_half_of_strictMajorityOn_ne (s : Finset ι) (vote : ι → Bool)
    (bit : Bool) (h : strictMajorityOn s vote ≠ bit) :
    (s.filter fun i => vote i = bit).card ≤ s.card / 2 := by
  have hsplit := card_filter_add_card_filter_not (s := s) (fun i => vote i = true)
  cases bit with
  | true => simpa [strictMajorityOn] using h
  | false =>
    simp only [Bool.not_eq_true] at hsplit
    have : s.card / 2 < (s.filter fun i => vote i = true).card := by
      simpa [strictMajorityOn] using h
    lia

/-- `strictMajorityOn` depends only on the votes in `s`. -/
theorem strictMajorityOn_congr {s : Finset ι} {f g : ι → Bool} (h : ∀ i ∈ s, f i = g i) :
    strictMajorityOn s f = strictMajorityOn s g := by
  unfold strictMajorityOn
  rw [Finset.filter_congr fun i hi => by rw [h i hi]]

/-- The strict majority of `s` is `v` if every vote in `s` outside `F` is `v` and these votes are
more than half of `s`. -/
theorem strictMajorityOn_eq_of_forall_notMem {s F : Finset ι} {vote : ι → Bool} {v : Bool}
    (hv : ∀ j ∈ s, j ∉ F → vote j = v) (h : s.card / 2 < s.card - F.card) :
    strictMajorityOn s vote = v := by
  classical
  by_contra hne
  have h₁ := card_filter_eq_le_half_of_strictMajorityOn_ne s vote v hne
  have h₂ : s \ F ⊆ s.filter fun j => vote j = v := fun j hj =>
    Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, hv j (Finset.mem_sdiff.1 hj).1
      (Finset.mem_sdiff.1 hj).2⟩
  have h₃ := Finset.card_le_card h₂
  have h₄ := Finset.le_card_sdiff F s
  omega

end StrictMajority

/-! ## The trivial protocol and covering networks

From `Computability/Distributed/Byzantine/Basic.lean`. -/

section Basic

variable {P S M : Type*} [DecidableEq P] (π : Protocol P S M)

/-- The protocol in which every process decides its own input without communicating. -/
def ownInput (P : Type*) : Protocol P Bool Unit where
  init _ b := b
  send _ _ _ _ := ()
  update _ _ s _ := s
  output _ s := s

/-- On at most one process, deciding the own input solves Byzantine agreement against any number
of faults, with any decision round `R`. -/
theorem solvesByzantineAgreement_ownInput {P : Type*} [DecidableEq P] [Subsingleton P]
    (t R : ℕ) : (ownInput P).SolvesByzantineAgreement t R := by
  have hstate : ∀ F adv x r i, (ownInput P).state F adv x r i = x i := by
    intro F adv x r i
    induction r with
    | zero => rfl
    | succ r ih => exact ih
  refine ⟨fun F _ adv x i _ j _ => by rw [Subsingleton.elim i j], fun F _ adv x v hv i hi => ?_⟩
  rw [Protocol.decision, hstate]
  exact hv i hi

/-- The state of node `a` of a covering network after `r` rounds. Node `a` runs the code of
process `label a` on input `input a`, and receives the message of process `j` from node
`nbr a j`, which sends it as `j` would. In the covering networks of interest
`label (nbr a j) = j`, but the definition does not need this. -/
def coverState {N : Type*} (label : N → P) (input : N → Bool) (nbr : N → P → N) :
    ℕ → N → S
  | 0, a => π.init (label a) (input a)
  | r + 1, a => π.update r (label a) (coverState label input nbr r a)
      (fun j => π.send r j (coverState label input nbr r (nbr a j)) (label a))

/-- **The covering lemma.** Suppose that the correct processes embed into a covering network by
`e`, preserving their code, their inputs and their mutual wiring, and that every faulty process
`j` sends to a correct `i` what the neighbour of `e i` standing for `j` sends. Then every correct
process `i` is in the same state as node `e i` after every round. This is the content of the
Locality and Fault axioms of [Fischer, Lynch and Merritt, §2][FischerLynchMerritt1985] in this
model. -/
theorem state_eq_coverState {N : Type*} (label : N → P) (input : N → Bool) (nbr : N → P → N)
    (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) (e : P → N)
    (hlabel : ∀ i ∉ F, label (e i) = i) (hinput : ∀ i ∉ F, input (e i) = x i)
    (hnbr : ∀ i ∉ F, ∀ j ∉ F, nbr (e i) j = e j)
    (hadv : ∀ r, ∀ i ∉ F, ∀ j ∈ F,
      adv r j i = π.send r j (coverState π label input nbr r (nbr (e i) j)) i) :
    ∀ r, ∀ i ∉ F, π.state F adv x r i = coverState π label input nbr r (e i)
  | 0, i, hi => by simp only [Protocol.state, coverState, hlabel i hi, hinput i hi]
  | r + 1, i, hi => by
    simp only [Protocol.state, coverState, hlabel i hi]
    congr 1
    · exact state_eq_coverState label input nbr F adv x e hlabel hinput hnbr hadv r i hi
    · funext j
      split_ifs with hj
      · exact hadv r i hi j hj
      · rw [state_eq_coverState label input nbr F adv x e hlabel hinput hnbr hadv r j hj,
          hnbr i hi j hj]

end Basic

/-! ## The `3t + 1` node bound

From `Computability/Distributed/Byzantine/NodeBound.lean`.

No deterministic synchronous protocol on `n` processes solves Byzantine agreement against `t`
Byzantine faults when `2 ≤ n ≤ 3t`, for any fixed decision round `R`
[Fischer, Lynch and Merritt, Theorem 1 and §3.1][FischerLynchMerritt1985]. The bound was first
proved by [Pease, Shostak and Lamport, §4][PeaseShostakLamport1980] for interactive consistency.

The proof is the covering argument of Fischer, Lynch and Merritt. Split the processes into groups
`A`, `B`, `C` of at most `t` processes each. Take two copies of the network, the first with all
inputs `0` and the second with all inputs `1`, and rewire them so that every edge between `A` and
`C` crosses from one copy to the other; when the groups are single processes this is the hexagon
`A₀ B₀ C₀ A₁ B₁ C₁`. Any two groups of one copy, adjacent in this network, see exactly what they
would see in a run of the original network in which the third group is faulty and replays the
messages of the network (`state_eq_coverState`). With `A` faulty, validity forces `C₀` to decide
`0`; with `C` faulty, `A₁` decides `1`; with `B` faulty, `A₁` and `C₀` are the correct processes
of one run, and agreement fails.

Unlike the paper of Fischer, Lynch and Merritt, the middle group `B` may be empty, so the argument also covers `n = 2`, where
it is the familiar two-process scenario. -/

section NodeBound

variable {P S M : Type*} [DecidableEq P] [Fintype P] (π : Protocol P S M)

/-- **The covering argument** [Fischer, Lynch and Merritt, §3.1][FischerLynchMerritt1985]. If the
processes split, by `g`, into three groups of at most `t` processes, the first containing `a` and
the last containing `c`, then no protocol solves Byzantine agreement against `t` faults, for any
fixed decision round `R`. The middle group may be empty. -/
theorem not_solvesByzantineAgreement_of_partition {t R : ℕ} (g : P → Fin 3)
    (hcard : ∀ k, ({i | g i = k} : Finset P).card ≤ t) {a c : P} (ha : g a = 0) (hc : g c = 2) :
    ¬ π.SolvesByzantineAgreement t R := by
  intro h
  -- The double cover: node `(i, b)` runs process `i` on input `b`, and edges between the first
  -- and the last group cross between the two copies.
  let cross : P → P → Bool := fun i j => decide ((g i = 0 ∧ g j = 2) ∨ (g i = 2 ∧ g j = 0))
  let nbr : P × Bool → P → P × Bool := fun p j => (j, p.2 ^^ cross p.1 j)
  let cover := coverState π Prod.fst Prod.snd nbr
  -- Faulty processes replay the cover to each correct process `i`, placed in copy `σ i`.
  let adv : (P → Bool) → ℕ → P → P → M := fun σ r j i =>
    π.send r j (cover r (nbr (i, σ i) j)) i
  have hmem : ∀ k j, j ∉ ({i | g i = k} : Finset P) ↔ g j ≠ k := by grind
  -- With group `k` faulty, a placement `σ` of the other groups compatible with the wiring makes
  -- every correct process behave as its node of the cover.
  have key : ∀ (k : Fin 3) (σ : P → Bool),
      (∀ i j, g i ≠ k → g j ≠ k → (σ i ^^ cross i j) = σ j) →
      ∀ i, g i ≠ k → π.decision {i | g i = k} (adv σ) σ R i = π.output i (cover R (i, σ i)) := by
    intro k σ hσ i hi
    rw [Protocol.decision,
      state_eq_coverState π Prod.fst Prod.snd nbr _ (adv σ) σ (fun i => (i, σ i))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi j hj => Prod.ext rfl (hσ i j ((hmem k i).1 hi) ((hmem k j).1 hj)))
      (fun _ _ _ _ _ => rfl) R i ((hmem k i).2 hi)]
  have hc₀ : g c ≠ 0 := by rw [hc]; decide
  have ha₂ : g a ≠ 2 := by rw [ha]; decide
  -- `A` faulty, `B` and `C` correct with input `0`: by validity `C₀` decides `0`.
  have h₀ := h.validity _ (hcard 0) (adv fun _ => false) (fun _ => false) false (fun _ _ => rfl)
    c ((hmem 0 c).2 hc₀)
  rw [key 0 _ (fun i j hi hj => by simp only [cross, hi, hj, false_and, and_false, or_self,
    decide_false, Bool.xor_false]) c hc₀] at h₀
  -- `C` faulty, `A` and `B` correct with input `1`: by validity `A₁` decides `1`.
  have h₂ := h.validity _ (hcard 2) (adv fun _ => true) (fun _ => true) true (fun _ _ => rfl)
    a ((hmem 2 a).2 ha₂)
  rw [key 2 _ (fun i j hi hj => by simp only [cross, hi, hj, false_and, and_false, or_self,
    decide_false, Bool.xor_false]) a ha₂] at h₂
  -- `B` faulty, `A` correct in copy `1` and `C` correct in copy `0`: by agreement `A₁` and `C₀`
  -- decide alike.
  have hfin : ∀ u v : Fin 3, u ≠ 1 → v ≠ 1 →
      (decide (u = 0) ^^ decide ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) = decide (v = 0) := by
    decide
  have h₁ := h.agreement _ (hcard 1) (adv fun i => decide (g i = 0)) (fun i => decide (g i = 0))
    a ((hmem 1 a).2 (by rw [ha]; decide)) c ((hmem 1 c).2 (by rw [hc]; decide))
  rw [key 1 _ (fun i j hi hj => hfin _ _ hi hj) a (by rw [ha]; decide),
    key 1 _ (fun i j hi hj => hfin _ _ hi hj) c (by rw [hc]; decide)] at h₁
  simp only [ha, hc, decide_true, show decide ((2 : Fin 3) = 0) = false by decide, h₂, h₀] at h₁
  exact Bool.noConfusion h₁

/-- **No Byzantine agreement with `n ≤ 3t` processes**
[Fischer, Lynch and Merritt, Theorem 1][FischerLynchMerritt1985]: a protocol on `n` processes with
`2 ≤ n ≤ 3t` does not solve Byzantine agreement against `t` faults, for any fixed decision round
`R`. Protocols whose decision round depends on the run are not covered; for finite message types
this loses nothing (König's lemma). The processes `0, …, n - 1` are split by residue modulo `3`,
so that `0` and `1` lie in the first and last group. -/
theorem not_solvesByzantineAgreement {t R : ℕ} (h2 : 2 ≤ Fintype.card P)
    (h3 : Fintype.card P ≤ 3 * t) : ¬ π.SolvesByzantineAgreement t R := by
  let e := Fintype.equivFin P
  let g : P → Fin 3 := fun i => ⟨2 * (e i : ℕ) % 3, Nat.mod_lt _ (by omega)⟩
  refine not_solvesByzantineAgreement_of_partition π g (fun k => ?_)
    (a := e.symm ⟨0, by omega⟩) (c := e.symm ⟨1, by omega⟩) ?_ ?_
  · calc ({i | g i = k} : Finset P).card
        ≤ (Finset.range t).card := Finset.card_le_card_of_injOn (fun i => (e i : ℕ) / 3) ?_ ?_
      _ = t := Finset.card_range t
    · intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := (e i).isLt
      omega
    · intro i hi j hj hij
      apply e.injective
      ext
      have hi' := congrArg Fin.val (Finset.mem_filter.mp hi).2
      have hj' := congrArg Fin.val (Finset.mem_filter.mp hj).2
      dsimp only [g] at hi' hj' hij
      omega
  · simp [g]
  · simp [g]

end NodeBound

/-! ## Oral messages: Byzantine agreement for `n > 3t`

From `Computability/Distributed/Byzantine/RecursiveOralMessages.lean`.

The oral messages algorithm `OM(m)` of [Lamport, Shostak and Pease, §3][LamportShostakPease1982],
run by every process as commander in parallel, solves Byzantine agreement against `t` faults among
`n > 3t` processes in `t + 1` rounds.

`OM(0)`: the commander sends its value to every lieutenant, who uses it. `OM(m + 1)`: the commander
sends its value to every lieutenant; each lieutenant `l` relays the value it received to the other
lieutenants by `OM(m)`; lieutenant `i` takes the strict majority of the value it received from the
commander and the values `OM(m)` gave it for the other lieutenants. Following Lamport, Shostak and
Pease, a recursive instance is named by its *relay path*: the instance at `σ = l :: τ` is the
`OM(·)` instance in which `l` relays the value it obtained in the instance at `τ`, and its
lieutenants are the processes not on `σ`.

`om P t` runs these instances by exponential information gathering. The state of a process is a
tree `List P → Bool`; the entry at the relay path `j :: τ` is written in round `τ.length + 1` with
the entry at `τ` of the tree that `j` sent, and is never changed afterwards. Every process sends its
whole tree every round, so messages are unbounded, as the model allows. After `t + 1` rounds,
`omResolve i (tree of i) t [c]` evaluates `OM(t)` with commander `c` as seen by `i`: at depth `0`
it reads the tree, and at depth `m + 1` it takes the strict majority (ties `false`, the default
order RETREAT) over the processes `l` not on the path of the entry `σ` itself if `l = i`, and of
the value of the subinstance at `l :: σ` otherwise. The decision is the strict majority over all
commanders `c`. A process also obtains its own input through its own instance; for a correct
process this returns its input.

The core results are stated for an arbitrary family of trees `val : P → List P → Bool` that is
*faithful*: a correct `i` holds at `j :: τ` the entry at `τ` of a correct `j`. Runs of `om P t`
give faithful trees (`om_state_cons`, `om_state_freeze`).

* Lemma 1 (`omResolve_eq_of_notMem`): if the commander `j` of the instance at `j :: τ` is correct,
  at most `k` processes off `τ` are faulty and more than `2k + m` processes are off `τ`, then every
  correct process obtains `val j τ` by `OM(m)`.
* Theorem 1 (`omResolve_eq_omResolve`): if `j ∉ τ`, at most `m` processes off `τ` are faulty and
  more than `3m` processes are off `τ`, then all correct processes obtain the same value by
  `OM(m)`.

At the top level `τ = []`: the processes off `τ` are all `n` processes, the generals of the
instance of commander `c`. -/

section OralMessages

open Finset

variable {P : Type*} [Fintype P] [DecidableEq P]

/-! ### `OM(m)` on a tree -/

/-- `omResolve i val m σ`: the value that process `i`, holding the tree `val`, obtains by `OM(m)`
in the instance at the relay path `σ`, whose commander is the head of `σ` and whose lieutenants
are the processes not on `σ` [Lamport, Shostak and Pease, §3][LamportShostakPease1982]. With
`m = 0` it is the received value `val σ`; with `m + 1` it is the strict majority over the
lieutenants `l` of `val σ` if `l = i` and of the value of `OM(m)` in the instance at `l :: σ`
otherwise. Ties go to `false`. -/
def omResolve (i : P) (val : List P → Bool) : ℕ → List P → Bool
  | 0, σ => val σ
  | m + 1, σ => strictMajorityOn σ.toFinsetᶜ fun l =>
      if l = i then val σ else omResolve i val m (l :: σ)

/-- `OM(m)` at `σ` reads only the entries at paths of length at most `σ.length + m`. -/
theorem omResolve_congr (i : P) {val val' : List P → Bool} :
    ∀ (m : ℕ) (σ : List P), (∀ τ : List P, τ.length ≤ σ.length + m → val τ = val' τ) →
      omResolve i val m σ = omResolve i val' m σ
  | 0, σ, h => h σ (by omega)
  | m + 1, σ, h => by
    simp only [omResolve]
    refine strictMajorityOn_congr fun l _ => ?_
    split_ifs
    · exact h σ (by omega)
    · exact omResolve_congr i m (l :: σ) fun τ hτ =>
        h τ (by simp only [List.length_cons] at hτ; omega)

/-- Putting one more process on the relay path removes at most one lieutenant. -/
theorem card_compl_toFinset_cons_le (j : P) (τ : List P) :
    τ.toFinsetᶜ.card ≤ (j :: τ).toFinsetᶜ.card + 1 := by
  -- `finset_card [List.toFinset_cons]` in the source.
  rw [List.toFinset_cons, Finset.compl_insert]
  have := Finset.pred_card_le_card_erase (s := τ.toFinsetᶜ) (a := j)
  omega

/-- **Lemma 1 of Lamport, Shostak and Pease**, for faithful trees: `OM(m)` satisfies IC2 when
there are more than `2k + m` generals and at most `k` traitors
[Lamport, Shostak and Pease, §3, Lemma 1][LamportShostakPease1982]. Here the trees `val` are
faithful (`hval`: a correct `i` holds at `j :: τ` the entry at `τ` of a correct `j`), the instance
at `j :: τ` has a correct commander `j`, at most `k` processes off `τ` are faulty and more than
`2k + m` processes are off `τ`. Then every correct process, the commander included, obtains the
value `val j τ` that `j` relays. -/
theorem omResolve_eq_of_notMem {F : Finset P} {val : P → List P → Bool}
    (hval : ∀ i ∉ F, ∀ j ∉ F, ∀ τ, val i (j :: τ) = val j τ) {k : ℕ} :
    ∀ (m : ℕ) (j : P) (τ : List P), j ∉ F → (F \ τ.toFinset).card ≤ k →
      2 * k + m < τ.toFinsetᶜ.card → ∀ i ∉ F, omResolve i (val i) m (j :: τ) = val j τ
  | 0, j, τ, hj, _, _, i, hi => hval i hi j hj τ
  | m + 1, j, τ, hj, hk, hn, i, hi => by
    simp only [omResolve]
    have hcard := card_compl_toFinset_cons_le j τ
    -- The lieutenants off `τ` that are correct vote `val j τ`, and they are a strict majority.
    refine strictMajorityOn_eq_of_forall_notMem (F := F \ τ.toFinset)
      (fun l hl hlF => ?_) (by omega)
    have hlF' : l ∉ F := fun h => hlF (Finset.mem_sdiff.2 ⟨h, fun h' =>
      Finset.mem_compl.1 hl
        (List.mem_toFinset.2 (List.mem_cons_of_mem j (List.mem_toFinset.1 h')))⟩)
    split_ifs with hli
    · exact hval i hi j hj τ
    · rw [omResolve_eq_of_notMem hval (k := k) m l (j :: τ) hlF'
        ((Finset.card_le_card fun y hy => by
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hy ⊢
          exact ⟨hy.1, hy.2.2⟩).trans hk) (by omega) i hi, hval l hlF' j hj]

/-- **Theorem 1 of Lamport, Shostak and Pease**, for faithful trees: `OM(m)` satisfies IC1 when
there are more than `3m` generals and at most `m` traitors
[Lamport, Shostak and Pease, §3, Theorem 1][LamportShostakPease1982]. Here the trees `val` are
faithful (`hval`), the commander `j` of the instance at `j :: τ` is not on `τ`, at most `m`
processes off `τ` are faulty and more than `3m` processes are off `τ`; the commander may be
faulty. Then all correct processes obtain the same value. (IC2 is `omResolve_eq_of_notMem` with
`k = m`.) -/
theorem omResolve_eq_omResolve {F : Finset P} {val : P → List P → Bool}
    (hval : ∀ i ∉ F, ∀ j ∉ F, ∀ τ, val i (j :: τ) = val j τ) (m : ℕ) :
    ∀ (j : P) (τ : List P), j ∉ τ → (F \ τ.toFinset).card ≤ m →
      3 * m < τ.toFinsetᶜ.card → ∀ p ∉ F, ∀ q ∉ F,
        omResolve p (val p) m (j :: τ) = omResolve q (val q) m (j :: τ) := by
  induction m with
  | zero =>
    intro j τ hjτ hF _ p hp q hq
    by_cases hj : j ∈ F
    · -- `finset_card [mt List.mem_toFinset.1 hjτ]` in the source: `j` is faulty and off `τ`,
      -- but no process off `τ` is faulty.
      exfalso
      have := Finset.card_pos.2 ⟨j, Finset.mem_sdiff.2 ⟨hj, mt List.mem_toFinset.1 hjτ⟩⟩
      omega
    · rw [omResolve_eq_of_notMem hval 0 j τ hj hF (by omega) p hp,
        omResolve_eq_of_notMem hval 0 j τ hj hF (by omega) q hq]
  | succ m ih =>
    intro j τ hjτ hF hn p hp q hq
    by_cases hj : j ∈ F
    · simp only [omResolve]
      have hjτ' : j ∉ τ.toFinset := by simpa using hjτ
      have hcard : τ.toFinsetᶜ.card = (j :: τ).toFinsetᶜ.card + 1 := by
        -- `finset_card [List.toFinset_cons]` in the source.
        rw [List.toFinset_cons, Finset.compl_insert,
          Finset.card_erase_add_one (Finset.mem_compl.2 hjτ')]
      -- The faulty commander leaves at most `m` faulty processes in the subinstances.
      have hF' : (F \ (j :: τ).toFinset).card ≤ m := by
        -- `finset_card [List.toFinset_cons]` in the source.
        rw [List.toFinset_cons, Finset.sdiff_insert,
          Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hj, hjτ'⟩)]
        omega
      -- A correct lieutenant `l` contributes the value it received, by Lemma 1 for `OM(m)`.
      have hvote (l : P) (_ : l ∈ (j :: τ).toFinsetᶜ) (hlF : l ∉ F) (i : P) (hi : i ∉ F) :
          (if l = i then val i (j :: τ) else omResolve i (val i) m (l :: j :: τ)) =
            val l (j :: τ) := by
        split_ifs with hli
        · rw [hli]
        · exact omResolve_eq_of_notMem hval m l (j :: τ) hlF hF' (by omega) i hi
      refine strictMajorityOn_congr fun l hl => ?_
      by_cases hlF : l ∈ F
      · -- A faulty lieutenant `l` contributes the same value to all, by Theorem 1 for `OM(m)`.
        have hlp : l ≠ p := fun h => hp (h ▸ hlF)
        have hlq : l ≠ q := fun h => hq (h ▸ hlF)
        simp only [hlp, hlq, ↓reduceIte]
        exact ih l (j :: τ) (by simpa using hl) hF' (by omega) p hp q hq
      · rw [hvote l hl hlF p hp, hvote l hl hlF q hq]
    · rw [omResolve_eq_of_notMem hval (m + 1) j τ hj hF (by omega) p hp,
        omResolve_eq_of_notMem hval (m + 1) j τ hj hF (by omega) q hq]

/-! ### The protocol -/

variable (P) in
/-- `OM(t)` run by every process as commander in parallel, by exponential information gathering
[Lamport, Shostak and Pease, §§1, 3][LamportShostakPease1982]. The state of a process is a tree
`List P → Bool` whose entry at `[]` is its input. Every process sends its tree every round; in
round `r + 1` a process writes, at every path `j :: τ` of length `r + 1`, the entry at `τ` of the
tree received from `j`, and keeps all other entries. The decision is the strict majority, over all
commanders `c`, of the value `omResolve i s t [c]` of `OM(t)` with commander `c`. -/
def om (t : ℕ) : Protocol P (List P → Bool) (List P → Bool) where
  init _ b _ := b
  send _ _ s _ := s
  update r _ s msg := fun
    | [] => s []
    | j :: τ => if τ.length = r then msg j τ else s (j :: τ)
  output i s := strictMajorityOn univ fun c => omResolve i s t [c]

/-- The value that process `i` obtains for the input of `c` by `OM(m)` in the run of `om P m`
after `R` rounds. -/
def omValue (F : Finset P) (adv : ℕ → P → P → List P → Bool) (x : P → Bool)
    (m R : ℕ) (i c : P) : Bool :=
  omResolve i ((om P m).state F adv x R i) m [c]

variable {t : ℕ} (F : Finset P) (adv : ℕ → P → P → List P → Bool) (x : P → Bool)

/-- The entry at `[]` is the own input. -/
theorem om_state_nil (i : P) : ∀ r, (om P t).state F adv x r i [] = x i
  | 0 => rfl
  | r + 1 => om_state_nil i r

/-- An entry at a path of length `ℓ` does not change after round `ℓ`. -/
theorem om_state_freeze (i : P) (σ : List P) :
    ∀ d, (om P t).state F adv x (σ.length + d) i σ = (om P t).state F adv x σ.length i σ
  | 0 => rfl
  | d + 1 => by
    rw [← om_state_freeze i σ d]
    match σ with
    | [] => rfl
    | j :: τ =>
      change (if τ.length = (j :: τ).length + d then _ else _) = _
      rw [if_neg (by simp only [List.length_cons]; omega)]
      rfl

/-- The entry at `j :: τ` is written in round `τ.length + 1` with what `j` sent: the entry at `τ`
of the tree of `j` if `j` is correct. -/
theorem om_state_cons (i j : P) (τ : List P) :
    (om P t).state F adv x (j :: τ).length i (j :: τ) =
      if j ∈ F then adv τ.length j i τ else (om P t).state F adv x τ.length j τ := by
  by_cases hj : j ∈ F <;> simp [Protocol.state, om, hj]

/-- The tree of frozen entries: the entry of `i` at `σ` after round `σ.length`. -/
def tree (t : ℕ) (i : P) (σ : List P) : Bool :=
  (om P t).state F adv x σ.length i σ

/-- The trees of frozen entries are faithful. -/
theorem tree_cons {i j : P} (hj : j ∉ F) (τ : List P) :
    tree F adv x t i (j :: τ) = tree F adv x t j τ := by
  rw [tree, om_state_cons, if_neg hj]
  rfl

/-- After `R ≥ m + 1` rounds, `OM(m)` reads only frozen entries. -/
theorem omResolve_state_eq_tree {m R : ℕ} (hR : m + 1 ≤ R) (i c : P) :
    omResolve i ((om P t).state F adv x R i) m [c] = omResolve i (tree F adv x t i) m [c] := by
  refine omResolve_congr i m [c] fun τ hτ => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show τ.length ≤ R by
    simp only [List.length_singleton] at hτ; omega)
  rw [hd, om_state_freeze]
  rfl

/-- **Lemma 1 (IC2)** [Lamport, Shostak and Pease, §3, Lemma 1][LamportShostakPease1982]: with
at most `k` faults among more than `2k + m` processes, after `R ≥ m + 1` rounds every correct
process obtains the input of a correct commander `c` by `OM(m)`. -/
theorem omValue_eq_of_notMem {k m R : ℕ} (hF : F.card ≤ k) (hn : 2 * k + m < Fintype.card P)
    (hR : m + 1 ≤ R) {i c : P} (hi : i ∉ F) (hc : c ∉ F) : omValue F adv x m R i c = x c := by
  rw [omValue, omResolve_state_eq_tree F adv x hR,
    omResolve_eq_of_notMem (fun i _ j hj τ => tree_cons F adv x hj τ) m c [] hc
      (by simpa using hF) (by simpa using hn) i hi]
  exact om_state_nil F adv x c 0

/-- **Theorem 1 (IC1)** [Lamport, Shostak and Pease, §3, Theorem 1][LamportShostakPease1982]:
with at most `m` faults among more than `3m` processes, after `R ≥ m + 1` rounds all correct
processes obtain the same value for every commander `c` by `OM(m)`, even when `c` is faulty. -/
theorem omValue_eq_omValue {m R : ℕ} (hF : F.card ≤ m) (hn : 3 * m < Fintype.card P)
    (hR : m + 1 ≤ R) {i j : P} (hi : i ∉ F) (hj : j ∉ F) (c : P) :
    omValue F adv x m R i c = omValue F adv x m R j c := by
  rw [omValue, omValue, omResolve_state_eq_tree F adv x hR, omResolve_state_eq_tree F adv x hR]
  exact omResolve_eq_omResolve (fun i _ j hj τ => tree_cons F adv x hj τ) m c []
    List.not_mem_nil (by simpa using hF) (by simpa using hn) i hi j hj

/-- The decision of `om P t` is the strict majority of the values of `OM(t)`. -/
theorem om_decision (R : ℕ) (i : P) :
    (om P t).decision F adv x R i = strictMajorityOn univ (omValue F adv x t R i) :=
  rfl

/-- `om P t` decides in round `t + 1`: later rounds do not change the decision. -/
theorem om_decision_eq_decision_succ {R : ℕ} (hR : t + 1 ≤ R) (i : P) :
    (om P t).decision F adv x R i = (om P t).decision F adv x (t + 1) i :=
  strictMajorityOn_congr fun c _ => by
    rw [omResolve_state_eq_tree F adv x hR, omResolve_state_eq_tree F adv x le_rfl]

/-- **Oral messages** [Lamport, Shostak and Pease, §§1, 3][LamportShostakPease1982]: `om P t`
solves Byzantine agreement against `t` faults among `n > 3t` processes in any `R ≥ t + 1`
rounds. Agreement is Theorem 1 (IC1) for every commander, and validity is Lemma 1 (IC2) for the
more than `n / 2` correct commanders. -/
theorem solvesByzantineAgreement_om (hn : 3 * t < Fintype.card P) {R : ℕ} (hR : t + 1 ≤ R) :
    (om P t).SolvesByzantineAgreement t R where
  agreement F hF adv x i hi j hj :=
    strictMajorityOn_congr fun c _ => omValue_eq_omValue F adv x hF hn hR hi hj c
  validity F hF adv x v hv i hi :=
    strictMajorityOn_eq_of_forall_notMem (F := F)
      (fun c _ hc => (omValue_eq_of_notMem F adv x hF (by omega) hR hi hc).trans (hv c hc))
      (by rw [Finset.card_univ]; omega)

end OralMessages

/-! ## The characterization -/

/-- **Byzantine agreement is solvable exactly when `n ≤ 1` or `n > 3t`.** For `R ≥ t + 1`, some
protocol on `n` processes solves Byzantine agreement against `t` faults in `R` rounds exactly when
`n ≤ 1` or `3t < n`: `ownInput` and `om` solve it
[Lamport, Shostak and Pease, Theorem 1][LamportShostakPease1982], and the node bound
[Fischer, Lynch and Merritt, Theorem 1][FischerLynchMerritt1985] excludes `2 ≤ n ≤ 3t`. Whether
fewer than `t + 1` rounds suffice is not addressed here. -/
theorem exists_solvesByzantineAgreement_iff (n t : ℕ) {R : ℕ} (hR : t + 1 ≤ R) :
    (∃ (S M : Type) (π : Protocol (Fin n) S M), π.SolvesByzantineAgreement t R) ↔
      n ≤ 1 ∨ 3 * t < n := by
  refine ⟨fun ⟨_, _, π, h⟩ => by_contra fun hn =>
      not_solvesByzantineAgreement π (by simp only [Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) h, ?_⟩
  rintro (hn | hn)
  · have := Fin.subsingleton_iff_le_one.2 hn
    exact ⟨_, _, _, solvesByzantineAgreement_ownInput t R⟩
  · exact ⟨_, _, _, solvesByzantineAgreement_om (by simpa using hn) hR⟩

/-- The statement of problem `bft`. -/
theorem main : Statement :=
  @exists_solvesByzantineAgreement_iff

end Submission
