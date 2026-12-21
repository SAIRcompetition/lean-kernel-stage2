import Spec

/-!
Example proof of Shannon's perfect secrecy theorem.

* `⇐`: if all keys weigh the same and exactly one key sends `m` to `c`, then
  `mass enc w m c` is that one weight, the same for every `m`.
* `⇒`: some key `k₀` has positive weight, and `enc k₀` is a bijection
  (pigeonhole), so every ciphertext `c` gets positive mass from some message,
  hence (perfect secrecy) from every message. Fix `c`. For each `m` choose a
  key `key m` of positive weight with `enc (key m) m = c`. Injectivity of each
  `enc k` makes `key` injective, hence (pigeonhole) a bijection of `Fin N`.
  So every key `k'` with `enc k' m = c` is some `key m''`, and injectivity of
  `enc k'` forces `m'' = m`: the key is unique. Then `mass enc w m c = w (key m)`,
  and perfect secrecy makes all these weights equal; `key` is onto, so all
  key weights are equal.
-/

namespace Submission

/-! ## Finite sums -/

theorem le_sumFin : ∀ (N : Nat) (f : Fin N → Nat) (k : Fin N), f k ≤ sumFin N f
  | 0, _, k => k.elim0
  | N + 1, f, k => by
    cases k using Fin.lastCases with
    | last => simp only [sumFin]; omega
    | cast k =>
      have := le_sumFin N (fun i => f i.castSucc) k
      simp only [sumFin]; omega

theorem exists_pos_of_sumFin_pos :
    ∀ (N : Nat) (f : Fin N → Nat), 0 < sumFin N f → ∃ k, 0 < f k
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | N + 1, f, h => by
    simp only [sumFin] at h
    by_cases hl : 0 < f (Fin.last N)
    · exact ⟨_, hl⟩
    · obtain ⟨k, hk⟩ := exists_pos_of_sumFin_pos N (fun i => f i.castSucc) (by omega)
      exact ⟨_, hk⟩

theorem castSucc_ne_last {N : Nat} (k : Fin N) : k.castSucc ≠ Fin.last N := by
  intro he; have := congrArg Fin.val he; simp at this; omega

theorem sumFin_eq_zero : ∀ (N : Nat) (f : Fin N → Nat), (∀ k, f k = 0) → sumFin N f = 0
  | 0, _, _ => rfl
  | N + 1, f, h => by
    simp only [sumFin, sumFin_eq_zero N _ (fun k => h k.castSucc), h (Fin.last N)]

/-- A sum whose terms vanish away from `k₀` equals its `k₀` term. -/
theorem sumFin_eq_single :
    ∀ (N : Nat) (f : Fin N → Nat) (k₀ : Fin N), (∀ k, k ≠ k₀ → f k = 0) → sumFin N f = f k₀
  | 0, _, k₀, _ => k₀.elim0
  | N + 1, f, k₀, h => by
    cases k₀ using Fin.lastCases with
    | last =>
      have := sumFin_eq_zero N (fun i => f i.castSucc)
        (fun k => h _ (castSucc_ne_last k))
      simp only [sumFin]; omega
    | cast k₀ =>
      have h1 := sumFin_eq_single N (fun i => f i.castSucc) k₀
        (fun k hk => h _ (fun he => hk (Fin.castSucc_inj.mp he)))
      have h2 := h (Fin.last N) (fun he => castSucc_ne_last k₀ he.symm)
      simp only [sumFin]; omega

/-! ## Pigeonhole: an injective map `Fin N → Fin N` is onto -/

/-- Pigeonhole on `{0, …, n-1}`, stated for `Nat → Nat` so that `omega` can do the
bookkeeping. Removing `n` from the range: `g` redirects the preimage of `n`
to `f n`. -/
theorem nat_onto : ∀ (n : Nat) (f : Nat → Nat), (∀ x, x < n → f x < n) →
    (∀ x y, x < n → y < n → f x = f y → x = y) → ∀ y, y < n → ∃ x, x < n ∧ f x = y
  | 0, _, _, _, y, hy => absurd hy (Nat.not_lt_zero y)
  | n + 1, f, hmap, hinj, y, hy => by
    have hfn : f n < n + 1 := hmap n (Nat.lt_succ_self n)
    let g := fun x => if f x = n then f n else f x
    have gmap : ∀ x, x < n → g x < n := by
      intro x hx
      have hfx := hmap x (by omega)
      by_cases h : f x = n
      · have : f n ≠ n := fun h' => by
          have := hinj x n (by omega) (by omega) (by omega)
          omega
        simp only [g, h, ite_true]; omega
      · simp only [g, h, ite_false]; omega
    have ginj : ∀ x x', x < n → x' < n → g x = g x' → x = x' := by
      intro x x' hx hx' he
      by_cases h : f x = n <;> by_cases h' : f x' = n <;> simp only [g, h, h', ite_true, ite_false] at he
      · exact hinj x x' (by omega) (by omega) (by omega)
      · exact absurd (hinj n x' (by omega) (by omega) he) (by omega)
      · exact absurd (hinj x n (by omega) (by omega) he) (by omega)
      · exact hinj x x' (by omega) (by omega) he
    have ih := nat_onto n g gmap ginj
    by_cases hy' : y = n
    · subst hy'
      by_cases h : f y = y
      · exact ⟨y, by omega, h⟩
      · obtain ⟨x, hx, hgx⟩ := ih (f y) (by omega)
        by_cases h' : f x = y
        · exact ⟨x, by omega, h'⟩
        · simp only [g, h', ite_false] at hgx
          exact absurd (hinj x y (by omega) (by omega) hgx) (by omega)
    · obtain ⟨x, hx, hgx⟩ := ih y (by omega)
      by_cases h : f x = n
      · simp only [g, h, ite_true] at hgx
        exact ⟨n, by omega, hgx⟩
      · simp only [g, h, ite_false] at hgx
        exact ⟨x, by omega, hgx⟩

theorem fin_onto (N : Nat) (f : Fin N → Fin N) (hf : ∀ a b, f a = f b → a = b) :
    ∀ y, ∃ x, f x = y := by
  intro y
  let F : Nat → Nat := fun x => if h : x < N then (f ⟨x, h⟩).val else 0
  have hF : ∀ x (h : x < N), F x = (f ⟨x, h⟩).val := by
    intro x h; simp only [F, h, dite_eq_left]
  obtain ⟨x, hx, hFx⟩ := nat_onto N F
    (fun x hx => by rw [hF x hx]; exact (f _).isLt)
    (fun x x' hx hx' he => by
      rw [hF x hx, hF x' hx'] at he
      exact Fin.val_eq_of_eq (hf _ _ (Fin.eq_of_val_eq he)))
    y.val y.isLt
  exact ⟨⟨x, hx⟩, Fin.eq_of_val_eq (by rw [← hF x hx]; exact hFx)⟩

/-! ## Masses -/

section Mass

variable {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat)

theorem le_mass {k m c : Fin N} (h : enc k m = c) : w k ≤ mass enc w m c := by
  have := le_sumFin N (fun k => if enc k m = c then w k else 0) k
  simp only [h, ite_true] at this
  exact this

theorem exists_key_of_mass_pos {m c : Fin N} (h : 0 < mass enc w m c) :
    ∃ k, enc k m = c ∧ 0 < w k := by
  obtain ⟨k, hk⟩ := exists_pos_of_sumFin_pos N _ h
  by_cases he : enc k m = c
  · simp only [he, ite_true] at hk
    exact ⟨k, he, hk⟩
  · simp only [he, ite_false] at hk
    exact absurd hk (Nat.lt_irrefl 0)

/-- If `k` is the only key sending `m` to `c`, the mass of `(m, c)` is `w k`. -/
theorem mass_eq_of_unique {k m c : Fin N} (h : enc k m = c)
    (hu : ∀ k', enc k' m = c → k' = k) : mass enc w m c = w k := by
  unfold mass
  rw [sumFin_eq_single N _ k (fun k' hk' => by
    have : ¬ enc k' m = c := fun he => hk' (hu k' he)
    simp only [this, ite_false])]
  simp only [h, ite_true]

end Mass

/-! ## Shannon's theorem -/

theorem forward (N : Nat) (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat)
    (hinj : ∀ k m m', enc k m = enc k m' → m = m') (hpos : 0 < sumFin N w)
    (hps : PerfectlySecret enc w) :
    (∀ k k', w k = w k') ∧ ∀ m c, ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k := by
  -- A key of positive weight; `enc k₀` is onto.
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_sumFin_pos N w hpos
  -- Every pair `(m, c)` has positive mass.
  have hmass : ∀ m c, 0 < mass enc w m c := by
    intro m c
    obtain ⟨m₀, hm₀⟩ := fin_onto N (enc k₀) (hinj k₀) c
    rw [hps m m₀ c]
    exact Nat.lt_of_lt_of_le hk₀ (le_mass enc w hm₀)
  -- For a fixed `c`, a choice of key for each message is a bijection, and the
  -- key sending `m` to `c` is unique.
  have hkey : ∀ c : Fin N, ∃ key : Fin N → Fin N,
      (∀ k, ∃ m, key m = k) ∧ ∀ m, enc (key m) m = c ∧ ∀ k', enc k' m = c → k' = key m := by
    intro c
    have hex := fun m => exists_key_of_mass_pos enc w (hmass m c)
    let key := fun m => Classical.choose (hex m)
    have hkey_enc : ∀ m, enc (key m) m = c := fun m => (Classical.choose_spec (hex m)).1
    have honto : ∀ k, ∃ m, key m = k :=
      fin_onto N key (fun m m' he => by
        have h1 := hkey_enc m
        have h2 := hkey_enc m'
        rw [he] at h1
        exact hinj _ _ _ (h1.trans h2.symm))
    refine ⟨key, honto, fun m => ⟨hkey_enc m, fun k' hk' => ?_⟩⟩
    obtain ⟨m'', rfl⟩ := honto k'
    have := hinj _ _ _ (hk'.trans (hkey_enc m'').symm)
    rw [this]
  refine ⟨fun k k' => ?_, fun m c => ?_⟩
  · obtain ⟨key, honto, hspec⟩ := hkey k₀
    obtain ⟨m, rfl⟩ := honto k
    obtain ⟨m', rfl⟩ := honto k'
    rw [← mass_eq_of_unique enc w (hspec m).1 (hspec m).2,
      ← mass_eq_of_unique enc w (hspec m').1 (hspec m').2]
    exact hps m m' k₀
  · obtain ⟨key, _, hspec⟩ := hkey c
    exact ⟨key m, hspec m⟩

theorem backward {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat)
    (hw : ∀ k k', w k = w k')
    (hu : ∀ m c, ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k) :
    PerfectlySecret enc w := by
  intro m m' c
  obtain ⟨k, hk, hku⟩ := hu m c
  obtain ⟨k', hk', hku'⟩ := hu m' c
  rw [mass_eq_of_unique enc w hk hku, mass_eq_of_unique enc w hk' hku']
  exact hw k k'

theorem main : Statement := fun N enc w hinj hpos =>
  ⟨forward N enc w hinj hpos, fun h => backward enc w h.1 h.2⟩

end Submission
