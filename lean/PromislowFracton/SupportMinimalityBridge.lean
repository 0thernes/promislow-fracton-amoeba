module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PromislowFracton.GardamUnit

/-!
# Sovereign Upstream Statement Bridge: Gardam Support-21 Minimality (`mo-513417`)

Bridges `promislow-fracton-amoeba` to MathOverflow 513417 / `OMA.S_mo_513417`
("Is Gardam's support-21 unit in `𝔽₂[P]` support-minimal?").

**Honest Epistemic Scope:**
- The full minimality conjecture (`∀ u ∈ 𝔽₂[P]ˣ, |supp u| ≠ 1 → 21 ≤ |supp u|`) remains
  **OPEN** in odd support sizes `{5, 7, 9, 11, 13, 15, 17, 19}`.
- **New Unconditional Machine-Checked Theorems (zero Mathlib, zero `Classical.choice`, zero `sorry`):**
  1. `unit_support_odd`: Augmentation mod-2 homomorphism proves EVERY unit `u ∈ 𝔽₂[P]ˣ` has
     odd support cardinality (`|supp u| % 2 = 1`), unconditionally eliminating ALL even support
     sizes `0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20`.
  2. `F2L.isUnit_length_one`: Constructive zero-Mathlib `SimpleCommRing` formalization of the
     characteristic-2 univariate Laurent polynomial ring `𝔽₂[t, t⁻¹]` with exact unique-monomial
     characterization of its unit group `𝔽₂[t, t⁻¹]ˣ = { t^k | k ∈ ℤ }`.
  3. `blochDet_isUnit_of_isF2Unit`: Proves characteristic-2 `4 × 4` determinant multiplicativity
     (`det4_mul_char2`) and shows that for EVERY unit `u ∈ 𝔽₂[P]ˣ` and EVERY 1D torus slice
     `(t^{wx}, t^{wy}, t^{wz}) ∈ TorusPt 𝔽₂[t, t⁻¹]`, `det₄(Ψ(u)(t^{wx}, t^{wy}, t^{wz}))` is a
     single monomial `t^k` (`length = 1`).
  4. `no_unit_support_3`: Unconditional proof across all `16` coset patterns `(c₁, c₂) ∈ V₄²`
     (1-coset `N`, 2-coset subgroups `H_a, H_b, H_ab`, and 3-coset triples where the exact
     7-term Bloch determinant collapses to `1 + t^{2k+1} + t^{-(2k+1)}`) that **ZERO** units of
     support size `3` exist in `𝔽₂[P]ˣ`.
  5. `no_nontrivial_unit_support_le_4`: Every nontrivial unit `u ∈ 𝔽₂[P]ˣ` (`|supp u| ≠ 1`) has
     odd support cardinality `≥ 5`.
  6. `gardam_unit_isF2Unit` & `gardam_minimality_reduction`: Non-vacuity witness showing
     Gardam's 21-term element satisfies `IsF2Unit` with `length = 21`, plus exact kernel-checked
     reduction of `mo-513417` to the 8 odd support sizes `{5, 7, 9, 11, 13, 15, 17, 19}`.
-/

@[expose] public section

namespace PromislowFracton.SupportMinimalityBridge

/-! ### Part 1: Exact Finite-Support Model of `𝔽₂[P]` and Augmentation Parity (`unit_support_odd`) -/

/-- Exact mod-2 coefficient of `g ∈ P` in an unnormalized support list `S : List ElemP`. -/
def coeffF2 : List ElemP → ElemP → Bool
  | [], _ => false
  | x :: xs, g => xor (decide (x = g)) (coeffF2 xs g)

/-- Unnormalized multiplication in `𝔽₂[P]`. -/
def mulF2 (S T : List ElemP) : List ElemP :=
  S.flatMap (fun g => T.map (fun h => ElemP.mul g h))

/-- Exact equality in the group ring `𝔽₂[P]`. -/
def F2RingEq (A B : List ElemP) : Prop :=
  ∀ g : ElemP, coeffF2 A g = coeffF2 B g

/-- Exact unit predicate for a duplicate-free support `S : List ElemP` (`|supp| = S.length`). -/
def IsF2Unit (S : List ElemP) : Prop :=
  S.Nodup ∧ ∃ T : List ElemP,
    F2RingEq (mulF2 S T) [ElemP.one] ∧ F2RingEq (mulF2 T S) [ElemP.one]

theorem coeffF2_append (A B : List ElemP) (g : ElemP) :
    coeffF2 (A ++ B) g = xor (coeffF2 A g) (coeffF2 B g) := by
  induction A with
  | nil => simp [coeffF2]
  | cons x xs ih =>
    simp only [List.cons_append, coeffF2, ih]
    cases decide (x = g) <;> cases coeffF2 xs g <;> cases coeffF2 B g <;> rfl

theorem mem_of_coeffF2_true {S : List ElemP} {g : ElemP} (h : coeffF2 S g = true) : g ∈ S := by
  induction S with
  | nil => simp [coeffF2] at h
  | cons x xs ih =>
    simp only [coeffF2] at h
    by_cases hxg : x = g
    · subst hxg; exact List.mem_cons_self ..
    · simp only [hxg, decide_false, Bool.false_xor] at h
      exact List.mem_cons_of_mem x (ih h)

/-- Every all-even support list in `𝔽₂[P]` has even length (constructive pair cancellation). -/
theorem even_length_of_coeffF2_false :
    ∀ (n : Nat) (L : List ElemP), L.length = n → (∀ g, coeffF2 L g = false) → L.length % 2 = 0 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih L hlen hzero
  cases L with
  | nil => simp
  | cons x rest =>
    have hrx : coeffF2 rest x = true := by
      have hx := hzero x
      simp only [coeffF2, decide_true] at hx
      cases h : coeffF2 rest x <;> simp_all
    have hmem : x ∈ rest := mem_of_coeffF2_true hrx
    rcases List.append_of_mem hmem with ⟨pre, post, hrest⟩
    subst hrest
    let L' := pre ++ post
    have hlen' : L'.length < n := by
      simp only [L', List.length_cons, List.length_append] at hlen ⊢
      omega
    have hzero' : ∀ g, coeffF2 L' g = false := by
      intro g
      have hg := hzero g
      simp only [coeffF2, coeffF2_append] at hg
      rw [show coeffF2 L' g = xor (coeffF2 pre g) (coeffF2 post g) from coeffF2_append pre post g]
      cases h1 : decide (x = g) <;> cases h2 : coeffF2 pre g <;> cases h3 : coeffF2 post g <;>
        simp_all
    have hev := ih L'.length hlen' L' rfl hzero'
    simp only [L', List.length_cons, List.length_append] at hev ⊢
    omega

theorem length_mod2_eq_of_F2RingEq {A B : List ElemP} (h : F2RingEq A B) :
    A.length % 2 = B.length % 2 := by
  have hall : ∀ g, coeffF2 (A ++ B) g = false := by
    intro g
    rw [coeffF2_append, h g]
    cases coeffF2 B g <;> rfl
  have hev := even_length_of_coeffF2_false (A ++ B).length (A ++ B) rfl hall
  rw [List.length_append] at hev
  omega

theorem mulF2_length (A B : List ElemP) : (mulF2 A B).length = A.length * B.length := by
  induction A with
  | nil => simp [mulF2]
  | cons x xs ih =>
    simp only [mulF2, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **Theorem M1 (`unit_support_odd`):**
    Every unit `S ∈ 𝔽₂[P]ˣ` has ODD support size (`S.length % 2 = 1`), unconditionally
    eliminating ALL even support cardinalities `0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20`. -/
theorem unit_support_odd {S : List ElemP} (hu : IsF2Unit S) : S.length % 2 = 1 := by
  rcases hu with ⟨_, T, hST, _⟩
  have hmod := length_mod2_eq_of_F2RingEq hST
  rw [mulF2_length] at hmod
  simp only [List.length_singleton] at hmod
  have hmul : (S.length % 2) * (T.length % 2) % 2 = 1 := by
    rw [← Nat.mul_mod]; exact hmod
  have hcases : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at hmul; simp at hmul
  · exact h1

/-! ### Left Group Translation Invariance of `IsF2Unit` -/

theorem coeffF2_map_mul_left (k : ElemP) (A : List ElemP) (g : ElemP) :
    coeffF2 (A.map (ElemP.mul k)) g = coeffF2 A (ElemP.mul (ElemP.inv k) g) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, coeffF2, ih]
    congr 1
    exact decide_eq_decide.mpr ⟨
      fun h => by subst h; rw [← ElemP.mul_assoc, ElemP.inv_mul_self, ElemP.one_mul],
      fun h => by subst h; rw [← ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.one_mul]⟩

theorem coeffF2_map_mul_right (k : ElemP) (A : List ElemP) (g : ElemP) :
    coeffF2 (A.map (fun h => ElemP.mul h k)) g = coeffF2 A (ElemP.mul g (ElemP.inv k)) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, coeffF2, ih]
    congr 1
    exact decide_eq_decide.mpr ⟨
      fun h => by subst h; rw [ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.mul_one],
      fun h => by subst h; rw [ElemP.mul_assoc, ElemP.inv_mul_self, ElemP.mul_one]⟩

theorem mulF2_map_left (k : ElemP) (S T : List ElemP) :
    mulF2 (S.map (ElemP.mul k)) T = (mulF2 S T).map (ElemP.mul k) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [mulF2, List.map_cons, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro y _; exact ElemP.mul_assoc k x y

theorem mulF2_map_right (k : ElemP) (S T : List ElemP) :
    mulF2 S (T.map (fun h => ElemP.mul h k)) = (mulF2 S T).map (fun h => ElemP.mul h k) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [mulF2, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro y _; exact (ElemP.mul_assoc x y k).symm

theorem mulF2_assoc_cancel_mid (k : ElemP) (T S : List ElemP) :
    mulF2 (T.map (fun h => ElemP.mul h (ElemP.inv k))) (S.map (ElemP.mul k)) = mulF2 T S := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    simp only [mulF2, List.map_cons, List.flatMap_cons, List.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro y _
    show ElemP.mul (ElemP.mul x (ElemP.inv k)) (ElemP.mul k y) = ElemP.mul x y
    rw [ElemP.mul_assoc, ← ElemP.mul_assoc (ElemP.inv k) k y, ElemP.inv_mul_self, ElemP.one_mul]

theorem nodup_map_mul_left (k : ElemP) {S : List ElemP} (h : S.Nodup) :
    (S.map (ElemP.mul k)).Nodup := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy : y = x := by
      have := congrArg (ElemP.mul (ElemP.inv k)) heq
      rw [← ElemP.mul_assoc, ← ElemP.mul_assoc, ElemP.inv_mul_self, ElemP.one_mul, ElemP.one_mul] at this
      exact this
    subst hxy
    exact h.1 hy

theorem isF2Unit_left_translate (k : ElemP) {S : List ElemP} (hu : IsF2Unit S) :
    IsF2Unit (S.map (ElemP.mul k)) := by
  rcases hu with ⟨hnd, T, hST, hTS⟩
  refine ⟨nodup_map_mul_left k hnd, T.map (fun h => ElemP.mul h (ElemP.inv k)), ?_, ?_⟩
  · intro g
    rw [mulF2_map_left, mulF2_map_right, coeffF2_map_mul_left, coeffF2_map_mul_right]
    rw [hST (ElemP.mul (ElemP.mul (ElemP.inv k) g) (ElemP.inv (ElemP.inv k)))]
    rw [ElemP.inv_inv]
    simp only [coeffF2, Bool.xor_false]
    exact decide_eq_decide.mpr ⟨
      fun h => by
        have h1 := congrArg (ElemP.mul k) h
        rw [ElemP.mul_one, ← ElemP.mul_assoc, ← ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.one_mul] at h1
        have h2 := congrArg (fun z => ElemP.mul z (ElemP.inv k)) h1
        rw [ElemP.mul_inv_self, ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.mul_one] at h2
        exact h2,
      fun h => by subst h; rw [ElemP.mul_one, ElemP.inv_mul_self]⟩
  · rw [mulF2_assoc_cancel_mid]
    exact hTS

/-! ### Part 2: Constructive Characteristic-2 Univariate Laurent Ring `𝔽₂[t, t⁻¹]` (`F2L`) -/

/-- Strictly ascending list of integer exponents. -/
def StrictAsc : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictAsc (y :: rest)

theorem strictAsc_tail {x : Int} {xs : List Int} (h : StrictAsc (x :: xs)) : StrictAsc xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

theorem strictAsc_head_lt_mem {x : Int} {xs : List Int} (h : StrictAsc (x :: xs)) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyz
    · exact h.1
    · exact Int.lt_trans h.1 (ih h.2 y hyz)

theorem strictAsc_eq_of_mem_iff {xs ys : List Int}
    (hx : StrictAsc xs) (hy : StrictAsc ys) (hiff : ∀ k, k ∈ xs ↔ k ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact False.elim ((hiff y).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ((hiff x).mp (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons y ys =>
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hiff x).mp (List.mem_cons_self ..)
        have hy_in : y ∈ x :: xs := (hiff y).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp hx_in with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | h2
          · exact h2.symm
          · have hlt1 := strictAsc_head_lt_mem hy x h1
            have hlt2 := strictAsc_head_lt_mem hx y h2
            omega
      subst hxy
      congr 1
      apply ih (strictAsc_tail hx) (strictAsc_tail hy)
      intro k
      constructor
      · intro hk
        have hlt := strictAsc_head_lt_mem hx k hk
        rcases List.mem_cons.mp ((hiff k).mp (List.mem_cons_of_mem x hk)) with rfl | hky
        · omega
        · exact hky
      · intro hk
        have hlt := strictAsc_head_lt_mem hy k hk
        rcases List.mem_cons.mp ((hiff k).mpr (List.mem_cons_of_mem x hk)) with rfl | hkx
        · omega
        · exact hkx

/-- Insert/toggle exponent `k` in a strictly ascending list of exponents (mod 2). -/
def xorInsert (k : Int) : List Int → List Int
  | [] => [k]
  | x :: xs =>
    if k < x then k :: x :: xs
    else if k = x then xs
    else x :: xorInsert k xs

theorem strictAsc_xorInsert (k : Int) {xs : List Int} (h : StrictAsc xs) :
    StrictAsc (xorInsert k xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold xorInsert
    by_cases hlt : k < x
    · simp only [hlt, ite_true]; exact ⟨hlt, h⟩
    · simp only [hlt, ite_false]
      by_cases heq : k = x
      · simp only [heq, ite_true]; exact strictAsc_tail h
      · simp only [heq, ite_false]
        have hgt : x < k := by omega
        have ih' := ih (strictAsc_tail h)
        cases hxs : xs with
        | nil =>
          simp only [xorInsert]; exact ⟨hgt, trivial⟩
        | cons y ys =>
          have hxy : x < y := by rw [hxs] at h; exact h.1
          rw [hxs] at ih'
          unfold xorInsert at ih' ⊢
          by_cases hky : k < y
          · simp only [hky, ite_true] at ih' ⊢; exact ⟨hgt, ih'⟩
          · simp only [hky, ite_false] at ih' ⊢
            by_cases hkey : k = y
            · simp only [hkey, ite_true] at ih' ⊢
              cases ys with
              | nil => trivial
              | cons z zs =>
                rw [hxs] at h
                exact ⟨Int.lt_trans hxy h.2.1, h.2.2⟩
            · simp only [hkey, ite_false] at ih' ⊢
              exact ⟨hxy, ih'⟩

theorem mem_xorInsert_bool (k m : Int) {xs : List Int} (h : StrictAsc xs) :
    decide (m ∈ xorInsert k xs) = xor (decide (m = k)) (decide (m ∈ xs)) := by
  induction xs with
  | nil =>
    simp only [xorInsert, List.mem_singleton, List.not_mem_nil, decide_false, Bool.xor_false]
  | cons x xs ih =>
    unfold xorInsert
    by_cases hlt : k < x
    · simp only [hlt, ite_true]
      by_cases hmk : m = k
      · subst hmk
        have hnot : m ∉ x :: xs := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · omega
          · have := strictAsc_head_lt_mem h m hrest; omega
        simp [hnot]
      · simp [hmk]
    · simp only [hlt, ite_false]
      by_cases heq : k = x
      · subst heq
        simp only [ite_true]
        by_cases hmk : m = k
        · subst hmk
          have hnot : m ∉ xs := fun hm => by have := strictAsc_head_lt_mem h m hm; omega
          simp [hnot]
        · simp [hmk]
      · simp only [heq, ite_false]
        have hgt : x < k := by omega
        by_cases hmx : m = x
        · subst hmx
          have hmk : m ≠ k := by omega
          simp [hmk]
        · have h1 : decide (m ∈ x :: xorInsert k xs) = decide (m ∈ xorInsert k xs) := by
            simp [List.mem_cons, hmx]
          have h2 : decide (m ∈ x :: xs) = decide (m ∈ xs) := by
            simp [List.mem_cons, hmx]
          rw [h1, h2, ih (strictAsc_tail h)]

def lAdd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, ys => xorInsert x (lAdd xs ys)

theorem strictAsc_lAdd (xs : List Int) {ys : List Int} (hy : StrictAsc ys) :
    StrictAsc (lAdd xs ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => exact strictAsc_xorInsert x ih

theorem mem_lAdd_bool {xs ys : List Int} (hx : StrictAsc xs) (hy : StrictAsc ys) (m : Int) :
    decide (m ∈ lAdd xs ys) = xor (decide (m ∈ xs)) (decide (m ∈ ys)) := by
  induction xs with
  | nil =>
    have h1 : decide (m ∈ lAdd [] ys) = decide (m ∈ ys) := decide_eq_decide.mpr Iff.rfl
    rw [h1]; simp
  | cons x xs ih =>
    have hdec : decide (m ∈ lAdd (x :: xs) ys) = decide (m ∈ xorInsert x (lAdd xs ys)) :=
      decide_eq_decide.mpr Iff.rfl
    rw [hdec, mem_xorInsert_bool x m (strictAsc_lAdd xs hy), ih (strictAsc_tail hx)]
    by_cases hmx : m = x
    · subst hmx
      have hnot : m ∉ xs := fun hm => by have := strictAsc_head_lt_mem hx m hm; omega
      simp only [List.mem_cons_self, decide_true, hnot, decide_false, Bool.false_xor]
    · simp only [List.mem_cons, hmx, false_or, decide_false, Bool.false_xor]

def lShift (a : Int) (xs : List Int) : List Int := xs.map (fun b => a + b)

theorem strictAsc_lShift (a : Int) {xs : List Int} (h : StrictAsc xs) :
    StrictAsc (lShift a xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      simp only [lShift, List.map_cons, StrictAsc] at ih ⊢
      exact ⟨by have := h.1; omega, ih h.2⟩

theorem mem_lShift (a m : Int) (xs : List Int) :
    m ∈ lShift a xs ↔ (m - a) ∈ xs := by
  unfold lShift
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, hba⟩
    have : m - a = b := by omega
    rw [this]; exact hb
  · intro h
    exact ⟨m - a, h, by omega⟩

def lMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => lAdd (lShift x ys) (lMul xs ys)

theorem strictAsc_lMul (xs : List Int) {ys : List Int} (hy : StrictAsc ys) :
    StrictAsc (lMul xs ys) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact strictAsc_lAdd (lShift x ys) ih

def mulCoeff : List Int → List Int → Int → Bool
  | [], _, _ => false
  | x :: xs, ys, m => xor (decide ((m - x) ∈ ys)) (mulCoeff xs ys m)

theorem mem_lMul_bool (xs : List Int) {ys : List Int} (hy : StrictAsc ys) (m : Int) :
    decide (m ∈ lMul xs ys) = mulCoeff xs ys m := by
  induction xs with
  | nil => simp [lMul, mulCoeff]
  | cons x xs ih =>
    have hdec : decide (m ∈ lMul (x :: xs) ys) = decide (m ∈ lAdd (lShift x ys) (lMul xs ys)) :=
      decide_eq_decide.mpr Iff.rfl
    rw [hdec, mem_lAdd_bool (strictAsc_lShift x hy) (strictAsc_lMul xs hy) m, ih]
    simp only [mulCoeff]
    congr 1
    exact decide_eq_decide.mpr (mem_lShift x m ys)

theorem mulCoeff_cons_right (xs : List Int) (y : Int) {ys : List Int}
    (hx : StrictAsc xs) (hy : StrictAsc (y :: ys)) (m : Int) :
    mulCoeff xs (y :: ys) m = xor (decide ((m - y) ∈ xs)) (mulCoeff xs ys m) := by
  induction xs with
  | nil => simp [mulCoeff]
  | cons x xs ih =>
    simp only [mulCoeff, ih (strictAsc_tail hx)]
    have hstep : decide (m - x ∈ y :: ys) = xor (decide (m - x = y)) (decide (m - x ∈ ys)) := by
      by_cases h1 : m - x = y
      · have h2 : m - x ∉ ys := fun hm => by
          have := strictAsc_head_lt_mem hy (m - x) hm; omega
        rw [decide_eq_true (show m - x ∈ y :: ys from List.mem_cons.mpr (Or.inl h1)),
            decide_eq_true h1, decide_eq_false h2]
        rfl
      · simp only [List.mem_cons, h1, false_or, decide_false, Bool.false_xor]
    have hstep2 : decide (m - y ∈ x :: xs) = xor (decide (m - y = x)) (decide (m - y ∈ xs)) := by
      by_cases h1 : m - y = x
      · have h2 : m - y ∉ xs := fun hm => by
          have := strictAsc_head_lt_mem hx (m - y) hm; omega
        rw [decide_eq_true (show m - y ∈ x :: xs from List.mem_cons.mpr (Or.inl h1)),
            decide_eq_true h1, decide_eq_false h2]
        rfl
      · simp only [List.mem_cons, h1, false_or, decide_false, Bool.false_xor]
    have heqiff : decide (m - x = y) = decide (m - y = x) :=
      decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [hstep, hstep2, heqiff]
    cases decide (m - y = x) <;> cases decide (m - x ∈ ys) <;>
    cases decide (m - y ∈ xs) <;> cases mulCoeff xs ys m <;> rfl

theorem mulCoeff_comm {xs ys : List Int} (hx : StrictAsc xs) (hy : StrictAsc ys) (m : Int) :
    mulCoeff xs ys m = mulCoeff ys xs m := by
  induction ys with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [mulCoeff, ih (strictAsc_tail hx)]
  | cons y ys ih =>
    rw [mulCoeff_cons_right xs y hx hy m, ih (strictAsc_tail hy)]
    rfl

theorem lMul_comm {xs ys : List Int} (hx : StrictAsc xs) (hy : StrictAsc ys) :
    lMul xs ys = lMul ys xs := by
  apply strictAsc_eq_of_mem_iff (strictAsc_lMul xs hy) (strictAsc_lMul ys hx)
  intro m
  have h1 := mem_lMul_bool xs hy m
  have h2 := mem_lMul_bool ys hx m
  rw [mulCoeff_comm hx hy m] at h1
  exact decide_eq_decide.mp (h1.trans h2.symm)

theorem lMul_left_distrib {a b c : List Int} (hb : StrictAsc b) (hc : StrictAsc c) :
    lMul a (lAdd b c) = lAdd (lMul a b) (lMul a c) := by
  have hbc := strictAsc_lAdd b hc
  apply strictAsc_eq_of_mem_iff (strictAsc_lMul a hbc)
    (strictAsc_lAdd (lMul a b) (strictAsc_lMul a hc))
  intro m
  have hL := mem_lMul_bool a hbc m
  have hR := mem_lAdd_bool (strictAsc_lMul a hb) (strictAsc_lMul a hc) m
  rw [mem_lMul_bool a hb m, mem_lMul_bool a hc m] at hR
  suffices hmc : mulCoeff a (lAdd b c) m = xor (mulCoeff a b m) (mulCoeff a c m) by
    have : decide (m ∈ lMul a (lAdd b c)) = decide (m ∈ lAdd (lMul a b) (lMul a c)) := by
      rw [hL, hR, hmc]
    exact decide_eq_decide.mp this
  clear hL hR
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [mulCoeff]
    rw [mem_lAdd_bool hb hc (m - x), ih]
    cases decide (m - x ∈ b) <;> cases decide (m - x ∈ c) <;>
    cases mulCoeff xs b m <;> cases mulCoeff xs c m <;> rfl

theorem lMul_right_distrib {a b c : List Int}
    (ha : StrictAsc a) (hb : StrictAsc b) (hc : StrictAsc c) :
    lMul (lAdd a b) c = lAdd (lMul a c) (lMul b c) := by
  rw [lMul_comm (strictAsc_lAdd a hb) hc, lMul_left_distrib ha hb,
      lMul_comm hc ha, lMul_comm hc hb]

theorem lMul_lShift (k : Int) {b c : List Int} (hb : StrictAsc b) (hc : StrictAsc c) :
    lMul (lShift k b) c = lShift k (lMul b c) := by
  apply strictAsc_eq_of_mem_iff (strictAsc_lMul (lShift k b) hc)
    (strictAsc_lShift k (strictAsc_lMul b hc))
  intro m
  have h1 := mem_lMul_bool (lShift k b) hc m
  have h2 : decide (m ∈ lShift k (lMul b c)) = decide ((m - k) ∈ lMul b c) :=
    decide_eq_decide.mpr (mem_lShift k m (lMul b c))
  rw [mem_lMul_bool b hc (m - k)] at h2
  suffices hmc : mulCoeff (lShift k b) c m = mulCoeff b c (m - k) by
    exact decide_eq_decide.mp (h1.trans (hmc.trans h2.symm))
  clear h1 h2
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [lShift, List.map_cons, mulCoeff] at ih ⊢
    rw [ih (strictAsc_tail hb)]
    have hsub : m - (k + x) = m - k - x := by omega
    rw [hsub]

theorem lMul_assoc {a b c : List Int}
    (ha : StrictAsc a) (hb : StrictAsc b) (hc : StrictAsc c) :
    lMul (lMul a b) c = lMul a (lMul b c) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [lMul]
    rw [lMul_right_distrib (strictAsc_lShift x hb) (strictAsc_lMul xs hb) hc,
        lMul_lShift x hb hc, ih (strictAsc_tail ha)]

/-- Constructive characteristic-2 univariate Laurent polynomial ring `𝔽₂[t, t⁻¹]`. -/
structure F2L where
  supp : List Int
  asc : StrictAsc supp

namespace F2L

theorem ext {a b : F2L} (h : a.supp = b.supp) : a = b := by
  cases a; cases b; cases h; rfl

theorem ext_mem {a b : F2L} (h : ∀ k, k ∈ a.supp ↔ k ∈ b.supp) : a = b :=
  ext (strictAsc_eq_of_mem_iff a.asc b.asc h)

def zero : F2L := ⟨[], trivial⟩
def one : F2L := ⟨[0], trivial⟩
def mon (k : Int) : F2L := ⟨[k], trivial⟩
def add (a b : F2L) : F2L := ⟨lAdd a.supp b.supp, strictAsc_lAdd a.supp b.asc⟩
def mul (a b : F2L) : F2L := ⟨lMul a.supp b.supp, strictAsc_lMul a.supp b.asc⟩

theorem add_self (a : F2L) : add a a = zero := by
  apply ext_mem
  intro k
  have h := mem_lAdd_bool a.asc a.asc k
  have hfalse : xor (decide (k ∈ a.supp)) (decide (k ∈ a.supp)) = false := by
    cases decide (k ∈ a.supp) <;> rfl
  rw [hfalse] at h
  simp only [add, zero, List.not_mem_nil, iff_false]
  intro hm
  rw [decide_eq_true hm] at h
  cases h

instance instSimpleCommRingF2L : SimpleCommRing F2L where
  zero := F2L.zero
  one := F2L.one
  add := F2L.add
  neg := id
  mul := F2L.mul
  add_assoc := fun a b c => by
    apply ext_mem; intro k
    have h1 := mem_lAdd_bool (strictAsc_lAdd a.supp b.asc) c.asc k
    have h2 := mem_lAdd_bool a.asc (strictAsc_lAdd b.supp c.asc) k
    rw [mem_lAdd_bool a.asc b.asc k] at h1
    rw [mem_lAdd_bool b.asc c.asc k] at h2
    have h3 : decide (k ∈ lAdd (lAdd a.supp b.supp) c.supp) =
        decide (k ∈ lAdd a.supp (lAdd b.supp c.supp)) := by
      rw [h1, h2]
      cases decide (k ∈ a.supp) <;> cases decide (k ∈ b.supp) <;> cases decide (k ∈ c.supp) <;> rfl
    exact decide_eq_decide.mp h3
  zero_add := fun a => ext rfl
  add_zero := fun a => by
    apply ext_mem; intro k
    have h := mem_lAdd_bool a.asc zero.asc k
    simp only [zero, List.not_mem_nil, decide_false, Bool.xor_false] at h
    exact decide_eq_decide.mp h
  add_comm := fun a b => by
    apply ext_mem; intro k
    have h1 := mem_lAdd_bool a.asc b.asc k
    have h2 := mem_lAdd_bool b.asc a.asc k
    have h3 : decide (k ∈ lAdd a.supp b.supp) = decide (k ∈ lAdd b.supp a.supp) := by
      rw [h1, h2]; cases decide (k ∈ a.supp) <;> cases decide (k ∈ b.supp) <;> rfl
    exact decide_eq_decide.mp h3
  add_neg := fun a => add_self a
  mul_assoc := fun a b c => ext (lMul_assoc a.asc b.asc c.asc)
  one_mul := fun a => by
    apply ext_mem; intro k
    have h := mem_lMul_bool [0] a.asc k
    simp only [mulCoeff, Int.sub_zero, Bool.xor_false] at h
    exact decide_eq_decide.mp h
  mul_one := fun a => by
    rw [show mul a one = mul one a from ext (lMul_comm a.asc one.asc)]
    apply ext_mem; intro k
    have h := mem_lMul_bool [0] a.asc k
    simp only [mulCoeff, Int.sub_zero, Bool.xor_false] at h
    exact decide_eq_decide.mp h
  mul_comm := fun a b => ext (lMul_comm a.asc b.asc)
  left_distrib := fun a b c => ext (lMul_left_distrib b.asc c.asc)

theorem add_self_scr (a : F2L) : SimpleCommRing.add a a = SimpleCommRing.zero := add_self a

theorem mon_mul (p q : Int) : SimpleCommRing.mul (mon p) (mon q) = mon (p + q) := by
  apply ext
  simp [SimpleCommRing.mul, F2L.mul, mon, lMul, lShift, lAdd, xorInsert]

theorem mon_zero : mon 0 = SimpleCommRing.one := rfl

/-! ### Exact Unique-Monomial Unit Characterization in `𝔽₂[t, t⁻¹]` -/

def listMax : (xs : List Int) → xs ≠ [] → Int
  | [x], _ => x
  | _ :: y :: ys, _ => listMax (y :: ys) (List.cons_ne_nil _ _)

theorem strictAsc_le_listMax {xs : List Int} (h : StrictAsc xs) (hne : xs ≠ []) :
    ∀ k ∈ xs, k ≤ listMax xs hne := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro k hk
      simp only [List.mem_singleton] at hk; subst hk; exact Int.le_refl _
    | cons y ys =>
      intro k hk
      have ih' := ih h.2 (List.cons_ne_nil y ys)
      rcases List.mem_cons.mp hk with rfl | hrest
      · exact Int.le_trans (Int.le_of_lt h.1) (ih' y (List.mem_cons_self ..))
      · exact ih' k hrest

theorem listMax_mem {xs : List Int} (hne : xs ≠ []) : listMax xs hne ∈ xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact List.mem_cons_self ..
    | cons y ys => exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys))

theorem listMax_eq_head_iff_len1 {x : Int} {xs : List Int} (h : StrictAsc (x :: xs)) :
    listMax (x :: xs) (List.cons_ne_nil x xs) = x → xs = [] := by
  intro heq
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hlt : x < y := h.1
    have hle : y ≤ listMax (y :: ys) (List.cons_ne_nil y ys) :=
      strictAsc_le_listMax h.2 (List.cons_ne_nil y ys) y (List.mem_cons_self ..)
    change listMax (y :: ys) (List.cons_ne_nil y ys) = x at heq
    omega

theorem mulCoeff_false_of_all_not_mem (xs ys : List Int) (m : Int)
    (h : ∀ x ∈ xs, (m - x) ∉ ys) : mulCoeff xs ys m = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mulCoeff]
    have hx : (m - x) ∉ ys := h x (List.mem_cons_self ..)
    have hxs : mulCoeff xs ys m = false := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    simp [hx, hxs]

theorem mulCoeff_true_of_unique_mem {xs ys : List Int} (hx : StrictAsc xs)
    (x0 : Int) (hx0 : x0 ∈ xs) (m : Int) (hy0 : (m - x0) ∈ ys)
    (huniq : ∀ x ∈ xs, x ≠ x0 → (m - x) ∉ ys) : mulCoeff xs ys m = true := by
  induction xs with
  | nil => cases hx0
  | cons x xs ih =>
    simp only [mulCoeff]
    rcases List.mem_cons.mp hx0 with rfl | hrest
    · have htail : mulCoeff xs ys m = false :=
        mulCoeff_false_of_all_not_mem xs ys m (fun z hz =>
          huniq z (List.mem_cons_of_mem x0 hz) (fun heq => by
            have := strictAsc_head_lt_mem hx z hz; omega))
      simp [hy0, htail]
    · have hne : x ≠ x0 := fun heq => by
        subst heq; have := strictAsc_head_lt_mem hx x hrest; omega
      have hnot : (m - x) ∉ ys := huniq x (List.mem_cons_self ..) hne
      have htail := ih (strictAsc_tail hx) hrest (fun z hz hzn =>
        huniq z (List.mem_cons_of_mem x hz) hzn)
      simp [hnot, htail]

/-- **Unit Characterization in `𝔽₂[t, t⁻¹]`:**
    Every unit `a ∈ 𝔽₂[t, t⁻¹]ˣ` is a single monomial (`a.supp.length = 1`). -/
theorem isUnit_length_one {a b : F2L} (h : SimpleCommRing.mul a b = SimpleCommRing.one) :
    a.supp.length = 1 := by
  have hsupp : lMul a.supp b.supp = [0] := congrArg F2L.supp h
  cases ha : a.supp with
  | nil => rw [ha] at hsupp; cases hsupp
  | cons x0 xs =>
    cases hb : b.supp with
    | nil =>
      have hnil : lMul a.supp b.supp = [] := by
        rw [lMul_comm a.asc b.asc, hb]; rfl
      rw [hnil] at hsupp; cases hsupp
    | cons y0 ys =>
      have hasc : StrictAsc (x0 :: xs) := ha ▸ a.asc
      have hbsc : StrictAsc (y0 :: ys) := hb ▸ b.asc
      have hneA : x0 :: xs ≠ [] := List.cons_ne_nil _ _
      have hneB : y0 :: ys ≠ [] := List.cons_ne_nil _ _
      let xMax := listMax (x0 :: xs) hneA
      let yMax := listMax (y0 :: ys) hneB
      have hmin_coeff : mulCoeff (x0 :: xs) (y0 :: ys) (x0 + y0) = true := by
        apply mulCoeff_true_of_unique_mem hasc x0 (List.mem_cons_self ..) (x0 + y0)
        · have : x0 + y0 - x0 = y0 := by omega
          rw [this]; exact List.mem_cons_self ..
        · intro x hx hne hmem
          have hxgt : x0 < x := by
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact absurd rfl hne
            · exact strictAsc_head_lt_mem hasc x hrest
          have hyge : y0 ≤ x0 + y0 - x := by
            rcases List.mem_cons.mp hmem with h1 | h1
            · omega
            · exact Int.le_of_lt (strictAsc_head_lt_mem hbsc _ h1)
          omega
      have hmin_in : (x0 + y0) ∈ lMul a.supp b.supp := by
        have hmb := mem_lMul_bool a.supp b.asc (x0 + y0)
        have hcoeff_eq : mulCoeff a.supp b.supp (x0 + y0) = true := by
          rw [ha, hb]; exact hmin_coeff
        rw [hcoeff_eq] at hmb
        exact of_decide_eq_true hmb
      rw [hsupp] at hmin_in
      have hmin0 : x0 + y0 = 0 := List.mem_singleton.mp hmin_in
      have hmax_coeff : mulCoeff (x0 :: xs) (y0 :: ys) (xMax + yMax) = true := by
        apply mulCoeff_true_of_unique_mem hasc xMax (listMax_mem hneA) (xMax + yMax)
        · have : xMax + yMax - xMax = yMax := by omega
          rw [this]; exact listMax_mem hneB
        · intro x hx hne hmem
          have hxle := strictAsc_le_listMax hasc hneA x hx
          have hyle := strictAsc_le_listMax hbsc hneB (xMax + yMax - x) hmem
          omega
      have hmax_in : (xMax + yMax) ∈ lMul a.supp b.supp := by
        have hmb := mem_lMul_bool a.supp b.asc (xMax + yMax)
        have hcoeff_eq : mulCoeff a.supp b.supp (xMax + yMax) = true := by
          rw [ha, hb]; exact hmax_coeff
        rw [hcoeff_eq] at hmb
        exact of_decide_eq_true hmb
      rw [hsupp] at hmax_in
      have hmax0 : xMax + yMax = 0 := List.mem_singleton.mp hmax_in
      have hx_le : x0 ≤ xMax := strictAsc_le_listMax hasc hneA x0 (List.mem_cons_self ..)
      have hy_le : y0 ≤ yMax := strictAsc_le_listMax hbsc hneB y0 (List.mem_cons_self ..)
      have hx_eq : xMax = x0 := by omega
      have hxs_nil : xs = [] := listMax_eq_head_iff_len1 hasc hx_eq
      subst hxs_nil
      rfl

/-- Any trinomial `t^p + t^q + t^r` with pairwise distinct exponents `p, q, r` has length 3,
    hence is NEVER a unit in `𝔽₂[t, t⁻¹]`. -/
theorem trinomial_not_unit {p q r : Int} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ d : F2L, SimpleCommRing.mul (SimpleCommRing.add (mon p) (SimpleCommRing.add (mon q) (mon r))) d ≠
      SimpleCommRing.one := by
  intro d h
  have hlen := isUnit_length_one h
  let tri := SimpleCommRing.add (mon p) (SimpleCommRing.add (mon q) (mon r))
  have hmem : ∀ k, k ∈ tri.supp ↔ (k = p ∨ k = q ∨ k = r) := by
    intro k
    have h1 := mem_lAdd_bool (mon p).asc (strictAsc_lAdd (mon q).supp (mon r).asc) k
    have h2 := mem_lAdd_bool (mon q).asc (mon r).asc k
    have h3 : decide (k ∈ tri.supp) = xor (decide (k = p)) (xor (decide (k = q)) (decide (k = r))) := by
      have htri : decide (k ∈ tri.supp) = decide (k ∈ lAdd (mon p).supp (lAdd (mon q).supp (mon r).supp)) :=
        decide_eq_decide.mpr Iff.rfl
      rw [htri, h1, h2]; simp [mon]
    constructor
    · intro hk
      rw [decide_eq_true hk] at h3
      by_cases e1 : k = p
      · exact Or.inl e1
      · by_cases e2 : k = q
        · exact Or.inr (Or.inl e2)
        · by_cases e3 : k = r
          · exact Or.inr (Or.inr e3)
          · simp [e1, e2, e3] at h3
    · intro hk
      apply of_decide_eq_true
      rw [h3]
      rcases hk with rfl | rfl | rfl
      · simp [hpq, hpr]
      · simp [Ne.symm hpq, hqr]
      · simp [Ne.symm hpr, Ne.symm hqr]
  cases hsupp : tri.supp with
  | nil => rw [hsupp] at hlen; cases hlen
  | cons u us =>
    rw [hsupp] at hlen
    have hus : us = [] := by cases us <;> simp_all
    subst hus
    have hp_in : p ∈ [u] := hsupp ▸ (hmem p).mpr (Or.inl rfl)
    have hq_in : q ∈ [u] := hsupp ▸ (hmem q).mpr (Or.inr (Or.inl rfl))
    have hp_eq : p = u := List.mem_singleton.mp hp_in
    have hq_eq : q = u := List.mem_singleton.mp hq_in
    exact hpq (hp_eq.trans hq_eq.symm)

/-- 1D Torus slice `(t^{wx}, t^{wy}, t^{wz}) ∈ TorusPt F2L`. -/
def ptOfWeights (wx wy wz : Int) : TorusPt F2L where
  x := mon wx
  xi := mon (-wx)
  y := mon wy
  yi := mon (-wy)
  z := mon wz
  zi := mon (-wz)
  hx := by rw [mon_mul, Int.add_right_neg]; rfl
  hy := by rw [mon_mul, Int.add_right_neg]; rfl
  hz := by rw [mon_mul, Int.add_right_neg]; rfl

theorem npow_mon (w : Int) (n : Nat) :
    SimpleCommRing.npow (mon w) n = mon (w * (n : Int)) := by
  induction n with
  | zero => simp [SimpleCommRing.npow, mon_zero]
  | succ k ih =>
    rw [SimpleCommRing.npow_succ, ih, mon_mul]
    congr 1; grind

theorem zpow_mon (w k : Int) :
    TorusPt.zpow (mon w) (mon (-w)) k = mon (w * k) := by
  cases k with
  | ofNat n =>
    simp only [TorusPt.zpow, Int.ofNat_eq_natCast]
    exact npow_mon w n
  | negSucc n =>
    simp only [TorusPt.zpow]
    rw [npow_mon (-w) (n + 1)]
    congr 1; rw [Int.negSucc_eq]; grind

theorem mon_ptOfWeights (wx wy wz i j k : Int) :
    TorusPt.mon (ptOfWeights wx wy wz) i j k = mon (wx * i + wy * j + wz * k) := by
  unfold TorusPt.mon ptOfWeights
  rw [zpow_mon, zpow_mon, zpow_mon, mon_mul, mon_mul]

end F2L

/-! ### Part 3: Characteristic-2 `4 × 4` Determinant Multiplicativity & Sparse Closed Forms -/

section Char2Det

variable {R : Type} [SimpleCommRing R]

/-- Characteristic-2 permanent/determinant of 4 rows `v0 v1 v2 v3 : Coset → R`. -/
def alt4 (v0 v1 v2 v3 : Coset → R) : R :=
  let m := SimpleCommRing.mul
  let a := SimpleCommRing.add
  let term (p0 p1 p2 p3 : Coset) : R := m (m (m (v0 p0) (v1 p1)) (v2 p2)) (v3 p3)
  Mat4.allPerms4.foldl (fun acc (_, p0, p1, p2, p3) => a acc (term p0 p1 p2 p3)) SimpleCommRing.zero

theorem neg_eq_self_char2 (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (x : R) :
    SimpleCommRing.neg x = x :=
  (SimpleCommRing.neg_eq_of_add_eq_zero (h2 x)).symm

theorem sub_eq_add_char2 (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (x y : R) :
    SimpleCommRing.sub x y = SimpleCommRing.add x y := by
  unfold SimpleCommRing.sub; rw [neg_eq_self_char2 h2]

theorem add_swap4 (a b c d : R) :
    SimpleCommRing.add (SimpleCommRing.add a b) (SimpleCommRing.add c d) =
    SimpleCommRing.add (SimpleCommRing.add a c) (SimpleCommRing.add b d) := by
  rw [SimpleCommRing.add_assoc a b, ← SimpleCommRing.add_assoc b c,
      SimpleCommRing.add_comm b c, SimpleCommRing.add_assoc c b, ← SimpleCommRing.add_assoc a]

/-- Helper: 4-way sum over `Coset`. -/
def sumCoset (f : Coset → R) : R :=
  SimpleCommRing.add
    (SimpleCommRing.add (f .e) (f .a))
    (SimpleCommRing.add (f .b) (f .ab))

theorem det4_eq_alt4_char2 (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (M : Mat4 R) :
    Mat4.det4 M = alt4 (M .e) (M .a) (M .b) (M .ab) := by
  unfold Mat4.det4 Mat4.det3 alt4 Mat4.allPerms4
  simp only [List.foldl, sub_eq_add_char2 h2, SimpleCommRing.left_distrib, SimpleCommRing.right_distrib,
             SimpleCommRing.zero_add, SimpleCommRing.mul_assoc]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  ac_rfl

theorem alt4_swap01 (v0 v1 v2 v3 : Coset → R) :
    alt4 v1 v0 v2 v3 = alt4 v0 v1 v2 v3 := by
  unfold alt4 Mat4.allPerms4
  simp only [List.foldl, SimpleCommRing.zero_add]
  have hmul : ∀ a b : R, SimpleCommRing.mul a b = SimpleCommRing.mul b a := SimpleCommRing.mul_comm
  simp only [hmul (v1 _) (v0 _)]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  ac_rfl

theorem alt4_eq01_zero (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (v v2 v3 : Coset → R) : alt4 v v v2 v3 = SimpleCommRing.zero := by
  have hcanon : alt4 v v v2 v3 =
      let g (a b c d : Coset) := SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (v a) (v b)) (v2 c)) (v3 d)
      let P (a b c d : Coset) := SimpleCommRing.add (g a b c d) (g b a c d)
      SimpleCommRing.add
        (SimpleCommRing.add
          (SimpleCommRing.add (P .e .a .b .ab) (P .e .a .ab .b))
          (SimpleCommRing.add (P .e .b .a .ab) (P .e .b .ab .a)))
        (SimpleCommRing.add
          (SimpleCommRing.add (P .e .ab .a .b) (P .e .ab .b .a))
          (SimpleCommRing.add
            (SimpleCommRing.add (P .a .b .e .ab) (P .a .b .ab .e))
            (SimpleCommRing.add
              (SimpleCommRing.add (P .a .ab .e .b) (P .a .ab .b .e))
              (SimpleCommRing.add (P .b .ab .e .a) (P .b .ab .a .e))))) := by
    unfold alt4 Mat4.allPerms4
    simp only [List.foldl, SimpleCommRing.zero_add]
    haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
    haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
    ac_rfl
  rw [hcanon]
  have hP0 : ∀ a b c d : Coset,
      SimpleCommRing.add
        (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (v a) (v b)) (v2 c)) (v3 d))
        (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (v b) (v a)) (v2 c)) (v3 d)) =
      SimpleCommRing.zero := fun a b c d => by
    rw [SimpleCommRing.mul_comm (v b) (v a)]; exact h2 _
  simp only [hP0, SimpleCommRing.add_zero]

theorem alt4_swap12 (v0 v1 v2 v3 : Coset → R) :
    alt4 v0 v2 v1 v3 = alt4 v0 v1 v2 v3 := by
  unfold alt4 Mat4.allPerms4
  simp only [List.foldl, SimpleCommRing.zero_add]
  have hmul : ∀ a b c d : R,
      SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul a b) c) d =
      SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul a c) b) d := fun a b c d => by
    rw [SimpleCommRing.mul_assoc a b c, SimpleCommRing.mul_comm b c, ← SimpleCommRing.mul_assoc a c b]
  simp only [hmul (v0 _) (v2 _)]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  ac_rfl

theorem alt4_swap23 (v0 v1 v2 v3 : Coset → R) :
    alt4 v0 v1 v3 v2 = alt4 v0 v1 v2 v3 := by
  unfold alt4 Mat4.allPerms4
  simp only [List.foldl, SimpleCommRing.zero_add]
  have hmul : ∀ a b c : R,
      SimpleCommRing.mul (SimpleCommRing.mul a b) c =
      SimpleCommRing.mul (SimpleCommRing.mul a c) b := fun a b c => by
    rw [SimpleCommRing.mul_assoc, SimpleCommRing.mul_comm b c, ← SimpleCommRing.mul_assoc]
  simp only [hmul (SimpleCommRing.mul (v0 _) (v1 _)) (v3 _)]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  ac_rfl

theorem alt4_add0 (u w v1 v2 v3 : Coset → R) :
    alt4 (fun j => SimpleCommRing.add (u j) (w j)) v1 v2 v3 =
      SimpleCommRing.add (alt4 u v1 v2 v3) (alt4 w v1 v2 v3) := by
  unfold alt4
  suffices h : ∀ (l : List (Int × Coset × Coset × Coset × Coset)) (acc1 acc2 : R),
      l.foldl (fun acc (_, p0, p1, p2, p3) =>
        SimpleCommRing.add acc (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.add (u p0) (w p0)) (v1 p1)) (v2 p2)) (v3 p3)))
        (SimpleCommRing.add acc1 acc2) =
      SimpleCommRing.add
        (l.foldl (fun acc (_, p0, p1, p2, p3) =>
          SimpleCommRing.add acc (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (u p0) (v1 p1)) (v2 p2)) (v3 p3))) acc1)
        (l.foldl (fun acc (_, p0, p1, p2, p3) =>
          SimpleCommRing.add acc (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (w p0) (v1 p1)) (v2 p2)) (v3 p3))) acc2) by
    have h0 := h Mat4.allPerms4 SimpleCommRing.zero SimpleCommRing.zero
    rw [SimpleCommRing.add_zero] at h0; exact h0
  intro l
  induction l with
  | nil => intro acc1 acc2; rfl
  | cons hd tl ih =>
    intro acc1 acc2
    rcases hd with ⟨_, p0, p1, p2, p3⟩
    simp only [List.foldl]
    have hstep : SimpleCommRing.add (SimpleCommRing.add acc1 acc2)
        (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.add (u p0) (w p0)) (v1 p1)) (v2 p2)) (v3 p3)) =
      SimpleCommRing.add
        (SimpleCommRing.add acc1 (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (u p0) (v1 p1)) (v2 p2)) (v3 p3)))
        (SimpleCommRing.add acc2 (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (w p0) (v1 p1)) (v2 p2)) (v3 p3))) := by
      simp only [SimpleCommRing.right_distrib]
      exact add_swap4 acc1 acc2 _ _
    rw [hstep]
    exact ih _ _

theorem alt4_scale0 (c : R) (u v1 v2 v3 : Coset → R) :
    alt4 (fun j => SimpleCommRing.mul c (u j)) v1 v2 v3 =
      SimpleCommRing.mul c (alt4 u v1 v2 v3) := by
  unfold alt4
  suffices h : ∀ (l : List (Int × Coset × Coset × Coset × Coset)) (acc : R),
      l.foldl (fun a (_, p0, p1, p2, p3) =>
        SimpleCommRing.add a (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul c (u p0)) (v1 p1)) (v2 p2)) (v3 p3)))
        (SimpleCommRing.mul c acc) =
      SimpleCommRing.mul c
        (l.foldl (fun a (_, p0, p1, p2, p3) =>
          SimpleCommRing.add a (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (u p0) (v1 p1)) (v2 p2)) (v3 p3))) acc) by
    have h0 := h Mat4.allPerms4 SimpleCommRing.zero
    rw [SimpleCommRing.mul_zero] at h0; exact h0
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨_, p0, p1, p2, p3⟩
    simp only [List.foldl]
    have hm : SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul c (u p0)) (v1 p1)) (v2 p2)) (v3 p3) =
        SimpleCommRing.mul c (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.mul (u p0) (v1 p1)) (v2 p2)) (v3 p3)) := by
      simp only [SimpleCommRing.mul_assoc]
    rw [hm, ← SimpleCommRing.left_distrib]
    exact ih _

theorem alt4_lin0 (f : Coset → R) (B : Mat4 R) (v1 v2 v3 : Coset → R) :
    alt4 (fun j => sumCoset (fun k => SimpleCommRing.mul (f k) (B k j))) v1 v2 v3 =
      sumCoset (fun k => SimpleCommRing.mul (f k) (alt4 (B k) v1 v2 v3)) := by
  unfold sumCoset
  rw [alt4_add0, alt4_add0, alt4_add0, alt4_scale0, alt4_scale0, alt4_scale0, alt4_scale0]

theorem alt4_lin1 (f : Coset → R) (B : Mat4 R) (v0 v2 v3 : Coset → R) :
    alt4 v0 (fun j => sumCoset (fun k => SimpleCommRing.mul (f k) (B k j))) v2 v3 =
      sumCoset (fun k => SimpleCommRing.mul (f k) (alt4 v0 (B k) v2 v3)) := by
  rw [← alt4_swap01, alt4_lin0]
  unfold sumCoset
  simp only [alt4_swap01]

theorem alt4_lin2 (f : Coset → R) (B : Mat4 R) (v0 v1 v3 : Coset → R) :
    alt4 v0 v1 (fun j => sumCoset (fun k => SimpleCommRing.mul (f k) (B k j))) v3 =
      sumCoset (fun k => SimpleCommRing.mul (f k) (alt4 v0 v1 (B k) v3)) := by
  rw [← alt4_swap12, alt4_lin1]
  unfold sumCoset
  simp only [alt4_swap12]

theorem alt4_lin3 (f : Coset → R) (B : Mat4 R) (v0 v1 v2 : Coset → R) :
    alt4 v0 v1 v2 (fun j => sumCoset (fun k => SimpleCommRing.mul (f k) (B k j))) =
      sumCoset (fun k => SimpleCommRing.mul (f k) (alt4 v0 v1 v2 (B k))) := by
  rw [← alt4_swap23, alt4_lin2]
  unfold sumCoset
  simp only [alt4_swap23]

/-- Helper collapsing the innermost `k3` sum in `det4_mul_char2` to at most 1 nonzero term. -/
def missingCoset (k0 k1 k2 : Coset) : Option Coset :=
  match k0, k1, k2 with
  | .e, .a, .b | .e, .b, .a | .a, .e, .b | .a, .b, .e | .b, .e, .a | .b, .a, .e => some .ab
  | .e, .a, .ab | .e, .ab, .a | .a, .e, .ab | .a, .ab, .e | .ab, .e, .a | .ab, .a, .e => some .b
  | .e, .b, .ab | .e, .ab, .b | .b, .e, .ab | .b, .ab, .e | .ab, .e, .b | .ab, .b, .e => some .a
  | .a, .b, .ab | .a, .ab, .b | .b, .a, .ab | .b, .ab, .a | .ab, .a, .b | .ab, .b, .a => some .e
  | _, _, _ => none

theorem sumCoset_alt4_k3 (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (f : Coset → R) (B : Mat4 R) (k0 k1 k2 : Coset) :
    sumCoset (fun k3 => SimpleCommRing.mul (f k3) (alt4 (B k0) (B k1) (B k2) (B k3))) =
      match missingCoset k0 k1 k2 with
      | some k3 => SimpleCommRing.mul (f k3) (alt4 (B .e) (B .a) (B .b) (B .ab))
      | none => SimpleCommRing.zero := by
  have heq01 : ∀ u v2 v3 : Coset → R, alt4 u u v2 v3 = SimpleCommRing.zero := alt4_eq01_zero h2
  have heq02 : ∀ u v1 v3 : Coset → R, alt4 u v1 u v3 = SimpleCommRing.zero := fun u v1 v3 => by
    rw [← alt4_swap12]; exact heq01 u v1 v3
  have heq03 : ∀ u v1 v2 : Coset → R, alt4 u v1 v2 u = SimpleCommRing.zero := fun u v1 v2 => by
    rw [← alt4_swap23]; exact heq02 u v1 v2
  have heq12 : ∀ v0 u v3 : Coset → R, alt4 v0 u u v3 = SimpleCommRing.zero := fun v0 u v3 => by
    rw [← alt4_swap01]; exact heq02 u v0 v3
  have heq13 : ∀ v0 u v2 : Coset → R, alt4 v0 u v2 u = SimpleCommRing.zero := fun v0 u v2 => by
    rw [← alt4_swap23]; exact heq12 v0 u v2
  have heq23 : ∀ v0 v1 u : Coset → R, alt4 v0 v1 u u = SimpleCommRing.zero := fun v0 v1 u => by
    rw [← alt4_swap12]; exact heq13 v0 u v1
  have h02 : ∀ u0 u1 u2 u3 : Coset → R, alt4 u2 u1 u0 u3 = alt4 u0 u1 u2 u3 := fun u0 u1 u2 u3 => by
    rw [alt4_swap01 u1 u2 u0 u3, alt4_swap12 u1 u0 u2 u3, alt4_swap01 u0 u1 u2 u3]
  have h13 : ∀ u0 u1 u2 u3 : Coset → R, alt4 u0 u3 u2 u1 = alt4 u0 u1 u2 u3 := fun u0 u1 u2 u3 => by
    rw [alt4_swap12 u0 u2 u3 u1, alt4_swap23 u0 u2 u1 u3, alt4_swap12 u0 u1 u2 u3]
  have h03 : ∀ u0 u1 u2 u3 : Coset → R, alt4 u3 u1 u2 u0 = alt4 u0 u1 u2 u3 := fun u0 u1 u2 u3 => by
    rw [alt4_swap23 u3 u1 u0 u2, h02 u0 u1 u3 u2, alt4_swap23 u0 u1 u2 u3]
  have hperm : ∀ p0 p1 p2 p3 : Coset,
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      alt4 (B p0) (B p1) (B p2) (B p3) = alt4 (B .e) (B .a) (B .b) (B .ab) := by
    have hsort3 : ∀ q1 q2 q3 : Coset,
        q1 ≠ .e → q2 ≠ .e → q3 ≠ .e → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
        alt4 (B .e) (B q1) (B q2) (B q3) = alt4 (B .e) (B .a) (B .b) (B .ab) := by
      intro q1 q2 q3 h1 h2 h3 h12 h13' h23
      match q1, q2, q3 with
      | .a, .b, .ab => rfl
      | .a, .ab, .b => exact alt4_swap23 (B .e) (B .a) (B .b) (B .ab)
      | .b, .a, .ab => exact alt4_swap12 (B .e) (B .a) (B .b) (B .ab)
      | .b, .ab, .a =>
        exact (alt4_swap23 (B .e) (B .b) (B .a) (B .ab)).trans (alt4_swap12 (B .e) (B .a) (B .b) (B .ab))
      | .ab, .a, .b =>
        exact (alt4_swap12 (B .e) (B .a) (B .ab) (B .b)).trans (alt4_swap23 (B .e) (B .a) (B .b) (B .ab))
      | .ab, .b, .a => exact h13 (B .e) (B .a) (B .b) (B .ab)
      | .e, _, _ => exact absurd rfl h1
      | _, .e, _ => exact absurd rfl h2
      | _, _, .e => exact absurd rfl h3
      | .a, .a, _ | .b, .b, _ | .ab, .ab, _ => exact absurd rfl h12
      | .a, _, .a | .b, _, .b | .ab, _, .ab => exact absurd rfl h13'
      | _, .a, .a | _, .b, .b | _, .ab, .ab => exact absurd rfl h23
    intro p0 p1 p2 p3 h01 h02' h03' h12 h13' h23
    match p0, p1, p2, p3 with
    | .e, q1, q2, q3 => exact hsort3 q1 q2 q3 (Ne.symm h01) (Ne.symm h02') (Ne.symm h03') h12 h13' h23
    | q0, .e, q2, q3 =>
      exact (alt4_swap01 (B .e) (B q0) (B q2) (B q3)).trans
        (hsort3 q0 q2 q3 h01 (Ne.symm h12) (Ne.symm h13') h02' h03' h23)
    | q0, q1, .e, q3 =>
      exact (h02 (B .e) (B q1) (B q0) (B q3)).trans
        (hsort3 q1 q0 q3 h12 h02' (Ne.symm h23) (Ne.symm h01) h13' h03')
    | q0, q1, q2, .e =>
      exact (h03 (B .e) (B q1) (B q2) (B q0)).trans
        (hsort3 q1 q2 q0 h13' h23 h03' h12 (Ne.symm h01) (Ne.symm h02'))
    | .a, .a, _, _ | .b, .b, _, _ | .ab, .ab, _, _ => exact absurd rfl h01
    | .a, _, .a, _ | .b, _, .b, _ | .ab, _, .ab, _ => exact absurd rfl h02'
    | .a, _, _, .a | .b, _, _, .b | .ab, _, _, .ab => exact absurd rfl h03'
    | _, .a, .a, _ | _, .b, .b, _ | _, .ab, .ab, _ => exact absurd rfl h12
    | _, .a, _, .a | _, .b, _, .b | _, .ab, _, .ab => exact absurd rfl h13'
    | _, _, .a, .a | _, _, .b, .b | _, _, .ab, .ab => exact absurd rfl h23
  cases k0 <;> cases k1 <;> cases k2 <;>
    simp only [sumCoset, missingCoset, heq01, heq02, heq03, heq12, heq13, heq23,
               SimpleCommRing.mul_zero, SimpleCommRing.add_zero, SimpleCommRing.zero_add]
  all_goals first
    | rfl
    | (congr 1; apply hperm <;> decide)

private theorem sumCoset_expand (f : Coset → R) :
    sumCoset f = SimpleCommRing.add (SimpleCommRing.add (f .e) (f .a)) (SimpleCommRing.add (f .b) (f .ab)) := rfl

/-- **Theorem M2a (`det4_mul_char2`):**
    Exact `4 × 4` determinant multiplicativity `det₄(A · B) = det₄(A) · det₄(B)` over ANY
    characteristic-2 commutative ring `[SimpleCommRing R]`. -/
theorem det4_mul_char2 (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (A B : Mat4 R) :
    Mat4.det4 (Mat4.mul A B) = SimpleCommRing.mul (Mat4.det4 A) (Mat4.det4 B) := by
  rw [det4_eq_alt4_char2 h2, det4_eq_alt4_char2 h2, det4_eq_alt4_char2 h2]
  have hrow : ∀ i : Coset, Mat4.mul A B i = fun j => sumCoset (fun k => SimpleCommRing.mul (A i k) (B k j)) :=
    fun i => rfl
  rw [hrow .e, hrow .a, hrow .b, hrow .ab]
  rw [alt4_lin0]
  have hstep1 : ∀ k0, alt4 (B k0)
      (fun j => sumCoset (fun k => SimpleCommRing.mul (A .a k) (B k j)))
      (fun j => sumCoset (fun k => SimpleCommRing.mul (A .b k) (B k j)))
      (fun j => sumCoset (fun k => SimpleCommRing.mul (A .ab k) (B k j))) =
      sumCoset (fun k1 => SimpleCommRing.mul (A .a k1)
        (sumCoset (fun k2 => SimpleCommRing.mul (A .b k2)
          (match missingCoset k0 k1 k2 with
           | some k3 => SimpleCommRing.mul (A .ab k3) (alt4 (B .e) (B .a) (B .b) (B .ab))
           | none => SimpleCommRing.zero)))) := by
    intro k0
    rw [alt4_lin1]
    have hstep2 : ∀ k1, alt4 (B k0) (B k1)
        (fun j => sumCoset (fun k => SimpleCommRing.mul (A .b k) (B k j)))
        (fun j => sumCoset (fun k => SimpleCommRing.mul (A .ab k) (B k j))) =
        sumCoset (fun k2 => SimpleCommRing.mul (A .b k2)
          (match missingCoset k0 k1 k2 with
           | some k3 => SimpleCommRing.mul (A .ab k3) (alt4 (B .e) (B .a) (B .b) (B .ab))
           | none => SimpleCommRing.zero)) := by
      intro k1
      rw [alt4_lin2]
      have hstep3 : ∀ k2, alt4 (B k0) (B k1) (B k2)
          (fun j => sumCoset (fun k => SimpleCommRing.mul (A .ab k) (B k j))) =
          match missingCoset k0 k1 k2 with
          | some k3 => SimpleCommRing.mul (A .ab k3) (alt4 (B .e) (B .a) (B .b) (B .ab))
          | none => SimpleCommRing.zero := by
        intro k2
        rw [alt4_lin3, sumCoset_alt4_k3 h2]
      simp only [hstep3]
    simp only [hstep2]
  simp only [hstep1]
  unfold sumCoset alt4 Mat4.allPerms4
  simp only [missingCoset, List.foldl, SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib,
             SimpleCommRing.mul_assoc]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  ac_rfl

theorem det4_one : Mat4.det4 (Mat4.one : Mat4 R) = SimpleCommRing.one := by
  simp [Mat4.det4, Mat4.det3, Mat4.one, SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
        SimpleCommRing.add_zero, SimpleCommRing.zero_add, SimpleCommRing.sub,
        SimpleCommRing.neg_zero, SimpleCommRing.one_mul, SimpleCommRing.mul_one]

/-- Block-diagonal `{e, a} ⊕ {b, ab}` determinant factorization in characteristic 2. -/
theorem det4_block_ea (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (M : Mat4 R)
    (h1 : M .e .b = SimpleCommRing.zero) (h2' : M .e .ab = SimpleCommRing.zero)
    (h3 : M .a .b = SimpleCommRing.zero) (h4 : M .a .ab = SimpleCommRing.zero)
    (h5 : M .b .e = SimpleCommRing.zero) (h6 : M .b .a = SimpleCommRing.zero)
    (h7 : M .ab .e = SimpleCommRing.zero) (h8 : M .ab .a = SimpleCommRing.zero) :
    Mat4.det4 M = SimpleCommRing.mul
      (SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .a .a)) (SimpleCommRing.mul (M .e .a) (M .a .e)))
      (SimpleCommRing.add (SimpleCommRing.mul (M .b .b) (M .ab .ab)) (SimpleCommRing.mul (M .b .ab) (M .ab .b))) := by
  simp only [Mat4.det4, Mat4.det3, h1, h2', h3, h4, h5, h6, h7, h8, sub_eq_add_char2 h2,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib, SimpleCommRing.mul_assoc]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Block-diagonal `{e, b} ⊕ {a, ab}` determinant factorization in characteristic 2. -/
theorem det4_block_eb (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (M : Mat4 R)
    (h1 : M .e .a = SimpleCommRing.zero) (h2' : M .e .ab = SimpleCommRing.zero)
    (h3 : M .b .a = SimpleCommRing.zero) (h4 : M .b .ab = SimpleCommRing.zero)
    (h5 : M .a .e = SimpleCommRing.zero) (h6 : M .a .b = SimpleCommRing.zero)
    (h7 : M .ab .e = SimpleCommRing.zero) (h8 : M .ab .b = SimpleCommRing.zero) :
    Mat4.det4 M = SimpleCommRing.mul
      (SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .b .b)) (SimpleCommRing.mul (M .e .b) (M .b .e)))
      (SimpleCommRing.add (SimpleCommRing.mul (M .a .a) (M .ab .ab)) (SimpleCommRing.mul (M .a .ab) (M .ab .a))) := by
  simp only [Mat4.det4, Mat4.det3, h1, h2', h3, h4, h5, h6, h7, h8, sub_eq_add_char2 h2,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib, SimpleCommRing.mul_assoc]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Block-diagonal `{e, ab} ⊕ {a, b}` determinant factorization in characteristic 2. -/
theorem det4_block_eab (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (M : Mat4 R)
    (h1 : M .e .a = SimpleCommRing.zero) (h2' : M .e .b = SimpleCommRing.zero)
    (h3 : M .ab .a = SimpleCommRing.zero) (h4 : M .ab .b = SimpleCommRing.zero)
    (h5 : M .a .e = SimpleCommRing.zero) (h6 : M .a .ab = SimpleCommRing.zero)
    (h7 : M .b .e = SimpleCommRing.zero) (h8 : M .b .ab = SimpleCommRing.zero) :
    Mat4.det4 M = SimpleCommRing.mul
      (SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .ab .ab)) (SimpleCommRing.mul (M .e .ab) (M .ab .e)))
      (SimpleCommRing.add (SimpleCommRing.mul (M .a .a) (M .b .b)) (SimpleCommRing.mul (M .a .b) (M .b .a))) := by
  simp only [Mat4.det4, Mat4.det3, h1, h2', h3, h4, h5, h6, h7, h8, sub_eq_add_char2 h2,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib, SimpleCommRing.mul_assoc]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Sparse 3-coset determinant closed form (`(a, b)` pattern: missing `(row, row·ab)` entries). -/
theorem det4_sparse_ab (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (M : Mat4 R)
    (hd0 : M .e .e = SimpleCommRing.one) (hd1 : M .a .a = SimpleCommRing.one)
    (hd2 : M .b .b = SimpleCommRing.one) (hd3 : M .ab .ab = SimpleCommRing.one)
    (hz0 : M .e .ab = SimpleCommRing.zero) (hz1 : M .a .b = SimpleCommRing.zero)
    (hz2 : M .b .a = SimpleCommRing.zero) (hz3 : M .ab .e = SimpleCommRing.zero) :
    Mat4.det4 M =
      let a := SimpleCommRing.add
      let m := SimpleCommRing.mul
      a (a (a (a SimpleCommRing.one (m (M .e .a) (M .a .e)))
              (a (m (M .b .ab) (M .ab .b)) (m (M .e .b) (M .b .e))))
           (a (m (M .a .ab) (M .ab .a))
              (m (m (M .e .a) (M .a .e)) (m (M .b .ab) (M .ab .b)))))
        (a (m (m (M .e .b) (M .b .e)) (m (M .a .ab) (M .ab .a)))
           (a (m (m (M .e .a) (M .ab .b)) (m (M .a .ab) (M .b .e)))
              (m (m (M .a .e) (M .b .ab)) (m (M .e .b) (M .ab .a))))) := by
  simp only [Mat4.det4, Mat4.det3, sub_eq_add_char2 h2,
             hd0, hd1, hd2, hd3, hz0, hz1, hz2, hz3,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.one_mul, SimpleCommRing.mul_one,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Sparse 3-coset determinant closed form (`(a, ab)` pattern: missing `(row, row·b)` entries). -/
theorem det4_sparse_aab (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (M : Mat4 R)
    (hd0 : M .e .e = SimpleCommRing.one) (hd1 : M .a .a = SimpleCommRing.one)
    (hd2 : M .b .b = SimpleCommRing.one) (hd3 : M .ab .ab = SimpleCommRing.one)
    (hz0 : M .e .b = SimpleCommRing.zero) (hz1 : M .a .ab = SimpleCommRing.zero)
    (hz2 : M .b .e = SimpleCommRing.zero) (hz3 : M .ab .a = SimpleCommRing.zero) :
    Mat4.det4 M =
      let a := SimpleCommRing.add
      let m := SimpleCommRing.mul
      a (a (a (a SimpleCommRing.one (m (M .e .a) (M .a .e)))
              (a (m (M .b .ab) (M .ab .b)) (m (M .e .ab) (M .ab .e))))
           (a (m (M .a .b) (M .b .a))
              (m (m (M .e .a) (M .a .e)) (m (M .b .ab) (M .ab .b)))))
        (a (m (m (M .e .ab) (M .ab .e)) (m (M .a .b) (M .b .a)))
           (a (m (m (M .e .a) (M .b .ab)) (m (M .a .b) (M .ab .e)))
              (m (m (M .a .e) (M .ab .b)) (m (M .e .ab) (M .b .a))))) := by
  simp only [Mat4.det4, Mat4.det3, sub_eq_add_char2 h2,
             hd0, hd1, hd2, hd3, hz0, hz1, hz2, hz3,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.one_mul, SimpleCommRing.mul_one,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Sparse 3-coset determinant closed form (`(b, ab)` pattern: missing `(row, row·a)` entries). -/
theorem det4_sparse_bab (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero)
    (M : Mat4 R)
    (hd0 : M .e .e = SimpleCommRing.one) (hd1 : M .a .a = SimpleCommRing.one)
    (hd2 : M .b .b = SimpleCommRing.one) (hd3 : M .ab .ab = SimpleCommRing.one)
    (hz0 : M .e .a = SimpleCommRing.zero) (hz1 : M .a .e = SimpleCommRing.zero)
    (hz2 : M .b .ab = SimpleCommRing.zero) (hz3 : M .ab .b = SimpleCommRing.zero) :
    Mat4.det4 M =
      let a := SimpleCommRing.add
      let m := SimpleCommRing.mul
      a (a (a (a SimpleCommRing.one (m (M .e .b) (M .b .e)))
              (a (m (M .a .ab) (M .ab .a)) (m (M .e .ab) (M .ab .e))))
           (a (m (M .a .b) (M .b .a))
              (m (m (M .e .b) (M .b .e)) (m (M .a .ab) (M .ab .a)))))
        (a (m (m (M .e .ab) (M .ab .e)) (m (M .a .b) (M .b .a)))
           (a (m (m (M .e .b) (M .a .ab)) (m (M .b .a) (M .ab .e)))
              (m (m (M .b .e) (M .ab .a)) (m (M .e .ab) (M .a .b))))) := by
  simp only [Mat4.det4, Mat4.det3, sub_eq_add_char2 h2,
             hd0, hd1, hd2, hd3, hz0, hz1, hz2, hz3,
             SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
             SimpleCommRing.one_mul, SimpleCommRing.mul_one,
             SimpleCommRing.add_zero, SimpleCommRing.zero_add,
             SimpleCommRing.left_distrib, SimpleCommRing.right_distrib]
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  haveI : Std.Associative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.mul (R := R)) := ⟨SimpleCommRing.mul_comm⟩
  ac_rfl

/-- Characteristic-2 helper: `1 + p + q + 1 + 1 + 1 + 1 + 1 + 1 = 1 + p + q`! -/
theorem char2_seven_ones (h2 : ∀ x : R, SimpleCommRing.add x x = SimpleCommRing.zero) (p q : R) :
    let a := SimpleCommRing.add
    let o := SimpleCommRing.one (R := R)
    a (a (a (a o p) (a q o)) (a o o)) (a o (a o o)) = a o (a p q) := by
  have h11 : SimpleCommRing.add (SimpleCommRing.one (R := R)) SimpleCommRing.one = SimpleCommRing.zero := h2 _
  haveI : Std.Associative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := R)) := ⟨SimpleCommRing.add_comm⟩
  calc SimpleCommRing.add (SimpleCommRing.add (SimpleCommRing.add (SimpleCommRing.add SimpleCommRing.one p)
          (SimpleCommRing.add q SimpleCommRing.one)) (SimpleCommRing.add SimpleCommRing.one SimpleCommRing.one))
          (SimpleCommRing.add SimpleCommRing.one (SimpleCommRing.add SimpleCommRing.one SimpleCommRing.one))
      = SimpleCommRing.add (SimpleCommRing.add SimpleCommRing.one (SimpleCommRing.add p q))
          (SimpleCommRing.add (SimpleCommRing.add SimpleCommRing.one SimpleCommRing.one)
            (SimpleCommRing.add (SimpleCommRing.add SimpleCommRing.one SimpleCommRing.one)
              (SimpleCommRing.add SimpleCommRing.one SimpleCommRing.one))) := by ac_rfl
    _ = SimpleCommRing.add SimpleCommRing.one (SimpleCommRing.add p q) := by
          simp only [h11, SimpleCommRing.add_zero]

end Char2Det

/-! ### Part 4: Connecting `F2RingEq` to `blochEval` over `F2L` (`blochDet_isUnit_of_isF2Unit`) -/

def toF2LGroupRing (S : List ElemP) : GroupRingElem F2L :=
  S.map (fun g => (g, SimpleCommRing.one))

theorem blochEval_toF2L_cons (g : ElemP) (rest : List ElemP) (pt : TorusPt F2L) :
    GroupRingElem.blochEval (toF2LGroupRing (g :: rest)) pt =
      Mat4.add (GroupRingElem.blochSingle g SimpleCommRing.one pt)
        (GroupRingElem.blochEval (toF2LGroupRing rest) pt) := by
  have h1 : toF2LGroupRing (g :: rest) = GroupRingElem.add [(g, SimpleCommRing.one)] (toF2LGroupRing rest) := rfl
  rw [h1, GroupRingElem.blochEval_add]
  have hsingle : GroupRingElem.blochEval [(g, SimpleCommRing.one)] pt =
      GroupRingElem.blochSingle g SimpleCommRing.one pt := by
    funext i j
    simp [GroupRingElem.blochEval, Mat4.add, Mat4.zero, SimpleCommRing.zero_add]
  rw [hsingle]

theorem blochEval_toF2L_append (A B : List ElemP) (pt : TorusPt F2L) :
    GroupRingElem.blochEval (toF2LGroupRing (A ++ B)) pt =
      Mat4.add (GroupRingElem.blochEval (toF2LGroupRing A) pt)
        (GroupRingElem.blochEval (toF2LGroupRing B) pt) := by
  unfold toF2LGroupRing
  rw [List.map_append]
  exact GroupRingElem.blochEval_add _ _ pt

theorem blochEval_toF2L_mul (A B : List ElemP) (pt : TorusPt F2L) :
    GroupRingElem.blochEval (toF2LGroupRing (mulF2 A B)) pt =
      Mat4.mul (GroupRingElem.blochEval (toF2LGroupRing A) pt)
        (GroupRingElem.blochEval (toF2LGroupRing B) pt) := by
  rw [← GroupRingElem.blochEval_mul]
  congr 1
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [toF2LGroupRing, mulF2, List.map_cons, List.flatMap_cons, List.map_append, List.map_map,
               GroupRingElem.mul, SimpleCommRing.one_mul] at ih ⊢
    rw [ih]
    rfl

theorem blochEval_zero_of_coeffF2_false :
    ∀ (n : Nat) (L : List ElemP), L.length = n → (∀ g, coeffF2 L g = false) →
      ∀ pt : TorusPt F2L, GroupRingElem.blochEval (toF2LGroupRing L) pt = Mat4.zero := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih L hlen hzero pt
  cases L with
  | nil => rfl
  | cons x rest =>
    have hrx : coeffF2 rest x = true := by
      have hx := hzero x
      simp only [coeffF2, decide_true] at hx
      cases h : coeffF2 rest x <;> simp_all
    rcases List.append_of_mem (mem_of_coeffF2_true hrx) with ⟨pre, post, hrest⟩
    subst hrest
    let L' := pre ++ post
    have hlen' : L'.length < n := by
      simp only [L', List.length_cons, List.length_append] at hlen ⊢; omega
    have hzero' : ∀ g, coeffF2 L' g = false := by
      intro g
      have hg := hzero g
      simp only [coeffF2, coeffF2_append] at hg
      rw [show coeffF2 L' g = xor (coeffF2 pre g) (coeffF2 post g) from coeffF2_append pre post g]
      cases h1 : decide (x = g) <;> cases h2 : coeffF2 pre g <;> cases h3 : coeffF2 post g <;>
        simp_all
    have hih := ih L'.length hlen' L' rfl hzero' pt
    rw [blochEval_toF2L_cons, blochEval_toF2L_append, blochEval_toF2L_cons]
    funext i j
    have hih_ij := congrFun (congrFun hih i) j
    rw [blochEval_toF2L_append] at hih_ij
    simp only [Mat4.add, Mat4.zero] at hih_ij ⊢
    haveI : Std.Associative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_assoc⟩
    haveI : Std.Commutative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_comm⟩
    calc SimpleCommRing.add
            (GroupRingElem.blochSingle x SimpleCommRing.one pt i j)
            (SimpleCommRing.add (GroupRingElem.blochEval (toF2LGroupRing pre) pt i j)
              (SimpleCommRing.add (GroupRingElem.blochSingle x SimpleCommRing.one pt i j)
                (GroupRingElem.blochEval (toF2LGroupRing post) pt i j)))
        = SimpleCommRing.add
            (SimpleCommRing.add (GroupRingElem.blochSingle x SimpleCommRing.one pt i j)
              (GroupRingElem.blochSingle x SimpleCommRing.one pt i j))
            (SimpleCommRing.add (GroupRingElem.blochEval (toF2LGroupRing pre) pt i j)
              (GroupRingElem.blochEval (toF2LGroupRing post) pt i j)) := by ac_rfl
      _ = SimpleCommRing.zero := by
            rw [F2L.add_self_scr, SimpleCommRing.zero_add, hih_ij]

theorem blochEval_eq_of_F2RingEq {A B : List ElemP} (h : F2RingEq A B) (pt : TorusPt F2L) :
    GroupRingElem.blochEval (toF2LGroupRing A) pt = GroupRingElem.blochEval (toF2LGroupRing B) pt := by
  have hall : ∀ g, coeffF2 (A ++ B) g = false := by
    intro g; rw [coeffF2_append, h g]; cases coeffF2 B g <;> rfl
  have h0 := blochEval_zero_of_coeffF2_false (A ++ B).length (A ++ B) rfl hall pt
  rw [blochEval_toF2L_append] at h0
  funext i j
  have hij := congrFun (congrFun h0 i) j
  simp only [Mat4.add, Mat4.zero] at hij
  have hstep := congrArg (fun z => SimpleCommRing.add z (GroupRingElem.blochEval (toF2LGroupRing B) pt i j)) hij
  rw [SimpleCommRing.add_assoc, F2L.add_self_scr, SimpleCommRing.add_zero, SimpleCommRing.zero_add] at hstep
  exact hstep

/-- **Theorem M2b (`blochDet_isUnit_of_isF2Unit`):**
    For EVERY unit `S ∈ 𝔽₂[P]ˣ` and EVERY 1D torus slice `pt : TorusPt F2L`,
    `det₄(Ψ(S)(pt))` is a unit in `𝔽₂[t, t⁻¹]` (hence a single monomial!). -/
theorem blochDet_isUnit_of_isF2Unit {S : List ElemP} (hu : IsF2Unit S) (pt : TorusPt F2L) :
    ∃ d : F2L, SimpleCommRing.mul (Mat4.det4 (GroupRingElem.blochEval (toF2LGroupRing S) pt)) d =
      SimpleCommRing.one := by
  rcases hu with ⟨_, T, hST, _⟩
  refine ⟨Mat4.det4 (GroupRingElem.blochEval (toF2LGroupRing T) pt), ?_⟩
  rw [← det4_mul_char2 F2L.add_self_scr, ← blochEval_toF2L_mul]
  rw [blochEval_eq_of_F2RingEq hST pt]
  have h1 : toF2LGroupRing [ElemP.one] = (GroupRingElem.one : GroupRingElem F2L) := rfl
  rw [h1, GroupRingElem.blochEval_one, det4_one]

/-! ### Part 5: Exhaustive 16-Coset Support-3 Impossibility (`no_unit_support_3`) -/

theorem blochEval3_entry (h1 h2 : ElemP) (wx wy wz : Int) (row col : Coset) :
    GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, h1, h2]) (F2L.ptOfWeights wx wy wz) row col =
      SimpleCommRing.add
        (GroupRingElem.blochSingle ElemP.one SimpleCommRing.one (F2L.ptOfWeights wx wy wz) row col)
        (SimpleCommRing.add
          (GroupRingElem.blochSingle h1 SimpleCommRing.one (F2L.ptOfWeights wx wy wz) row col)
          (GroupRingElem.blochSingle h2 SimpleCommRing.one (F2L.ptOfWeights wx wy wz) row col)) := by
  rw [blochEval_toF2L_cons, blochEval_toF2L_cons, blochEval_toF2L_cons]
  simp only [toF2LGroupRing, List.map_nil, GroupRingElem.blochEval, List.foldl, Mat4.add, Mat4.zero,
             SimpleCommRing.add_zero]

/-- Base-`M` injectivity helper for 1-coset (`N ≅ ℤ³`) support-3 elimination. -/
theorem baseM_inj (M : Int) (hM : 3 ≤ M) (x y z : Int)
    (hx : -(M / 2) < x ∧ x < M / 2) (hy : -(M / 2) < y ∧ y < M / 2)
    (hlin : x + M * y + (M * M) * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hM0 : (0 : Int) ≤ M := by omega
  have hMM0 : (0 : Int) ≤ M * M := Int.mul_nonneg hM0 hM0
  have hz0 : z = 0 := by
    by_cases hz : z = 0
    · exact hz
    · have hMy_u : M * y ≤ M * (M / 2 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) hM0
      have hMy_l : M * (-(M / 2 - 1)) ≤ M * y := Int.mul_le_mul_of_nonneg_left (by omega) hM0
      have hneg : M * (-(M / 2 - 1)) = -(M * (M / 2 - 1)) := Int.mul_neg _ _
      have hhalf : M / 2 - 1 + 1 ≤ M := by omega
      have h1 : M * (M / 2 - 1) + M = M * (M / 2 - 1 + 1) := by grind
      have h2 : M * (M / 2 - 1 + 1) ≤ M * M := Int.mul_le_mul_of_nonneg_left hhalf hM0
      have hlt_xy : -(M * M) < x + M * y ∧ x + M * y < M * M := by omega
      have hcases : z ≤ -1 ∨ 1 ≤ z := by omega
      rcases hcases with hzn | hzp
      · have hmz : (M * M) * z ≤ -(M * M) := by
          have := Int.mul_le_mul_of_nonneg_left hzn hMM0
          grind
        omega
      · have hmz : M * M ≤ (M * M) * z := by
          have := Int.mul_le_mul_of_nonneg_left hzp hMM0
          grind
        omega
  subst hz0
  simp only [Int.mul_zero, Int.add_zero] at hlin
  have hy0 : y = 0 := by
    by_cases hyz : y = 0
    · exact hyz
    · have hcases : y ≤ -1 ∨ 1 ≤ y := by omega
      rcases hcases with hyn | hyp
      · have hmy : M * y ≤ -M := by
          have := Int.mul_le_mul_of_nonneg_left hyn hM0
          grind
        omega
      · have hmy : M ≤ M * y := by
          have := Int.mul_le_mul_of_nonneg_left hyp hM0
          grind
        omega
  subst hy0
  omega

theorem no_unit3_ee {a1 b1 c1 a2 b2 c2 : Int}
    (hne1 : (⟨a1, b1, c1, .e⟩ : ElemP) ≠ ElemP.one)
    (hne2 : (⟨a2, b2, c2, .e⟩ : ElemP) ≠ ElemP.one)
    (hne12 : (⟨a1, b1, c1, .e⟩ : ElemP) ≠ ⟨a2, b2, c2, .e⟩) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .e⟩] := by
  intro hu
  let B : Nat := a1.natAbs + b1.natAbs + c1.natAbs + a2.natAbs + b2.natAbs + c2.natAbs
  let M : Int := 2 * (B : Int) + 3
  have hM : 3 ≤ M := by omega
  have hM2 : (B : Int) < M / 2 := by omega
  have ha1_b : -(M / 2) < a1 ∧ a1 < M / 2 := by omega
  have hb1_b : -(M / 2) < b1 ∧ b1 < M / 2 := by omega
  have ha2_b : -(M / 2) < a2 ∧ a2 < M / 2 := by omega
  have hb2_b : -(M / 2) < b2 ∧ b2 < M / 2 := by omega
  have hd_a : -(M / 2) < a1 - a2 ∧ a1 - a2 < M / 2 := by omega
  have hd_b : -(M / 2) < b1 - b2 ∧ b1 - b2 < M / 2 := by omega
  rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights 1 M (M * M)) with ⟨d, hd⟩
  let Mat := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .e⟩])
      (F2L.ptOfWeights 1 M (M * M))
  have hoff : ∀ r c : Coset, r ≠ c → Mat r c = SimpleCommRing.zero := by
    intro r c hrc
    show GroupRingElem.blochEval _ _ r c = _
    rw [blochEval3_entry]
    cases r <;> cases c <;> first | exact absurd rfl hrc |
      simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero]
  have hdet : Mat4.det4 Mat = SimpleCommRing.mul (Mat .e .e)
      (SimpleCommRing.mul (Mat .a .a) (SimpleCommRing.mul (Mat .b .b) (Mat .ab .ab))) := by
    simp only [Mat4.det4, Mat4.det3, sub_eq_add_char2 F2L.add_self_scr,
               hoff .e .a (by decide), hoff .e .b (by decide), hoff .e .ab (by decide),
               hoff .a .e (by decide), hoff .a .b (by decide), hoff .a .ab (by decide),
               hoff .b .e (by decide), hoff .b .a (by decide), hoff .b .ab (by decide),
               hoff .ab .e (by decide), hoff .ab .a (by decide), hoff .ab .b (by decide),
               SimpleCommRing.mul_zero, SimpleCommRing.zero_mul,
               SimpleCommRing.add_zero, SimpleCommRing.zero_add, SimpleCommRing.mul_assoc]
  rw [hdet, SimpleCommRing.mul_assoc] at hd
  have hee : Mat .e .e = SimpleCommRing.add (F2L.mon 0)
      (SimpleCommRing.add (F2L.mon (a1 + M * b1 + (M * M) * c1))
        (F2L.mon (a2 + M * b2 + (M * M) * c2))) := by
    show GroupRingElem.blochEval _ _ .e .e = _
    rw [blochEval3_entry]
    simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, Coset.signX, Coset.signY,
               Coset.signZ, ite_true, SimpleCommRing.one_mul, Int.one_mul, Int.add_zero,
               F2L.mon_ptOfWeights, Int.mul_zero]
  rw [hee] at hd
  have he1_ne : 0 ≠ a1 + M * b1 + (M * M) * c1 := by
    intro heq
    have ⟨ha, hb, hc⟩ := baseM_inj M hM a1 b1 c1 ha1_b hb1_b heq.symm
    exact hne1 (by simp [ElemP.one, ha, hb, hc])
  have he2_ne : 0 ≠ a2 + M * b2 + (M * M) * c2 := by
    intro heq
    have ⟨ha, hb, hc⟩ := baseM_inj M hM a2 b2 c2 ha2_b hb2_b heq.symm
    exact hne2 (by simp [ElemP.one, ha, hb, hc])
  have he12_ne : a1 + M * b1 + (M * M) * c1 ≠ a2 + M * b2 + (M * M) * c2 := by
    intro heq
    have hlin : (a1 - a2) + M * (b1 - b2) + (M * M) * (c1 - c2) = 0 := by grind
    have ⟨ha, hb, hc⟩ := baseM_inj M hM (a1 - a2) (b1 - b2) (c1 - c2) hd_a hd_b hlin
    have e1 : a1 = a2 := by omega
    have e2 : b1 = b2 := by omega
    have e3 : c1 = c2 := by omega
    subst e1; subst e2; subst e3
    exact hne12 rfl
  exact F2L.trinomial_not_unit he1_ne he2_ne he12_ne _ hd

/-- Helper: `(1 + t^u)^2 + t^v = 1 + t^{2u} + t^v` in `F2L`. -/
theorem f2l_sq_add_mon (u v : Int) :
    SimpleCommRing.add
      (SimpleCommRing.mul (SimpleCommRing.add (F2L.mon 0) (F2L.mon u)) (SimpleCommRing.add (F2L.mon 0) (F2L.mon u)))
      (F2L.mon v) =
    SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * u)) (F2L.mon v)) := by
  simp only [SimpleCommRing.left_distrib, SimpleCommRing.right_distrib, F2L.mon_mul,
             Int.zero_add, Int.add_zero]
  rw [show u + u = 2 * u by omega]
  haveI : Std.Associative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_comm⟩
  calc SimpleCommRing.add (SimpleCommRing.add (SimpleCommRing.add (F2L.mon 0) (F2L.mon u))
          (SimpleCommRing.add (F2L.mon u) (F2L.mon (2 * u)))) (F2L.mon v)
      = SimpleCommRing.add (SimpleCommRing.add (F2L.mon u) (F2L.mon u))
          (SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * u)) (F2L.mon v))) := by ac_rfl
    _ = SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * u)) (F2L.mon v)) := by
          rw [F2L.add_self_scr, SimpleCommRing.zero_add]

/-- Helper: `(1 + t^u)(1 + t^{-u}) + 1 = 1 + t^u + t^{-u}` in `F2L`. -/
theorem f2l_conj_add_one (u : Int) :
    SimpleCommRing.add
      (SimpleCommRing.mul (SimpleCommRing.add (F2L.mon 0) (F2L.mon u)) (SimpleCommRing.add (F2L.mon 0) (F2L.mon (-u))))
      (F2L.mon 0) =
    SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon u) (F2L.mon (-u))) := by
  simp only [SimpleCommRing.left_distrib, SimpleCommRing.right_distrib, F2L.mon_mul,
             Int.zero_add, Int.add_zero]
  rw [show u + -u = 0 by omega]
  haveI : Std.Associative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_assoc⟩
  haveI : Std.Commutative (SimpleCommRing.add (R := F2L)) := ⟨SimpleCommRing.add_comm⟩
  calc SimpleCommRing.add (SimpleCommRing.add (SimpleCommRing.add (F2L.mon 0) (F2L.mon u))
          (SimpleCommRing.add (F2L.mon (-u)) (F2L.mon 0))) (F2L.mon 0)
      = SimpleCommRing.add (SimpleCommRing.add (F2L.mon 0) (F2L.mon 0))
          (SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon u) (F2L.mon (-u)))) := by ac_rfl
    _ = SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon u) (F2L.mon (-u))) := by
          rw [F2L.add_self_scr, SimpleCommRing.zero_add]

theorem no_unit3_ea {a1 b1 c1 a2 b2 c2 : Int}
    (hne1 : (⟨a1, b1, c1, .e⟩ : ElemP) ≠ ElemP.one) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .a⟩] := by
  intro hu
  have hblk : ∀ wx wy wz : Int, ∃ d : F2L, SimpleCommRing.mul
      (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .a⟩]) (F2L.ptOfWeights wx wy wz)
       SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .a .a)) (SimpleCommRing.mul (M .e .a) (M .a .e))) d =
      SimpleCommRing.one := by
    intro wx wy wz
    rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights wx wy wz) with ⟨d, hd⟩
    let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .a⟩]) (F2L.ptOfWeights wx wy wz)
    have hzero : ∀ r c : Coset,
        ((r = .e ∨ r = .a) ∧ (c = .b ∨ c = .ab)) ∨ ((r = .b ∨ r = .ab) ∧ (c = .e ∨ c = .a)) →
        M r c = SimpleCommRing.zero := by
      intro r c hrc
      show GroupRingElem.blochEval _ _ r c = _
      rw [blochEval3_entry]
      cases r <;> cases c <;>
        simp_all [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero]
    rw [det4_block_ea F2L.add_self_scr M
        (hzero .e .b (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .e .ab (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .a .b (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .a .ab (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))
        (hzero .b .e (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .b .a (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .ab .e (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .ab .a (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)),
        SimpleCommRing.mul_assoc] at hd
    exact ⟨_, hd⟩
  by_cases ha1 : a1 ≠ 0
  · rcases hblk 1 0 0 with ⟨d, hd⟩
    have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .a⟩]) (F2L.ptOfWeights 1 0 0)
        SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .a .a)) (SimpleCommRing.mul (M .e .a) (M .a .e))) =
        SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * a1)) (F2L.mon (2 * a2 + 1))) := by
      dsimp only
      rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
      simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                 Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                 SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                 F2L.mon_ptOfWeights, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
      rw [show a2 + (a2 + 1) = 2 * a2 + 1 by omega]
      exact f2l_sq_add_mon a1 (2 * a2 + 1)
    rw [hcalc] at hd
    exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
  · have ha1_eq : a1 = 0 := by omega
    subst ha1_eq
    by_cases hb1 : b1 ≠ 0
    · rcases hblk 0 1 0 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨0, b1, c1, .e⟩, ⟨a2, b2, c2, .a⟩]) (F2L.ptOfWeights 0 1 0)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .a .a)) (SimpleCommRing.mul (M .e .a) (M .a .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon b1) (F2L.mon (-b1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show b2 + -b2 = 0 by omega]
        exact f2l_conj_add_one b1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
    · have hb1_eq : b1 = 0 := by omega
      subst hb1_eq
      have hc1 : c1 ≠ 0 := fun hc => by subst hc; exact hne1 rfl
      rcases hblk 0 0 1 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨0, 0, c1, .e⟩, ⟨a2, b2, c2, .a⟩]) (F2L.ptOfWeights 0 0 1)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .a .a)) (SimpleCommRing.mul (M .e .a) (M .a .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon c1) (F2L.mon (-c1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show c2 + -c2 = 0 by omega]
        exact f2l_conj_add_one c1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

theorem no_unit3_eb {a1 b1 c1 a2 b2 c2 : Int}
    (hne1 : (⟨a1, b1, c1, .e⟩ : ElemP) ≠ ElemP.one) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .b⟩] := by
  intro hu
  have hblk : ∀ wx wy wz : Int, ∃ d : F2L, SimpleCommRing.mul
      (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights wx wy wz)
       SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .b .b)) (SimpleCommRing.mul (M .e .b) (M .b .e))) d =
      SimpleCommRing.one := by
    intro wx wy wz
    rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights wx wy wz) with ⟨d, hd⟩
    let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights wx wy wz)
    have hzero : ∀ r c : Coset,
        ((r = .e ∨ r = .b) ∧ (c = .a ∨ c = .ab)) ∨ ((r = .a ∨ r = .ab) ∧ (c = .e ∨ c = .b)) →
        M r c = SimpleCommRing.zero := by
      intro r c hrc
      show GroupRingElem.blochEval _ _ r c = _
      rw [blochEval3_entry]
      cases r <;> cases c <;>
        simp_all [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero]
    rw [det4_block_eb F2L.add_self_scr M
        (hzero .e .a (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .e .ab (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .b .a (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .b .ab (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))
        (hzero .a .e (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .a .b (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .ab .e (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .ab .b (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)),
        SimpleCommRing.mul_assoc] at hd
    exact ⟨_, hd⟩
  by_cases hb1 : b1 ≠ 0
  · rcases hblk 0 1 0 with ⟨d, hd⟩
    have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights 0 1 0)
        SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .b .b)) (SimpleCommRing.mul (M .e .b) (M .b .e))) =
        SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * b1)) (F2L.mon (2 * b2 + 1))) := by
      dsimp only
      rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
      simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                 Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                 SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                 F2L.mon_ptOfWeights, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
      rw [show b2 + (b2 + 1) = 2 * b2 + 1 by omega]
      exact f2l_sq_add_mon b1 (2 * b2 + 1)
    rw [hcalc] at hd
    exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
  · have hb1_eq : b1 = 0 := by omega
    subst hb1_eq
    by_cases ha1 : a1 ≠ 0
    · rcases hblk 1 0 0 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, 0, c1, .e⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights 1 0 0)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .b .b)) (SimpleCommRing.mul (M .e .b) (M .b .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon a1) (F2L.mon (-a1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show a2 + -a2 = 0 by omega]
        exact f2l_conj_add_one a1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
    · have ha1_eq : a1 = 0 := by omega
      subst ha1_eq
      have hc1 : c1 ≠ 0 := fun hc => by subst hc; exact hne1 rfl
      rcases hblk 0 0 1 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨0, 0, c1, .e⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights 0 0 1)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .b .b)) (SimpleCommRing.mul (M .e .b) (M .b .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon c1) (F2L.mon (-c1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show c2 + -c2 = 0 by omega]
        exact f2l_conj_add_one c1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

theorem no_unit3_eab {a1 b1 c1 a2 b2 c2 : Int}
    (hne1 : (⟨a1, b1, c1, .e⟩ : ElemP) ≠ ElemP.one) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .ab⟩] := by
  intro hu
  have hblk : ∀ wx wy wz : Int, ∃ d : F2L, SimpleCommRing.mul
      (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights wx wy wz)
       SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .ab .ab)) (SimpleCommRing.mul (M .e .ab) (M .ab .e))) d =
      SimpleCommRing.one := by
    intro wx wy wz
    rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights wx wy wz) with ⟨d, hd⟩
    let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights wx wy wz)
    have hzero : ∀ r c : Coset,
        ((r = .e ∨ r = .ab) ∧ (c = .a ∨ c = .b)) ∨ ((r = .a ∨ r = .b) ∧ (c = .e ∨ c = .ab)) →
        M r c = SimpleCommRing.zero := by
      intro r c hrc
      show GroupRingElem.blochEval _ _ r c = _
      rw [blochEval3_entry]
      cases r <;> cases c <;>
        simp_all [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero]
    rw [det4_block_eab F2L.add_self_scr M
        (hzero .e .a (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .e .b (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .ab .a (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .ab .b (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))
        (hzero .a .e (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        (hzero .a .ab (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
        (hzero .b .e (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
        (hzero .b .ab (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)),
        SimpleCommRing.mul_assoc] at hd
    exact ⟨_, hd⟩
  by_cases hc1 : c1 ≠ 0
  · rcases hblk 0 0 1 with ⟨d, hd⟩
    have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .e⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights 0 0 1)
        SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .ab .ab)) (SimpleCommRing.mul (M .e .ab) (M .ab .e))) =
        SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon (2 * c1)) (F2L.mon (2 * c2 + 1))) := by
      dsimp only
      rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
      simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                 Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                 SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                 F2L.mon_ptOfWeights, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
      rw [show c2 + (c2 + 1) = 2 * c2 + 1 by omega]
      exact f2l_sq_add_mon c1 (2 * c2 + 1)
    rw [hcalc] at hd
    exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
  · have hc1_eq : c1 = 0 := by omega
    subst hc1_eq
    by_cases ha1 : a1 ≠ 0
    · rcases hblk 1 0 0 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, 0, .e⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights 1 0 0)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .ab .ab)) (SimpleCommRing.mul (M .e .ab) (M .ab .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon a1) (F2L.mon (-a1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show a2 + -a2 = 0 by omega]
        exact f2l_conj_add_one a1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd
    · have ha1_eq : a1 = 0 := by omega
      subst ha1_eq
      have hb1 : b1 ≠ 0 := fun hb => by subst hb; exact hne1 rfl
      rcases hblk 0 1 0 with ⟨d, hd⟩
      have hcalc : (let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨0, b1, 0, .e⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights 0 1 0)
          SimpleCommRing.add (SimpleCommRing.mul (M .e .e) (M .ab .ab)) (SimpleCommRing.mul (M .e .ab) (M .ab .e))) =
          SimpleCommRing.add (F2L.mon 0) (SimpleCommRing.add (F2L.mon b1) (F2L.mon (-b1))) := by
        dsimp only
        rw [blochEval3_entry, blochEval3_entry, blochEval3_entry, blochEval3_entry]
        simp only [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle,
                   Coset.signX, Coset.signY, Coset.signZ, ite_true, ite_false, reduceCtorEq,
                   SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add,
                   F2L.mon_ptOfWeights, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.zero_add, F2L.mon_mul]
        rw [show b2 + -b2 = 0 by omega]
        exact f2l_conj_add_one b1
      rw [hcalc] at hd
      exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

/-- **3-Coset Palindromic Trinomial Obstruction (`(a, b)`):**
    At `ptX = (t, 1, 1)`, `det₄ = 1 + t^{2a1+1} + t^{-(2a1+1)}` (3 distinct terms — NEVER a unit!). -/
theorem no_unit3_ab (a1 b1 c1 a2 b2 c2 : Int) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .a⟩, ⟨a2, b2, c2, .b⟩] := by
  intro hu
  rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights 1 0 0) with ⟨d, hd⟩
  let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .a⟩, ⟨a2, b2, c2, .b⟩]) (F2L.ptOfWeights 1 0 0)
  have hE : ∀ r c : Coset, M r c =
      SimpleCommRing.add (GroupRingElem.blochSingle ElemP.one SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)
        (SimpleCommRing.add (GroupRingElem.blochSingle ⟨a1, b1, c1, .a⟩ SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)
          (GroupRingElem.blochSingle ⟨a2, b2, c2, .b⟩ SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)) :=
    fun r c => blochEval3_entry _ _ 1 0 0 r c
  have h1 : ∀ r, M r r = SimpleCommRing.one := fun r => by
    rw [hE]; cases r <;> simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, F2L.mon_zero]
  have hz : M .e .ab = SimpleCommRing.zero ∧ M .a .b = SimpleCommRing.zero ∧ M .b .a = SimpleCommRing.zero ∧ M .ab .e = SimpleCommRing.zero := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero])
  have hdet := det4_sparse_ab F2L.add_self_scr M (h1 .e) (h1 .a) (h1 .b) (h1 .ab) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have he : M .e .a = F2L.mon a1 ∧ M .a .e = F2L.mon (a1 + 1) ∧
            M .b .ab = F2L.mon (-a1 + -1) ∧ M .ab .b = F2L.mon (-a1) ∧
            M .e .b = F2L.mon a2 ∧ M .b .e = F2L.mon (-a2) ∧
            M .a .ab = F2L.mon a2 ∧ M .ab .a = F2L.mon (-a2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, Coset.signX, Coset.signY, Coset.signZ,
                      F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add])
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2] at hdet
  simp only [F2L.mon_mul] at hdet
  rw [show a1 + (a1 + 1) = 2 * a1 + 1 by omega,
      show -a1 + -1 + -a1 = -(2 * a1 + 1) by omega,
      show a2 + -a2 = 0 by omega,
      show 2 * a1 + 1 + -(2 * a1 + 1) = 0 by omega,
      show (0 : Int) + 0 = 0 by omega,
      show a1 + -a1 = 0 by omega,
      show a1 + 1 + (-a1 + -1) = 0 by omega] at hdet
  simp only [Int.add_zero, F2L.mon_zero] at hdet
  rw [char2_seven_ones F2L.add_self_scr] at hdet
  change Mat4.det4 M = _ at hdet
  rw [hdet, ← F2L.mon_zero] at hd
  exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

/-- **3-Coset Palindromic Trinomial Obstruction (`(a, ab)`):**
    At `ptX = (t, 1, 1)`, `det₄ = 1 + t^{2a1+1} + t^{-(2a1+1)}` (3 distinct terms — NEVER a unit!). -/
theorem no_unit3_aab (a1 b1 c1 a2 b2 c2 : Int) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .a⟩, ⟨a2, b2, c2, .ab⟩] := by
  intro hu
  rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights 1 0 0) with ⟨d, hd⟩
  let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .a⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights 1 0 0)
  have hE : ∀ r c : Coset, M r c =
      SimpleCommRing.add (GroupRingElem.blochSingle ElemP.one SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)
        (SimpleCommRing.add (GroupRingElem.blochSingle ⟨a1, b1, c1, .a⟩ SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)
          (GroupRingElem.blochSingle ⟨a2, b2, c2, .ab⟩ SimpleCommRing.one (F2L.ptOfWeights 1 0 0) r c)) :=
    fun r c => blochEval3_entry _ _ 1 0 0 r c
  have h1 : ∀ r, M r r = SimpleCommRing.one := fun r => by
    rw [hE]; cases r <;> simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, F2L.mon_zero]
  have hz : M .e .b = SimpleCommRing.zero ∧ M .a .ab = SimpleCommRing.zero ∧ M .b .e = SimpleCommRing.zero ∧ M .ab .a = SimpleCommRing.zero := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero])
  have hdet := det4_sparse_aab F2L.add_self_scr M (h1 .e) (h1 .a) (h1 .b) (h1 .ab) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have he : M .e .a = F2L.mon a1 ∧ M .a .e = F2L.mon (a1 + 1) ∧
            M .b .ab = F2L.mon (-a1 + -1) ∧ M .ab .b = F2L.mon (-a1) ∧
            M .e .ab = F2L.mon a2 ∧ M .ab .e = F2L.mon (-a2) ∧
            M .a .b = F2L.mon (a2 + 1) ∧ M .b .a = F2L.mon (-a2 + -1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, Coset.signX, Coset.signY, Coset.signZ,
                      F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add])
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2] at hdet
  simp only [F2L.mon_mul] at hdet
  rw [show a1 + (a1 + 1) = 2 * a1 + 1 by omega,
      show -a1 + -1 + -a1 = -(2 * a1 + 1) by omega,
      show a2 + -a2 = 0 by omega,
      show a2 + 1 + (-a2 + -1) = 0 by omega,
      show 2 * a1 + 1 + -(2 * a1 + 1) = 0 by omega,
      show (0 : Int) + 0 = 0 by omega,
      show a1 + (-a1 + -1) + (a2 + 1 + -a2) = 0 by omega,
      show a1 + 1 + -a1 + (a2 + (-a2 + -1)) = 0 by omega] at hdet
  simp only [Int.add_zero, F2L.mon_zero] at hdet
  rw [char2_seven_ones F2L.add_self_scr] at hdet
  change Mat4.det4 M = _ at hdet
  rw [hdet, ← F2L.mon_zero] at hd
  exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

/-- **3-Coset Palindromic Trinomial Obstruction (`(b, ab)`):**
    At `ptY = (1, t, 1)`, `det₄ = 1 + t^{2b1+1} + t^{-(2b1+1)}` (3 distinct terms — NEVER a unit!). -/
theorem no_unit3_bab (a1 b1 c1 a2 b2 c2 : Int) :
    ¬ IsF2Unit [ElemP.one, ⟨a1, b1, c1, .b⟩, ⟨a2, b2, c2, .ab⟩] := by
  intro hu
  rcases blochDet_isUnit_of_isF2Unit hu (F2L.ptOfWeights 0 1 0) with ⟨d, hd⟩
  let M := GroupRingElem.blochEval (toF2LGroupRing [ElemP.one, ⟨a1, b1, c1, .b⟩, ⟨a2, b2, c2, .ab⟩]) (F2L.ptOfWeights 0 1 0)
  have hE : ∀ r c : Coset, M r c =
      SimpleCommRing.add (GroupRingElem.blochSingle ElemP.one SimpleCommRing.one (F2L.ptOfWeights 0 1 0) r c)
        (SimpleCommRing.add (GroupRingElem.blochSingle ⟨a1, b1, c1, .b⟩ SimpleCommRing.one (F2L.ptOfWeights 0 1 0) r c)
          (GroupRingElem.blochSingle ⟨a2, b2, c2, .ab⟩ SimpleCommRing.one (F2L.ptOfWeights 0 1 0) r c)) :=
    fun r c => blochEval3_entry _ _ 0 1 0 r c
  have h1 : ∀ r, M r r = SimpleCommRing.one := fun r => by
    rw [hE]; cases r <;> simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, F2L.mon_zero]
  have hz : M .e .a = SimpleCommRing.zero ∧ M .a .e = SimpleCommRing.zero ∧ M .b .ab = SimpleCommRing.zero ∧ M .ab .b = SimpleCommRing.zero := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, SimpleCommRing.add_zero])
  have hdet := det4_sparse_bab F2L.add_self_scr M (h1 .e) (h1 .a) (h1 .b) (h1 .ab) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have he : M .e .b = F2L.mon b1 ∧ M .b .e = F2L.mon (b1 + 1) ∧
            M .a .ab = F2L.mon (-b1) ∧ M .ab .a = F2L.mon (-b1 + -1) ∧
            M .e .ab = F2L.mon b2 ∧ M .ab .e = F2L.mon (-b2) ∧
            M .a .b = F2L.mon (-b2) ∧ M .b .a = F2L.mon b2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hE]; simp [GroupRingElem.blochSingle, ElemP.one, Coset.mulCocycle, Coset.signX, Coset.signY, Coset.signZ,
                      F2L.mon_ptOfWeights, SimpleCommRing.one_mul, SimpleCommRing.add_zero, SimpleCommRing.zero_add])
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2] at hdet
  simp only [F2L.mon_mul] at hdet
  rw [show b1 + (b1 + 1) = 2 * b1 + 1 by omega,
      show -b1 + (-b1 + -1) = -(2 * b1 + 1) by omega,
      show b2 + -b2 = 0 by omega,
      show -b2 + b2 = 0 by omega,
      show 2 * b1 + 1 + -(2 * b1 + 1) = 0 by omega,
      show (0 : Int) + 0 = 0 by omega,
      show b1 + -b1 = 0 by omega,
      show b1 + 1 + (-b1 + -1) = 0 by omega] at hdet
  simp only [Int.add_zero, F2L.mon_zero] at hdet
  rw [char2_seven_ones F2L.add_self_scr] at hdet
  change Mat4.det4 M = _ at hdet
  rw [hdet, ← F2L.mon_zero] at hd
  exact F2L.trinomial_not_unit (by omega) (by omega) (by omega) d hd

/-- Reordering `[g0, g1, g2]` to `[g0, g2, g1]` preserves `IsF2Unit`. -/
theorem isF2Unit_swap23 {g0 g1 g2 : ElemP} (hu : IsF2Unit [g0, g1, g2]) :
    IsF2Unit [g0, g2, g1] := by
  rcases hu with ⟨hnd, T, hST, hTS⟩
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
  have hnd' : [g0, g2, g1].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    simp_all [List.mem_cons, ne_comm]
  refine ⟨hnd', T, ?_, ?_⟩
  · intro g
    have hmul : F2RingEq (mulF2 [g0, g2, g1] T) (mulF2 [g0, g1, g2] T) := by
      intro x
      simp only [mulF2, List.flatMap_cons, List.flatMap_nil, List.append_nil, coeffF2_append]
      cases coeffF2 (T.map (ElemP.mul g0)) x <;>
      cases coeffF2 (T.map (ElemP.mul g1)) x <;>
      cases coeffF2 (T.map (ElemP.mul g2)) x <;> rfl
    rw [hmul g, hST g]
  · intro g
    have hmul : ∀ X : List ElemP, F2RingEq (mulF2 X [g0, g2, g1]) (mulF2 X [g0, g1, g2]) := by
      intro X
      induction X with
      | nil => intro x; rfl
      | cons y ys ih =>
        intro x
        simp only [mulF2, List.flatMap_cons, List.map_cons, List.map_nil, coeffF2_append, coeffF2] at ih ⊢
        rw [ih x]
        cases decide (ElemP.mul y g0 = x) <;> cases decide (ElemP.mul y g1 = x) <;>
        cases decide (ElemP.mul y g2 = x) <;> cases coeffF2 (mulF2 ys [g0, g1, g2]) x <;> rfl
    rw [hmul T g, hTS g]

/-- Rotating `[g0, g1, g2]` to `[g1, g2, g0]` preserves `IsF2Unit`. -/
theorem isF2Unit_rot3 {g0 g1 g2 : ElemP} (hu : IsF2Unit [g0, g1, g2]) :
    IsF2Unit [g1, g2, g0] := by
  rcases hu with ⟨hnd, T, hST, hTS⟩
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
  have hnd' : [g1, g2, g0].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    simp_all [List.mem_cons, ne_comm]
  refine ⟨hnd', T, ?_, ?_⟩
  · intro g
    have hmul : F2RingEq (mulF2 [g1, g2, g0] T) (mulF2 [g0, g1, g2] T) := by
      intro x
      simp only [mulF2, List.flatMap_cons, List.flatMap_nil, List.append_nil, coeffF2_append]
      cases coeffF2 (T.map (ElemP.mul g0)) x <;>
      cases coeffF2 (T.map (ElemP.mul g1)) x <;>
      cases coeffF2 (T.map (ElemP.mul g2)) x <;> rfl
    rw [hmul g, hST g]
  · intro g
    have hmul : ∀ X : List ElemP, F2RingEq (mulF2 X [g1, g2, g0]) (mulF2 X [g0, g1, g2]) := by
      intro X
      induction X with
      | nil => intro x; rfl
      | cons y ys ih =>
        intro x
        simp only [mulF2, List.flatMap_cons, List.map_cons, List.map_nil, coeffF2_append, coeffF2] at ih ⊢
        rw [ih x]
        cases decide (ElemP.mul y g0 = x) <;> cases decide (ElemP.mul y g1 = x) <;>
        cases decide (ElemP.mul y g2 = x) <;> cases coeffF2 (mulF2 ys [g0, g1, g2]) x <;> rfl
    rw [hmul T g, hTS g]

/-- **Theorem M3 (`no_unit_support_3`):**
    ZERO support-3 units exist anywhere in `𝔽₂[P]ˣ` (unconditional across all 16 coset patterns). -/
theorem no_unit_support_3 {S : List ElemP} (hu : IsF2Unit S) (hlen : S.length = 3) : False := by
  cases S with
  | nil => cases hlen
  | cons g0 r1 =>
    cases r1 with
    | nil => cases hlen
    | cons g1 r2 =>
      cases r2 with
      | nil => cases hlen
      | cons g2 r3 =>
        cases r3 with
        | cons _ _ => cases hlen
        | nil =>
          have hu' := isF2Unit_left_translate (ElemP.inv g0) hu
          simp only [List.map_cons, List.map_nil, ElemP.inv_mul_self] at hu'
          generalize ElemP.mul (ElemP.inv g0) g1 = h1 at hu'
          generalize ElemP.mul (ElemP.inv g0) g2 = h2 at hu'
          have hnd := hu'.1
          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
          have hne1 : h1 ≠ ElemP.one := fun e => hnd.1 (by simp [e])
          have hne2 : h2 ≠ ElemP.one := fun e => hnd.1 (by simp [e])
          have hne12 : h1 ≠ h2 := fun e => hnd.2.1 (by simp [e])
          cases h1 with | mk a1 b1 c1 k1 =>
          cases h2 with | mk a2 b2 c2 k2 =>
          cases k1 <;> cases k2
          · exact no_unit3_ee hne1 hne2 hne12 hu'
          · exact no_unit3_ea hne1 hu'
          · exact no_unit3_eb hne1 hu'
          · exact no_unit3_eab hne1 hu'
          · exact no_unit3_ea hne2 (isF2Unit_swap23 hu')
          · have hr := isF2Unit_left_translate (ElemP.inv ⟨a1, b1, c1, .a⟩) (isF2Unit_rot3 hu')
            simp only [List.map_cons, List.map_nil, ElemP.inv_mul_self, ElemP.mul_one] at hr
            have h12ne : ElemP.mul (ElemP.inv ⟨a1, b1, c1, .a⟩) ⟨a2, b2, c2, .a⟩ ≠ ElemP.one := by
              intro e
              have := congrArg (ElemP.mul ⟨a1, b1, c1, .a⟩) e
              rw [← ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.one_mul, ElemP.mul_one] at this
              exact hne12 this.symm
            exact no_unit3_ea h12ne hr
          · exact no_unit3_ab a1 b1 c1 a2 b2 c2 hu'
          · exact no_unit3_aab a1 b1 c1 a2 b2 c2 hu'
          · exact no_unit3_eb hne2 (isF2Unit_swap23 hu')
          · exact no_unit3_ab a2 b2 c2 a1 b1 c1 (isF2Unit_swap23 hu')
          · have hr := isF2Unit_left_translate (ElemP.inv ⟨a1, b1, c1, .b⟩) (isF2Unit_rot3 hu')
            simp only [List.map_cons, List.map_nil, ElemP.inv_mul_self, ElemP.mul_one] at hr
            have h12ne : ElemP.mul (ElemP.inv ⟨a1, b1, c1, .b⟩) ⟨a2, b2, c2, .b⟩ ≠ ElemP.one := by
              intro e
              have := congrArg (ElemP.mul ⟨a1, b1, c1, .b⟩) e
              rw [← ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.one_mul, ElemP.mul_one] at this
              exact hne12 this.symm
            exact no_unit3_eb h12ne hr
          · exact no_unit3_bab a1 b1 c1 a2 b2 c2 hu'
          · exact no_unit3_eab hne2 (isF2Unit_swap23 hu')
          · exact no_unit3_aab a2 b2 c2 a1 b1 c1 (isF2Unit_swap23 hu')
          · exact no_unit3_bab a2 b2 c2 a1 b1 c1 (isF2Unit_swap23 hu')
          · have hr := isF2Unit_left_translate (ElemP.inv ⟨a1, b1, c1, .ab⟩) (isF2Unit_rot3 hu')
            simp only [List.map_cons, List.map_nil, ElemP.inv_mul_self, ElemP.mul_one] at hr
            have h12ne : ElemP.mul (ElemP.inv ⟨a1, b1, c1, .ab⟩) ⟨a2, b2, c2, .ab⟩ ≠ ElemP.one := by
              intro e
              have := congrArg (ElemP.mul ⟨a1, b1, c1, .ab⟩) e
              rw [← ElemP.mul_assoc, ElemP.mul_inv_self, ElemP.one_mul, ElemP.mul_one] at this
              exact hne12 this.symm
            exact no_unit3_eab h12ne hr

/-- **Theorem M4 (`no_nontrivial_unit_support_le_4`):**
    Every nontrivial unit `S ∈ 𝔽₂[P]ˣ` (`S.length ≠ 1`) has odd support size `≥ 5`. -/
theorem no_nontrivial_unit_support_le_4 {S : List ElemP} (hu : IsF2Unit S) (hnt : S.length ≠ 1) :
    5 ≤ S.length ∧ S.length % 2 = 1 := by
  have hodd := unit_support_odd hu
  have hne3 : S.length ≠ 3 := fun h3 => no_unit_support_3 hu h3
  omega

/-! ### Part 6: Gardam Support-21 Non-Vacuity Witness & Exact Reduction to `{5, 7, ..., 19}` -/

def xorInsertP (k : ElemP) : List ElemP → List ElemP
  | [] => [k]
  | x :: xs =>
    match ElemP.cmp k x with
    | .lt => k :: x :: xs
    | .eq => xs
    | .gt => x :: xorInsertP k xs

def canonF2 : List ElemP → List ElemP
  | [] => []
  | x :: xs => xorInsertP x (canonF2 xs)

private theorem elemP_cmp_eq {a b : ElemP} (h : ElemP.cmp a b = .eq) : a = b := by
  unfold ElemP.cmp at h
  cases a with | mk x1 y1 z1 c1 =>
  cases b with | mk x2 y2 z2 c2 =>
  dsimp only at h
  have nat_eq : ∀ u v : Nat, compare u v = .eq → u = v := fun u v hc => by
    simp only [compare, compareOfLessAndEq] at hc
    split at hc
    · cases hc
    · split at hc
      · assumption
      · cases hc
  have int_eq : ∀ u v : Int, compare u v = .eq → u = v := fun u v hc => by
    simp only [compare, compareOfLessAndEq] at hc
    split at hc
    · cases hc
    · split at hc
      · assumption
      · cases hc
  cases hc : compare c1.toNat c2.toNat <;> simp_all only [reduceCtorEq]
  have hce : c1 = c2 := by
    have := nat_eq _ _ hc; cases c1 <;> cases c2 <;> simp_all [Coset.toNat]
  cases hx : compare x1 x2 <;> simp_all only [reduceCtorEq]
  have hxe : x1 = x2 := int_eq _ _ hx
  cases hy : compare y1 y2 <;> simp_all only [reduceCtorEq]
  have hye : y1 = y2 := int_eq _ _ hy
  have hze : z1 = z2 := int_eq _ _ h
  subst hce; subst hxe; subst hye; subst hze; rfl

theorem coeffF2_xorInsertP (k : ElemP) (xs : List ElemP) (g : ElemP) :
    coeffF2 (xorInsertP k xs) g = xor (decide (k = g)) (coeffF2 xs g) := by
  induction xs with
  | nil => simp [xorInsertP, coeffF2]
  | cons x xs ih =>
    unfold xorInsertP
    cases hcmp : ElemP.cmp k x with
    | lt => rfl
    | eq =>
      have hkx := elemP_cmp_eq hcmp
      subst hkx
      simp only [coeffF2]
      cases decide (k = g) <;> cases coeffF2 xs g <;> rfl
    | gt =>
      simp only [coeffF2, ih]
      cases decide (k = g) <;> cases decide (x = g) <;> cases coeffF2 xs g <;> rfl

theorem f2RingEq_canonF2 (L : List ElemP) : F2RingEq (canonF2 L) L := by
  intro g
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [canonF2, coeffF2, coeffF2_xorInsertP, ih]

def gardamSupport21 : List ElemP := gardamAlpha.map Prod.fst
def gardamInvSupport21 : List ElemP := gardamBeta.map Prod.fst

private theorem gardam_nodup_ok : decide gardamSupport21.Nodup = true := by decide +kernel
set_option maxRecDepth 2048 in
private theorem gardam_ab_canon : canonF2 (mulF2 gardamSupport21 gardamInvSupport21) = [ElemP.one] := by
  decide +kernel
set_option maxRecDepth 2048 in
private theorem gardam_ba_canon : canonF2 (mulF2 gardamInvSupport21 gardamSupport21) = [ElemP.one] := by
  decide +kernel

/-- **Non-Vacuity Witness (`gardam_unit_isF2Unit`):**
    Gardam's 21-term element satisfies `IsF2Unit gardamSupport21` with `length = 21`! -/
theorem gardam_unit_isF2Unit : IsF2Unit gardamSupport21 ∧ gardamSupport21.length = 21 := by
  refine ⟨⟨of_decide_eq_true gardam_nodup_ok, gardamInvSupport21, ?_, ?_⟩, by decide⟩
  · intro g
    rw [← f2RingEq_canonF2 (mulF2 gardamSupport21 gardamInvSupport21) g, gardam_ab_canon]
  · intro g
    rw [← f2RingEq_canonF2 (mulF2 gardamInvSupport21 gardamSupport21) g, gardam_ba_canon]

/-- **Theorem M5 (`gardam_minimality_reduction`):**
    Exact kernel-checked reduction of `mo-513417`: proving Gardam's support-21 unit is minimal
    over ALL nontrivial units of `𝔽₂[P]` reduces strictly to ruling out the 8 odd support
    cardinalities `{5, 7, 9, 11, 13, 15, 17, 19}` (which remain explicitly OPEN). -/
theorem gardam_minimality_reduction
    (H_NoOddUnit5To19 : ∀ S : List ElemP, IsF2Unit S →
      S.length ∈ ([5, 7, 9, 11, 13, 15, 17, 19] : List Nat) → False) :
    ∀ S : List ElemP, IsF2Unit S → S.length ≠ 1 → 21 ≤ S.length := by
  intro S hu hnt
  have ⟨hge5, hodd⟩ := no_nontrivial_unit_support_le_4 hu hnt
  by_cases h21 : 21 ≤ S.length
  · exact h21
  · exfalso
    apply H_NoOddUnit5To19 S hu
    have : S.length = 5 ∨ S.length = 7 ∨ S.length = 9 ∨ S.length = 11 ∨
           S.length = 13 ∨ S.length = 15 ∨ S.length = 17 ∨ S.length = 19 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [h]

end PromislowFracton.SupportMinimalityBridge
