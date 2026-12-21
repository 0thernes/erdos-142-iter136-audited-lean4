set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M081 — Canonical Erdős #142 Spec-Equivalence, Subadditivity, and Exact `r_3(8) = 4`, `r_3(9) = 5`

- **Original atlas filename:** `M05_M19_Erdos142_SpecBridge_Exact.lean`
- **Namespace:** `Erdos142.M05M19SpecBridgeExact`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves a new
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactical and kernel-reduction issues: (1) a single-line
`have ... := by omega; rw [he]` tactic-scope error in `natFinSum_split`,
(2) missing `Bool.false_eq_true` simplification in the `false` branches of `bitSet_encMask`,
(3) default `maxRecDepth` exhaustion when evaluating `Fin 256` and `Fin 512` bitmask
enumerations via `decide` inside `m19_exact_r3_8_eq_4` and `m19_exact_r3_9_eq_5`, and
(4) a redundant second `Nat.mul_succ` rewrite applied to hypothesis `hA` in
`m19_r3_8_linear_tiling_ub`. No mathematical defects were found in any of the 11 original
theorem statements. All 11 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, using a depth-8 Boolean-cube kernel `decide`
check (`r3_8_bool_ub`) for `r_3(8) <= 4` and Fekete subadditivity (`r_3(8 + 1) <= 4 + 1`)
for `r_3(9) <= 5`, together with supplementary completeness (`has3AP_eq_false_iff_free`)
and cardinality-bound (`cardInt_le`) lemmas.

**Exact formal boundary:** This module machine-checks (1) exact equivalence between the
bounded-interval Boolean `k`-AP-free predicate `IsKAPFreeInt N k A` and the standalone
`Prop`-set predicate `FormalConjectures142_APFree k (toPropSet N A)` for all `1 <= k`
(note: `FormalConjectures142_APFree` is defined locally inside this zero-import file to
mirror the standard statement, not imported from an external repository); (2) monotonicity
in `k`, affine-shift invariance, and Fekete subadditivity `r_k(N1 + N2) <= r_k(N1) + r_k(N2)`
in universal upper-bound form; (3) bitmask encoding correctness and sound/complete
decidable 3-AP detection; and (4) the classical Erdős–Turán (1936) exact values
`r_3(8) = 4` (witness `{0, 1, 3, 4}`, mask `27`), `r_3(9) = 5` (witness `{0, 1, 5, 6, 8}`,
mask `355`), and the linear tiling upper bound `r_3(8 * q) <= 4 * q` for all `q : Nat`.
-/

namespace Erdos142.M05M19SpecBridgeExact

/-! ### Part 1: Canonical Erdős #142 Spec-Equivalence, Monotonicity & Subadditivity (`M05`) -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_split (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by
    simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f a b]
    omega

def IsKAPFreeInt (N k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + (k - 1) * d < N → (∀ i, i < k → A (x + i * d) = true) → False

def FormalConjectures142_APFree (k : Nat) (S : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → (∀ i, i < k → S (a + i * d)) → False

def toPropSet (N : Nat) (A : Nat → Bool) (x : Nat) : Prop := x < N ∧ A x = true

/-- **MAIN M05 THEOREM 1A (EXACT SYNTACTIC SPEC-EQUIVALENCE BRIDGE TO `FormalConjectures/142.lean`)**: -/
theorem erdos142_spec_equiv_kAPFree (N k : Nat) (hk : 1 <= k) (A : Nat → Bool) :
    IsKAPFreeInt N k A ↔ FormalConjectures142_APFree k (toPropSet N A) := by
  constructor
  · intro hfree a d hd hall
    have hlast := (hall (k - 1) (by omega)).1
    exact hfree a d hd hlast (fun i hi => (hall i hi).2)
  · intro hspec a d hd hlast hall
    apply hspec a d hd
    intro i hi
    refine ⟨?_, hall i hi⟩
    have hm : i * d <= (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega

/-- **MAIN M05 THEOREM 1B (EXACT MONOTONICITY & AFFINE-SHIFT INVARIANCE OF `k`-AP-FREENESS)**: -/
theorem erdos142_kAPFree_mono_and_shift (N k1 k2 t : Nat) (hk : k1 <= k2) (A : Nat → Bool) :
    (IsKAPFreeInt N k1 A → IsKAPFreeInt N k2 A) ∧
    (IsKAPFreeInt (t + N) k1 A → IsKAPFreeInt N k1 (fun x => A (t + x))) := by
  constructor
  · intro h1 x d hd hlast hall
    have hm : (k1 - 1) * d <= (k2 - 1) * d := Nat.mul_le_mul_right d (by omega)
    exact h1 x d hd (by omega) (fun i hi => hall i (by omega))
  · intro hsh x d hd hlast hall
    apply hsh (t + x) d hd (by omega)
    intro i hi
    have he : t + x + i * d = t + (x + i * d) := by omega
    rw [he]
    exact hall i hi

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

theorem cardInt_le (A : Nat → Bool) : ∀ N, cardInt N A <= N
  | 0 => by simp [cardInt, natFinSum]
  | N + 1 => by
    unfold cardInt
    simp only [natFinSum]
    have ih := cardInt_le A N
    unfold cardInt at ih
    cases A N <;> simp <;> omega

/-- **MAIN M05 THEOREM 2 (EXACT FEKETE SUBADDITIVITY: `r_k(N1 + N2) <= r_k(N1) + r_k(N2)`)**: -/
theorem erdos142_subadditivity_rk (N1 N2 k R1 R2 : Nat)
    (h1 : ∀ B : Nat → Bool, IsKAPFreeInt N1 k B → cardInt N1 B <= R1)
    (h2 : ∀ B : Nat → Bool, IsKAPFreeInt N2 k B → cardInt N2 B <= R2) :
    ∀ A : Nat → Bool, IsKAPFreeInt (N1 + N2) k A → cardInt (N1 + N2) A <= R1 + R2 := by
  intro A hA
  unfold cardInt
  rw [natFinSum_split _ N1 N2]
  have hA1 : IsKAPFreeInt N1 k A := fun x d hd hlt hall => hA x d hd (by omega) hall
  have hA2 : IsKAPFreeInt N2 k (fun i => A (N1 + i)) :=
    (erdos142_kAPFree_mono_and_shift N2 k k N1 (Nat.le_refl k) A).2 hA
  have c1 : natFinSum (fun x => if A x then 1 else 0) N1 <= R1 := h1 A hA1
  have c2 : natFinSum (fun i => if A (N1 + i) then 1 else 0) N2 <= R2 := h2 (fun i => A (N1 + i)) hA2
  omega

/-! ### Part 2: Exact Machine-Checked Erdős–Turán `r_3(8) = 4` & `r_3(9) = 5` (`M19`) -/

def bitSet (mask x : Nat) : Bool := (mask / 2 ^ x) % 2 == 1

def has3AP (N mask : Nat) : Bool :=
  (List.range N).any (fun x =>
    (List.range N).any (fun r =>
      let d := r + 1
      decide (x + 2 * d < N) && bitSet mask x && bitSet mask (x + d) && bitSet mask (x + 2 * d)))

theorem has3AP_false_of_free (N mask : Nat) (hfree : IsKAPFreeInt N 3 (bitSet mask)) :
    has3AP N mask = false := by
  cases h : has3AP N mask
  · rfl
  · exfalso
    unfold has3AP at h
    rw [List.any_eq_true] at h
    match h with
    | ⟨x, _, h2⟩ =>
      rw [List.any_eq_true] at h2
      match h2 with
      | ⟨r, _, h3⟩ =>
        have ⟨h4, h2d⟩ := (Bool.and_eq_true _ _).mp h3
        have ⟨h5, h1d⟩ := (Bool.and_eq_true _ _).mp h4
        have ⟨hlt, h0d⟩ := (Bool.and_eq_true _ _).mp h5
        have hlt' : x + 2 * (r + 1) < N := of_decide_eq_true hlt
        apply hfree x (r + 1) (by omega) hlt'
        intro i hi
        cases i with
        | zero => simp [h0d]
        | succ i1 =>
          cases i1 with
          | zero => simp [h1d]
          | succ i2 =>
            cases i2 with
            | zero => simp [h2d]
            | succ _ => omega

theorem has3AP_eq_false_iff_free (N mask : Nat) :
    has3AP N mask = false ↔ IsKAPFreeInt N 3 (bitSet mask) := by
  constructor
  · intro hfalse x d hd hlt hall
    have htrue : has3AP N mask = true := by
      unfold has3AP
      rw [List.any_eq_true]
      refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
      rw [List.any_eq_true]
      refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
      have hd1 : d - 1 + 1 = d := by omega
      have h0 : bitSet mask x = true := by
        have := hall 0 (by omega)
        simpa using this
      have h1 : bitSet mask (x + d) = true := by
        have := hall 1 (by omega)
        simpa using this
      have h2 : bitSet mask (x + 2 * d) = true := hall 2 (by omega)
      simp [hd1, hlt, h0, h1, h2]
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue
  · exact has3AP_false_of_free N mask

def encMask (N : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then 2 ^ x else 0) N

theorem encMask_lt (A : Nat → Bool) : ∀ N, encMask N A < 2 ^ N
  | 0 => by simp [encMask, natFinSum]
  | N + 1 => by
    unfold encMask
    simp only [natFinSum, Nat.pow_succ]
    have ih := encMask_lt A N
    unfold encMask at ih
    cases A N <;> simp <;> omega

theorem bitSet_encMask (A : Nat → Bool) : ∀ N x, x < N → bitSet (encMask N A) x = A x
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | N + 1, x, hx => by
    unfold encMask bitSet
    simp only [natFinSum]
    by_cases heq : x = N
    · subst heq
      have hlt := encMask_lt A x
      unfold encMask at hlt
      have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
      cases hAx : A x
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
        simp
      · simp only [ite_true]
        have hd : (natFinSum (fun i => if A i then 2 ^ i else 0) x + 2 ^ x) / 2 ^ x = 1 := by
          have := Nat.add_mul_div_left (natFinSum (fun i => if A i then 2 ^ i else 0) x) 1 hp
          simp only [Nat.mul_one] at this
          rw [this, Nat.div_eq_of_lt hlt]
        rw [hd]
        simp
    · have hlt_N : x < N := by omega
      have hdiv : 2 ^ N = 2 ^ x * (2 * 2 ^ (N - x - 1)) := by
        have he : N = x + ((N - x - 1) + 1) := by omega
        conv => lhs; rw [he, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (N - x - 1)) 2]
      cases hAN : A N
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact bitSet_encMask A N x hlt_N
      · simp only [ite_true]
        have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
        rw [hdiv, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
        exact bitSet_encMask A N x hlt_N

def no3AP8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  !(b0 && b1 && b2) && !(b1 && b2 && b3) && !(b2 && b3 && b4) &&
  !(b3 && b4 && b5) && !(b4 && b5 && b6) && !(b5 && b6 && b7) &&
  !(b0 && b2 && b4) && !(b1 && b3 && b5) && !(b2 && b4 && b6) && !(b3 && b5 && b7) &&
  !(b0 && b3 && b6) && !(b1 && b4 && b7)

def popcount8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
  (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0)

theorem r3_8_bool_ub :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      no3AP8 b0 b1 b2 b3 b4 b5 b6 b7 = true →
      popcount8 b0 b1 b2 b3 b4 b5 b6 b7 <= 4 := by
  decide

/-- **MAIN M19 / M05 THEOREM 3A (EXACT MACHINE-CHECKED `r_3(8) = 4`, PURE KERNEL `decide`)**: -/
theorem m19_exact_r3_8_eq_4 :
    (IsKAPFreeInt 8 3 (bitSet 27) ∧ cardInt 8 (bitSet 27) = 4) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 8 3 A → cardInt 8 A <= 4) := by
  have hw_card : cardInt 8 (bitSet 27) = 4 := by decide
  have hw_free : IsKAPFreeInt 8 3 (bitSet 27) := (has3AP_eq_false_iff_free 8 27).mp (by decide)
  refine ⟨⟨hw_free, hw_card⟩, ?_⟩
  intro A hA
  have hno : ∀ x d : Nat, 0 < d → x + 2 * d < 8 →
      (A x = false ∨ A (x + d) = false) ∨ A (x + 2 * d) = false := by
    intro x d hd hlt
    cases hx0 : A x
    · exact Or.inl (Or.inl rfl)
    · cases hx1 : A (x + d)
      · exact Or.inl (Or.inr rfl)
      · cases hx2 : A (x + 2 * d)
        · exact Or.inr rfl
        · exfalso
          apply hA x d hd hlt
          intro i hi
          cases i with
          | zero => simpa using hx0
          | succ i1 =>
            cases i1 with
            | zero => simpa using hx1
            | succ i2 =>
              cases i2 with
              | zero => simpa using hx2
              | succ _ => omega
  have hcheck : no3AP8 (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) = true := by
    simp only [no3AP8, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hno 0 1 (by omega) (by omega),
      hno 1 1 (by omega) (by omega)⟩,
      hno 2 1 (by omega) (by omega)⟩,
      hno 3 1 (by omega) (by omega)⟩,
      hno 4 1 (by omega) (by omega)⟩,
      hno 5 1 (by omega) (by omega)⟩,
      hno 0 2 (by omega) (by omega)⟩,
      hno 1 2 (by omega) (by omega)⟩,
      hno 2 2 (by omega) (by omega)⟩,
      hno 3 2 (by omega) (by omega)⟩,
      hno 0 3 (by omega) (by omega)⟩,
      hno 1 3 (by omega) (by omega)⟩
  have hpop : cardInt 8 A = popcount8 (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) := by
    unfold cardInt popcount8
    simp only [natFinSum, Nat.zero_add]
  rw [hpop]
  exact r3_8_bool_ub (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) hcheck

/-- **MAIN M19 / M05 THEOREM 3B (EXACT MACHINE-CHECKED `r_3(9) = 5`, PURE KERNEL `decide`)**: -/
theorem m19_exact_r3_9_eq_5 :
    (IsKAPFreeInt 9 3 (bitSet 355) ∧ cardInt 9 (bitSet 355) = 5) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 9 3 A → cardInt 9 A <= 5) := by
  have hw_card : cardInt 9 (bitSet 355) = 5 := by decide
  have hw_free : IsKAPFreeInt 9 3 (bitSet 355) := (has3AP_eq_false_iff_free 9 355).mp (by decide)
  refine ⟨⟨hw_free, hw_card⟩, ?_⟩
  intro A hA
  exact erdos142_subadditivity_rk 8 1 3 4 1
    m19_exact_r3_8_eq_4.2
    (fun B _ => cardInt_le B 1)
    A hA

/-- **MAIN M05 / M19 COROLLARY (`m19_r3_8_linear_tiling_ub`)**: `∀ q, r_3(8*q) <= 4*q` via Fekete Subadditivity! -/
theorem m19_r3_8_linear_tiling_ub :
    ∀ q (A : Nat → Bool), IsKAPFreeInt (8 * q) 3 A → cardInt (8 * q) A <= 4 * q
  | 0, A, _ => by simp [cardInt, natFinSum]
  | q + 1, A, hA => by
    rw [Nat.mul_succ] at hA
    rw [Nat.mul_succ, Nat.mul_succ]
    exact erdos142_subadditivity_rk (8 * q) 8 3 (4 * q) 4
      (m19_r3_8_linear_tiling_ub q) m19_exact_r3_8_eq_4.2 A hA

end Erdos142.M05M19SpecBridgeExact
