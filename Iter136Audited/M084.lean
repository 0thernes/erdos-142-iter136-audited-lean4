set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M084 — Exact Small-`N` `r_4(N)` Benchmarks (`N = 7, 8, 9`) and Fekete Block-Tiling Bounds

- **Original atlas filename:** `M19_Exact_r4_Benchmarks_Core.lean`
- **Namespace:** `Erdos142.M19ExactR4Benchmarks`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `C_BoundedOrFinite`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation for five purely syntactic / proof-engineering reasons:
1. Inline semicolon scoping (`have he : ... := by omega; rw [he]; ...`) in `natFinSum_split`.
2. `simp only [ite_false, ...]` failing on `Bool`-conditioned `if` expressions in `bitSet_encMask`.
3. Unused hypothesis warning on `hN` in `has4AP_false_of_free`.
4. Kernel `maxRecDepth` exhaustion during linear `Fin 256` and `Fin 512` `decide` enumeration
   in `m19_exact_r4_8_eq_6` and `m19_exact_r4_9_eq_7`.
5. Double `Nat.mul_succ` rewrite targeting both `hA` and the goal in
   `m19_r4_7_infinite_fekete_tiling_ub`.

No mathematical defects were found in any of the 9 original theorem statements. All 9 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core.
The upper bounds `r_4(7) ≤ 5`, `r_4(8) ≤ 6`, and `r_4(9) ≤ 7` are proved directly by an
elementary three-progression incidence argument (`{0,1,2,3}`, `{3,4,5,6}`, `{0,2,4,6}`) plus
single-step prefix subadditivity, avoiding exponential `Fin (2^N)` kernel recursion completely.

**Exact formal boundary (what IS and is NOT proved):**
- **Proved:** Bitmask encoding (`encMask_lt`, `bitSet_encMask`); exact soundness and
  sharp completeness threshold (`N ≤ 12`, failing at `N = 13` via `{0, 4, 8, 12}`) of the
  3-step detector `has4AP`; exact finite 4-AP-free extrema `r_4(7) = 5` (witness `55`),
  `r_4(8) = 6` (witness `183`), and `r_4(9) = 7` (witness `439`); the infinite block-tiling
  upper bound `cardInt (7 * q) A ≤ 5 * q` for all `q : Nat`; and its general-`N` extension
  `cardInt N A ≤ 5 * (N / 7) + N % 7`.
- **Not proved:** Exact values of `r_4(N)` for `N ≥ 10`, sublinear `o(N)` density decay
  (Szemerédi's theorem for `k = 4`), or any quantitative bound resolving Erdős Problem #142.
-/

namespace Erdos142.M19ExactR4Benchmarks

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
  | 0 => by simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f a b]
    omega

def IsKAPFreeInt (N k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + (k - 1) * d < N → (∀ i, i < k → A (x + i * d) = true) → False

def cardInt (N : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then 1 else 0) N

def bitSet (mask x : Nat) : Bool := (mask / 2 ^ x) % 2 == 1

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

theorem bitSet_encMask (A : Nat → Bool) :
    ∀ N x, x < N → bitSet (encMask N A) x = A x
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | N + 1, x, hx => by
    unfold encMask bitSet
    simp only [natFinSum]
    by_cases heq : x = N
    · subst heq
      have hlt := encMask_lt A x
      unfold encMask at hlt
      have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
      cases A x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
        rfl
      · simp only [↓reduceIte]
        have hd : (natFinSum (fun i => if A i then 2 ^ i else 0) x + 2 ^ x) / 2 ^ x = 1 := by
          have h1 := Nat.add_mul_div_left (natFinSum (fun i => if A i then 2 ^ i else 0) x) 1 hp
          simp only [Nat.mul_one] at h1
          rw [h1, Nat.div_eq_of_lt hlt]
        rw [hd]
        rfl
    · have hlt_N : x < N := by omega
      have hdiv : 2 ^ N = 2 ^ x * (2 * 2 ^ (N - x - 1)) := by
        have he : N = x + ((N - x - 1) + 1) := by omega
        conv => lhs; rw [he, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (N - x - 1)) 2]
      cases A N
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitSet_encMask A N x hlt_N
      · simp only [↓reduceIte]
        have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
        rw [hdiv, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
        exact bitSet_encMask A N x hlt_N

def has4AP (N mask : Nat) : Bool :=
  (List.range N).any (fun x =>
    (List.range 3).any (fun r =>
      let d := r + 1
      decide (x + 3 * d < N) && bitSet mask x && bitSet mask (x + d) && bitSet mask (x + 2 * d) && bitSet mask (x + 3 * d)))

/-- Soundness of `has4AP` holds for every `N : Nat` without restricting `N ≤ 10`. -/
theorem has4AP_false_of_free_all (N mask : Nat) (hfree : IsKAPFreeInt N 4 (bitSet mask)) :
    has4AP N mask = false := by
  cases h : has4AP N mask
  · rfl
  · exfalso
    unfold has4AP at h
    rw [List.any_eq_true] at h
    match h with
    | ⟨x, _, h2⟩ =>
      rw [List.any_eq_true] at h2
      match h2 with
      | ⟨r, _, h3⟩ =>
        have ⟨h4, h3d⟩ := (Bool.and_eq_true _ _).mp h3
        have ⟨h5, h2d⟩ := (Bool.and_eq_true _ _).mp h4
        have ⟨h6, h1d⟩ := (Bool.and_eq_true _ _).mp h5
        have ⟨hlt, h0d⟩ := (Bool.and_eq_true _ _).mp h6
        have hlt' : x + 3 * (r + 1) < N := of_decide_eq_true hlt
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
            | succ i3 =>
              cases i3 with
              | zero => simp [h3d]
              | succ _ => omega

theorem has4AP_false_of_free (N mask : Nat) (_hN : N ≤ 10) (hfree : IsKAPFreeInt N 4 (bitSet mask)) :
    has4AP N mask = false :=
  has4AP_false_of_free_all N mask hfree

/-- Completeness of `has4AP`: since `List.range 3` checks steps `d ∈ {1, 2, 3}`, `has4AP N mask = false`
implies `IsKAPFreeInt N 4 (bitSet mask)` for all `N ≤ 12`. -/
theorem free_of_has4AP_false (N mask : Nat) (hN : N ≤ 12) (h : has4AP N mask = false) :
    IsKAPFreeInt N 4 (bitSet mask) := by
  intro x d hd hlt hall
  have htrue : has4AP N mask = true := by
    unfold has4AP
    rw [List.any_eq_true]
    refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
    rw [List.any_eq_true]
    refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1]
    have h0 : bitSet mask x = true := by
      have hi := hall 0 (by omega)
      simpa using hi
    have h1 : bitSet mask (x + d) = true := by
      have hi := hall 1 (by omega)
      simpa using hi
    have h2 : bitSet mask (x + 2 * d) = true := hall 2 (by omega)
    have h3 : bitSet mask (x + 3 * d) = true := hall 3 (by omega)
    have hlt' : x + 3 * d < N := by omega
    simp [hlt', h0, h1, h2, h3]
  rw [h] at htrue
  exact Bool.false_ne_true htrue

/-- Exact characterization of `has4AP` on `{0, ..., N - 1}` for all `N ≤ 12`. -/
theorem has4AP_false_iff_free (N mask : Nat) (hN : N ≤ 12) :
    has4AP N mask = false ↔ IsKAPFreeInt N 4 (bitSet mask) :=
  ⟨free_of_has4AP_false N mask hN, has4AP_false_of_free_all N mask⟩

/-- Sharpness of `N ≤ 12` for `has4AP`: at `N = 13`, mask `4369 = 2^0 + 2^4 + 2^8 + 2^12`
contains the step-4 progression `{0, 4, 8, 12}` missed by `List.range 3`. -/
theorem has4AP_incomplete_at_13 :
    has4AP 13 4369 = false ∧ ¬ IsKAPFreeInt 13 4 (bitSet 4369) := by
  refine ⟨by decide, ?_⟩
  intro hfree
  apply hfree 0 4 (by omega) (by omega)
  intro i hi
  cases i with
  | zero => decide
  | succ i1 =>
    cases i1 with
    | zero => decide
    | succ i2 =>
      cases i2 with
      | zero => decide
      | succ i3 =>
        cases i3 with
        | zero => decide
        | succ _ => omega

/-! ### Structural Prefix, Shift, and Cardinality Helpers -/

theorem isKAPFreeInt_mono {M N k : Nat} {A : Nat → Bool}
    (hMN : M ≤ N) (hA : IsKAPFreeInt N k A) : IsKAPFreeInt M k A := by
  intro x d hd hlt hall
  exact hA x d hd (by omega) hall

theorem isKAPFreeInt_shift {M N k : Nat} {A : Nat → Bool} (s : Nat)
    (hMN : s + M ≤ N) (hA : IsKAPFreeInt N k A) : IsKAPFreeInt M k (fun i => A (s + i)) := by
  intro x d hd hlt hall
  apply hA (s + x) d hd (by omega)
  intro i hi
  have he : s + x + i * d = s + (x + i * d) := by omega
  rw [he]
  exact hall i hi

theorem cardInt_succ_le_add_one (N : Nat) (A : Nat → Bool) :
    cardInt (N + 1) A ≤ cardInt N A + 1 := by
  unfold cardInt
  simp only [natFinSum]
  cases A N <;> simp

theorem cardInt_le (N : Nat) (A : Nat → Bool) : cardInt N A ≤ N := by
  induction N with
  | zero => simp [cardInt, natFinSum]
  | succ n ih =>
    have hstep := cardInt_succ_le_add_one n A
    omega

private theorem four_ap_indicator_sum_le_three {N x d : Nat} {A : Nat → Bool}
    (hA : IsKAPFreeInt N 4 A) (hd : 0 < d) (hlt : x + 3 * d < N) :
    (if A x then 1 else 0) + (if A (x + d) then 1 else 0) +
    (if A (x + 2 * d) then 1 else 0) + (if A (x + 3 * d) then 1 else 0) ≤ 3 := by
  cases h0 : A x <;> cases h1 : A (x + d) <;> cases h2 : A (x + 2 * d) <;> cases h3 : A (x + 3 * d)
  all_goals try simp
  exfalso
  apply hA x d hd hlt
  intro i hi
  cases i with
  | zero => simpa using h0
  | succ i1 =>
    cases i1 with
    | zero => simpa using h1
    | succ i2 =>
      cases i2 with
      | zero => exact h2
      | succ i3 =>
        cases i3 with
        | zero => exact h3
        | succ _ => omega

/-! ### Main M19 Theorems: Exact `r_4(7) = 5`, `r_4(8) = 6`, `r_4(9) = 7`, and Fekete Tiling -/

/-- **MAIN M19 THEOREM 1 (EXACT MACHINE-CHECKED `r_4(7) = 5`)**: -/
theorem m19_exact_r4_7_eq_5 :
    (IsKAPFreeInt 7 4 (bitSet 55) ∧ cardInt 7 (bitSet 55) = 5) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 7 4 A → cardInt 7 A ≤ 5) := by
  refine ⟨⟨free_of_has4AP_false 7 55 (by omega) (by decide), by decide⟩, ?_⟩
  intro A hA
  have h0123 := four_ap_indicator_sum_le_three hA (x := 0) (d := 1) (by omega) (by omega)
  have h3456 := four_ap_indicator_sum_le_three hA (x := 3) (d := 1) (by omega) (by omega)
  have h0246 := four_ap_indicator_sum_le_three hA (x := 0) (d := 2) (by omega) (by omega)
  have hb1 : (if A 1 = true then 1 else 0) ≤ 1 := by cases A 1 <;> decide
  have hb5 : (if A 5 = true then 1 else 0) ≤ 1 := by cases A 5 <;> decide
  change (if A 0 = true then 1 else 0) + (if A 1 = true then 1 else 0) +
         (if A 2 = true then 1 else 0) + (if A 3 = true then 1 else 0) ≤ 3 at h0123
  change (if A 3 = true then 1 else 0) + (if A 4 = true then 1 else 0) +
         (if A 5 = true then 1 else 0) + (if A 6 = true then 1 else 0) ≤ 3 at h3456
  change (if A 0 = true then 1 else 0) + (if A 2 = true then 1 else 0) +
         (if A 4 = true then 1 else 0) + (if A 6 = true then 1 else 0) ≤ 3 at h0246
  simp only [cardInt, natFinSum]
  cases h3 : A 3 <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at h0123 h3456 ⊢ <;> omega

/-- **MAIN M19 THEOREM 2 (EXACT MACHINE-CHECKED `r_4(8) = 6`)**: -/
theorem m19_exact_r4_8_eq_6 :
    (IsKAPFreeInt 8 4 (bitSet 183) ∧ cardInt 8 (bitSet 183) = 6) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 8 4 A → cardInt 8 A ≤ 6) := by
  refine ⟨⟨free_of_has4AP_false 8 183 (by omega) (by decide), by decide⟩, ?_⟩
  intro A hA
  have h7 := m19_exact_r4_7_eq_5.2 A (isKAPFreeInt_mono (by omega) hA)
  exact Nat.le_trans (cardInt_succ_le_add_one 7 A) (Nat.add_le_add_right h7 1)

/-- **MAIN M19 THEOREM 3 (EXACT MACHINE-CHECKED `r_4(9) = 7`)**: -/
theorem m19_exact_r4_9_eq_7 :
    (IsKAPFreeInt 9 4 (bitSet 439) ∧ cardInt 9 (bitSet 439) = 7) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 9 4 A → cardInt 9 A ≤ 7) := by
  refine ⟨⟨free_of_has4AP_false 9 439 (by omega) (by decide), by decide⟩, ?_⟩
  intro A hA
  have h8 := m19_exact_r4_8_eq_6.2 A (isKAPFreeInt_mono (by omega) hA)
  exact Nat.le_trans (cardInt_succ_le_add_one 8 A) (Nat.add_le_add_right h8 1)

/-- **MAIN M19 THEOREM 4 (EXACT INFINITE LINEAR 4-AP TILING: `∀ q, r_4(7*q) ≤ 5*q`)**: -/
theorem m19_r4_7_infinite_fekete_tiling_ub :
    ∀ q (A : Nat → Bool), IsKAPFreeInt (7 * q) 4 A → cardInt (7 * q) A ≤ 5 * q
  | 0, _, _ => by simp [cardInt, natFinSum]
  | q + 1, A, hA => by
    rw [Nat.mul_succ] at hA
    rw [Nat.mul_succ, Nat.mul_succ]
    unfold cardInt
    rw [natFinSum_split _ (7 * q) 7]
    have h1 := m19_r4_7_infinite_fekete_tiling_ub q A (isKAPFreeInt_mono (by omega) hA)
    have h2 := m19_exact_r4_7_eq_5.2 (fun i => A (7 * q + i))
      (isKAPFreeInt_shift (7 * q) (by omega) hA)
    unfold cardInt at h1 h2
    dsimp only at h2
    omega

/-- General-`N` Fekete block-tiling upper bound extending `m19_r4_7_infinite_fekete_tiling_ub`
from multiples of `7` to every `N : Nat`. -/
theorem m19_r4_7_general_tiling_ub (N : Nat) (A : Nat → Bool) (hA : IsKAPFreeInt N 4 A) :
    cardInt N A ≤ 5 * (N / 7) + N % 7 := by
  have hdiv : 7 * (N / 7) + N % 7 = N := Nat.div_add_mod N 7
  have hA' : IsKAPFreeInt (7 * (N / 7) + N % 7) 4 A := by
    rw [hdiv]
    exact hA
  conv => lhs; rw [← hdiv]
  unfold cardInt
  rw [natFinSum_split _ (7 * (N / 7)) (N % 7)]
  have h1 := m19_r4_7_infinite_fekete_tiling_ub (N / 7) A (isKAPFreeInt_mono (by omega) hA')
  have h2 := cardInt_le (N % 7) (fun i => A (7 * (N / 7) + i))
  unfold cardInt at h1 h2
  dsimp only at h2
  omega

end Erdos142.M19ExactR4Benchmarks
