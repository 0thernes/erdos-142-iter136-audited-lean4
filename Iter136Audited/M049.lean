set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M049 — Ruzsa `k = 5` Popular-Difference Separation Witnesses on `Z/29Z`, `Z/23Z` & Universal `Z^d` Quadratic-Shell Obstruction

- **Original atlas filename:** `Z_Ruzsa_k5_Obstruction_Witness.lean`
- **Namespace:** `Erdos142.ZRuzsaK5Obstruction`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `REVISED_DEFECT_REFUTED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction & defects found:**
The unedited draft extract failed Lean 4.36.0 Core compilation with explicit `decide`
refutations (`Tactic 'decide' proved that the proposition ... is false`) together with a
broken case split and tactic-parsing errors in Part 2. Forensic audit established:

1. **All 16 original theorem *statements* (8 in Part 1 and 8 in Part 2) are mathematically
   TRUE** and are preserved verbatim below without weakening.
2. **Defect 1 (Three mathematically FALSE hardcoded `d = 1` witness assertions inside raw
   Part 1 `decide` proofs):**
   Although the existential theorem statements in Part 1 are true, the raw proof terms
   hardcoded step `d = 1` in three `decide` checks that are arithmetically FALSE:
   - `ruzsaA29_popular_3ap_exists` (raw line 21) tried `d = 1`, where
     `apCountStep 29 3 ruzsaA29 1 = 3` (`{1,2,3}, {2,3,4}, {3,4,5}`) and
     `3 * 29^2 = 2523 < 3375 = 15^3` (FALSE). Formally refuted in
     `defect_ruzsaA29_step1_popular_3ap_refuted`; repaired with `d = 3`
     (`apCountStep 29 3 ruzsaA29 3 = 6`, `6 * 29^2 = 5046 >= 3375`) in
     `ruzsaA29_popular_3ap_step3_corrected`.
   - `ruzsaA29_popular_4ap_exists` (raw line 24) tried `d = 1`, where
     `apCountStep 29 4 ruzsaA29 1 = 2` (`{1,2,3,4}, {2,3,4,5}`) and
     `2 * 29^3 = 48778 < 50625 = 15^4` (FALSE). Formally refuted in
     `defect_ruzsaA29_step1_popular_4ap_refuted`; repaired with `d = 3`
     (`apCountStep 29 4 ruzsaA29 3 = 3`, `3 * 29^3 = 73167 >= 50625`) in
     `ruzsaA29_popular_4ap_step3_corrected`. Remarkably, `d = 3` simultaneously
     witnesses popular 3-AP, popular 4-AP, positive 5-AP (`(21, 24, 27, 1, 4)`),
     and failure of the popular 5-AP threshold (`ruzsaA29_simultaneous_step3_separation_corrected`).
   - `ruzsaA23_popular_3ap_and_4ap` (raw line 38, right conjunct) tried `d = 1`, where
     `apCountStep 23 4 ruzsaA23 1 = 1` (`{18,19,20,21}`) and
     `1 * 23^3 = 12167 < 20736 = 12^4` (FALSE; `d = 1` succeeds for 3-APs on `ruzsaA23`
     with `4 * 23^2 = 2116 >= 1728`, but fails for 4-APs). Formally refuted in
     `defect_ruzsaA23_step1_popular_4ap_refuted`; repaired with `d = 2`
     (`apCountStep 23 4 ruzsaA23 2 = 2`, `2 * 23^3 = 24334 >= 20736`) in
     `ruzsaA23_popular_4ap_step2_corrected` (and `d = 2` simultaneously witnesses popular
     3-AP, popular 4-AP, and zero 5-APs in `ruzsaA23_simultaneous_step2_separation_corrected`).
3. **Defect 2 (Mathematically FALSE branch sub-claim in raw `int_sq_pos_of_ne_zero` plus
   Lean 4.36.0 tactic-syntax bugs in Part 2):**
   Raw line 61 split on `Int.le_total 1 x` and attempted `have hn : 1 <= -x := by omega`
   in the `x <= 1` branch, which is false at `x = 1` (`1 != 0` and `1 <= 1`, yet
   `not (1 <= -1)`). Formally refuted in `defect_int_sq_pos_branch_refuted` and repaired
   via `Int.le_total 0 x`. Single-line `have ... := by simp [...]; omega` chains in
   `int_sq_nonneg` and `int_sq_pos_of_ne_zero`, plus unreduced `Fin.val` goals in Part 1,
   are cleanly fixed with zero warnings.

**Exact formal boundary:**
- Part 1 machine-checks finite cyclic-group witnesses on `Z/29Z` (`|A| = 15 > 29/2`,
  positive 5-APs, popular 3-AP and 4-AP steps, no popular 5-AP step) and `Z/23Z`
  (`|A| = 12 > 23/2`, popular 3-AP and 4-AP steps, zero nontrivial 5-APs), together with
  exact classifications of all popular 3-AP/4-AP steps and direct Prop-level 5-AP audits
  verifying `apCountStep` without reliance on `foldl` semantics.
- Part 2 machine-checks, for every dimension `d : Nat`, the exact Euclidean squared-norm
  5-AP identities on `Z^d` and the conditional `(1 : 4)`-skewed-average-free quadratic-shell
  5-AP obstruction (`ruzsa_5ap_skew14_obstruction`), together with concrete all-dimension
  non-vacuity instantiations: arbitrary 4-layer shells `[R, R + 3]` (`thin_shell_no_nontriv_5ap`)
  and arbitrary two-sphere shells `{u, v}` (`two_shell_no_nontriv_5ap`), including `S = {1, 9}`
  which contains the nontrivial 4-AP `(-3 e_0, -e_0, e_0, 3 e_0)` in every dimension `d >= 1`
  while forbidding all nontrivial 5-APs (`nonvacuity_ruzsa_5ap_skew14_obstruction`).
- This module formalizes Ruzsa's finite-difference quadratic-shell obstruction mechanism
  and two finite cyclic-group examples; it does NOT construct an asymptotic positive-density
  subset of `{1, ..., N}` failing the 5-AP popular-difference threshold `alpha^5 - eps`
  (Ruzsa's Behrend-density construction in Bergelson-Host-Kra 2005), nor does it establish
  any asymptotic bound on `r_k(N)`.
-/

namespace Erdos142.ZRuzsaK5Obstruction


/-! ### Part 1: High-Density Popular-Difference Separation Witnesses on `Z/29Z` and `Z/23Z` -/


def apCountStep (N k : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  (List.range N).foldl (fun acc x =>
    if (List.range k).all (fun j => A ((x + j * d) % N)) then acc + 1 else acc) 0


def setCardN (N : Nat) (A : Nat → Bool) : Nat :=
  (List.range N).foldl (fun acc x => if A x then acc + 1 else acc) 0


/-- Explicit 15-element witness on `Z/29Z` (density `15/29 > 1/2`) with strictly positive 5-APs. -/
def ruzsaA29 : Nat → Bool := fun x =>
  match x % 29 with
  | 1 | 2 | 3 | 4 | 5 | 8 | 13 | 15 | 17 | 20 | 21 | 23 | 24 | 27 | 28 => true
  | _ => false


/-- Explicit 12-element witness on `Z/23Z` (density `12/23 > 1/2`) separating popular 3/4-APs from 5-APs. -/
def ruzsaA23 : Nat → Bool := fun x =>
  match x % 23 with
  | 0 | 2 | 9 | 10 | 11 | 13 | 14 | 15 | 18 | 19 | 20 | 21 => true
  | _ => false


/-! #### Forensic Refutations of the Three False `d = 1` Witness Checks in the Raw Draft -/


/-- **DEFECT REFUTATION 1a:** Raw `ruzsaA29_popular_3ap_exists` attempted `d = 1` by `decide`,
    which is FALSE: `apCountStep 29 3 ruzsaA29 1 = 3`, so `3 * 29^2 = 2523 < 3375 = 15^3`. -/
theorem defect_ruzsaA29_step1_popular_3ap_refuted :
    apCountStep 29 3 ruzsaA29 1 = 3 ∧
    ¬ (15 ^ 3 <= apCountStep 29 3 ruzsaA29 1 * 29 ^ 2) := by
  decide


/-- **DEFECT REFUTATION 1b:** Raw `ruzsaA29_popular_4ap_exists` attempted `d = 1` by `decide`,
    which is FALSE: `apCountStep 29 4 ruzsaA29 1 = 2`, so `2 * 29^3 = 48778 < 50625 = 15^4`. -/
theorem defect_ruzsaA29_step1_popular_4ap_refuted :
    apCountStep 29 4 ruzsaA29 1 = 2 ∧
    ¬ (15 ^ 4 <= apCountStep 29 4 ruzsaA29 1 * 29 ^ 3) := by
  decide


/-- **DEFECT REFUTATION 1c:** Raw `ruzsaA23_popular_3ap_and_4ap` (right conjunct) attempted `d = 1`
    by `decide`, which is FALSE: `apCountStep 23 4 ruzsaA23 1 = 1`, so
    `1 * 23^3 = 12167 < 20736 = 12^4`. -/
theorem defect_ruzsaA23_step1_popular_4ap_refuted :
    apCountStep 23 4 ruzsaA23 1 = 1 ∧
    ¬ (12 ^ 4 <= apCountStep 23 4 ruzsaA23 1 * 23 ^ 3) := by
  decide


/-- Combined refutation of all three false `d = 1` `decide` subgoals from the raw draft. -/
theorem defect_raw_step1_witnesses_refuted :
    ¬ (15 ^ 3 <= apCountStep 29 3 ruzsaA29 1 * 29 ^ 2) ∧
    ¬ (15 ^ 4 <= apCountStep 29 4 ruzsaA29 1 * 29 ^ 3) ∧
    ¬ (12 ^ 4 <= apCountStep 23 4 ruzsaA23 1 * 23 ^ 3) :=
  ⟨defect_ruzsaA29_step1_popular_3ap_refuted.2,
   defect_ruzsaA29_step1_popular_4ap_refuted.2,
   defect_ruzsaA23_step1_popular_4ap_refuted.2⟩


/-! #### Honestly Corrected Concrete Step Witnesses (`d = 3` on `Z/29Z`, `d = 2` on `Z/23Z`) -/


/-- Corrected concrete popular 3-AP witness on `Z/29Z`: `d = 3` achieves count `6`
    (`6 * 29^2 = 5046 >= 3375 = 15^3`). -/
theorem ruzsaA29_popular_3ap_step3_corrected :
    apCountStep 29 3 ruzsaA29 3 = 6 ∧
    15 ^ 3 <= apCountStep 29 3 ruzsaA29 3 * 29 ^ 2 := by
  decide


/-- Corrected concrete popular 4-AP witness on `Z/29Z`: `d = 3` achieves count `3`
    (`3 * 29^3 = 73167 >= 50625 = 15^4`). -/
theorem ruzsaA29_popular_4ap_step3_corrected :
    apCountStep 29 4 ruzsaA29 3 = 3 ∧
    15 ^ 4 <= apCountStep 29 4 ruzsaA29 3 * 29 ^ 3 := by
  decide


/-- Single-step simultaneous separation on `Z/29Z` at `d = 3`: popular 3-AP (`6`),
    popular 4-AP (`3`), strictly positive 5-AP (`1`, via `(21, 24, 27, 1, 4)`), yet
    strictly below the popular 5-AP threshold (`707281 < 759375`). -/
theorem ruzsaA29_simultaneous_step3_separation_corrected :
    apCountStep 29 3 ruzsaA29 3 = 6 ∧
    15 ^ 3 <= apCountStep 29 3 ruzsaA29 3 * 29 ^ 2 ∧
    apCountStep 29 4 ruzsaA29 3 = 3 ∧
    15 ^ 4 <= apCountStep 29 4 ruzsaA29 3 * 29 ^ 3 ∧
    apCountStep 29 5 ruzsaA29 3 = 1 ∧
    apCountStep 29 5 ruzsaA29 3 * 29 ^ 4 < 15 ^ 5 := by
  decide


/-- Corrected concrete popular 4-AP witness on `Z/23Z`: `d = 2` achieves count `2`
    (`2 * 23^3 = 24334 >= 20736 = 12^4`). -/
theorem ruzsaA23_popular_4ap_step2_corrected :
    apCountStep 23 4 ruzsaA23 2 = 2 ∧
    12 ^ 4 <= apCountStep 23 4 ruzsaA23 2 * 23 ^ 3 := by
  decide


/-- Single-step simultaneous separation on `Z/23Z` at `d = 2`: popular 3-AP (`4`),
    popular 4-AP (`2`), and zero 5-APs (`0`). -/
theorem ruzsaA23_simultaneous_step2_separation_corrected :
    apCountStep 23 3 ruzsaA23 2 = 4 ∧
    12 ^ 3 <= apCountStep 23 3 ruzsaA23 2 * 23 ^ 2 ∧
    apCountStep 23 4 ruzsaA23 2 = 2 ∧
    12 ^ 4 <= apCountStep 23 4 ruzsaA23 2 * 23 ^ 3 ∧
    apCountStep 23 5 ruzsaA23 2 = 0 := by
  decide


/-! #### Original Part 1 Theorems (Preserved Verbatim with Valid Witnesses) -/


theorem ruzsaA29_card : setCardN 29 ruzsaA29 = 15 := by decide


theorem ruzsaA29_popular_3ap_exists :
    ∃ d : Fin 29, 0 < d.val ∧ 15 ^ 3 <= apCountStep 29 3 ruzsaA29 d.val * 29 ^ 2 :=
  ⟨⟨3, by decide⟩, by decide, ruzsaA29_popular_3ap_step3_corrected.2⟩


theorem ruzsaA29_popular_4ap_exists :
    ∃ d : Fin 29, 0 < d.val ∧ 15 ^ 4 <= apCountStep 29 4 ruzsaA29 d.val * 29 ^ 3 :=
  ⟨⟨3, by decide⟩, by decide, ruzsaA29_popular_4ap_step3_corrected.2⟩


theorem ruzsaA29_has_nontriv_5ap :
    ∃ d : Fin 29, 0 < d.val ∧ 0 < apCountStep 29 5 ruzsaA29 d.val :=
  ⟨⟨1, by decide⟩, by decide, by decide⟩


/-- **MAIN B02 THEOREM 1 (EXACT POSITIVE-5-AP POPULAR-DIFFERENCE FAILURE ON `Z/29Z`)**:
    For `ruzsaA29 ⊆ Z/29Z` (`|A| = 15 > 29/2`, strictly positive 5-APs, AND popular 3-AP & 4-AP steps exist),
    EVERY nonzero step `d ∈ {1..28}` has `#5AP_d(A) * 29^4 < 15^5` (`<= 707,281 < 759,375`). -/
theorem ruzsa_k5_Z29_popular_failure :
    ∀ d : Fin 29, 0 < d.val → apCountStep 29 5 ruzsaA29 d.val * 29 ^ 4 < 15 ^ 5 := by
  decide


theorem ruzsaA23_card : setCardN 23 ruzsaA23 = 12 := by decide


theorem ruzsaA23_popular_3ap_and_4ap :
    (∃ d : Fin 23, 0 < d.val ∧ 12 ^ 3 <= apCountStep 23 3 ruzsaA23 d.val * 23 ^ 2) ∧
    (∃ d : Fin 23, 0 < d.val ∧ 12 ^ 4 <= apCountStep 23 4 ruzsaA23 d.val * 23 ^ 3) :=
  ⟨⟨⟨1, by decide⟩, by decide, by decide⟩,
   ⟨⟨2, by decide⟩, by decide, ruzsaA23_popular_4ap_step2_corrected.2⟩⟩


/-- **MAIN B02 THEOREM 2 (ZERO-5-AP HIGH-DENSITY SEPARATION ON `Z/23Z`)**:
    Density `12/23 > 1/2`, popular 3-AP and 4-AP steps exist, yet `#5AP_d = 0` for ALL `d ≠ 0`. -/
theorem ruzsa_k5_Z23_zero_5ap :
    ∀ d : Fin 23, 0 < d.val → apCountStep 23 5 ruzsaA23 d.val = 0 := by
  decide


/-! #### Complete Step Classifications & Direct Elementwise 5-AP Verification -/


/-- Exact classification of all popular 3-AP, popular 4-AP, and nonzero 5-AP steps on `Z/29Z`. -/
theorem ruzsaA29_step_classification :
    (∀ d : Fin 29, 0 < d.val →
      (15 ^ 3 <= apCountStep 29 3 ruzsaA29 d.val * 29 ^ 2 ↔
       d.val = 3 ∨ d.val = 7 ∨ d.val = 13 ∨ d.val = 16 ∨ d.val = 22 ∨ d.val = 26)) ∧
    (∀ d : Fin 29, 0 < d.val →
      (15 ^ 4 <= apCountStep 29 4 ruzsaA29 d.val * 29 ^ 3 ↔
       d.val = 3 ∨ d.val = 26)) ∧
    (∀ d : Fin 29, 0 < d.val → apCountStep 29 5 ruzsaA29 d.val <= 1) ∧
    (∀ d : Fin 29, 0 < d.val →
      (0 < apCountStep 29 5 ruzsaA29 d.val ↔
       d.val = 1 ∨ d.val = 3 ∨ d.val = 12 ∨ d.val = 17 ∨ d.val = 26 ∨ d.val = 28)) := by
  decide


/-- Exact classification of all popular 3-AP and popular 4-AP steps on `Z/23Z`. -/
theorem ruzsaA23_step_classification :
    (∀ d : Fin 23, 0 < d.val →
      (12 ^ 3 <= apCountStep 23 3 ruzsaA23 d.val * 23 ^ 2 ↔
       d.val = 1 ∨ d.val = 2 ∨ d.val = 5 ∨ d.val = 18 ∨ d.val = 21 ∨ d.val = 22)) ∧
    (∀ d : Fin 23, 0 < d.val →
      (12 ^ 4 <= apCountStep 23 4 ruzsaA23 d.val * 23 ^ 3 ↔
       d.val = 2 ∨ d.val = 21)) := by
  decide


/-- Direct elementwise (Prop-level) enumeration of all 6 directed nontrivial 5-APs in `ruzsaA29`,
    independent of `apCountStep` / `List.foldl`. -/
theorem ruzsaA29_exact_nontrivial_5aps_direct :
    ∀ x d : Fin 29, 0 < d.val →
      ((ruzsaA29 x.val = true ∧
        ruzsaA29 ((x.val + d.val) % 29) = true ∧
        ruzsaA29 ((x.val + 2 * d.val) % 29) = true ∧
        ruzsaA29 ((x.val + 3 * d.val) % 29) = true ∧
        ruzsaA29 ((x.val + 4 * d.val) % 29) = true) ↔
       ((x.val = 1 ∧ d.val = 1) ∨
        (x.val = 4 ∧ d.val = 26) ∨
        (x.val = 5 ∧ d.val = 28) ∨
        (x.val = 8 ∧ d.val = 12) ∨
        (x.val = 21 ∧ d.val = 3) ∨
        (x.val = 27 ∧ d.val = 17))) := by
  decide


/-- Direct elementwise (Prop-level) proof that `ruzsaA23` contains ZERO nontrivial 5-APs in `Z/23Z`,
    independent of `apCountStep` / `List.foldl`. -/
theorem ruzsaA23_no_nontrivial_5ap_direct :
    ∀ x d : Fin 23, 0 < d.val →
      ¬ (ruzsaA23 x.val = true ∧
         ruzsaA23 ((x.val + d.val) % 23) = true ∧
         ruzsaA23 ((x.val + 2 * d.val) % 23) = true ∧
         ruzsaA23 ((x.val + 3 * d.val) % 23) = true ∧
         ruzsaA23 ((x.val + 4 * d.val) % 23) = true) := by
  decide


/-! ### Part 2: Universal Infinite-Dimensional Ruzsa Quadratic-Shell 5-AP Obstruction on `Z^d` -/


def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k


theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]


theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega


theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind


theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega


/-- **DEFECT REFUTATION 2:** Raw `int_sq_pos_of_ne_zero` split on `Int.le_total 1 x` and claimed
    `1 <= -x` in the `x <= 1` branch, which fails at `x = 1`. -/
theorem defect_int_sq_pos_branch_refuted :
    ¬ (∀ x : Int, x ≠ 0 → x <= 1 → 1 <= -x) := by
  intro h
  have h1 := h 1 (by omega) (by omega)
  omega


theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  match Int.le_total 0 x with
  | Or.inl h =>
    have h1 : 1 <= x := by omega
    have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  | Or.inr h =>
    have hn : 1 <= -x := by omega
    have hm := Int.mul_le_mul hn hn (by omega) (by omega)
    have hre : (-x) * (-x) = x * x := by grind
    omega


/-- Squared Euclidean norm `||v||_2^2 = ∑_{i < d} v_i^2` on `Z^d` (exact integer). -/
def normSqZ (d : Nat) (v : Nat → Int) : Int := intFinSum (fun i => v i * v i) d


theorem normSqZ_nonneg (d : Nat) (v : Nat → Int) : 0 <= normSqZ d v := by
  unfold normSqZ
  induction d with
  | zero => simp [intFinSum]
  | succ q ih =>
    simp only [intFinSum]
    have hq := int_sq_nonneg (v q)
    omega


theorem normSqZ_pos_of_nonzero (d : Nat) (h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0) :
    0 < normSqZ d h := by
  unfold normSqZ
  induction d with
  | zero => omega
  | succ q ih =>
    simp only [intFinSum]
    by_cases heq : i0 = q
    · subst heq
      have hnn : 0 <= intFinSum (fun i => h i * h i) i0 := normSqZ_nonneg i0 h
      have hp := int_sq_pos_of_ne_zero hnz
      omega
    · have hp := ih (by omega)
      have hnn := int_sq_nonneg (h q)
      omega


/-- **MAIN B02 THEOREM 3 (UNIVERSAL INFINITE-DIMENSIONAL RUZSA QUADRATIC-SHELL 5-AP IDENTITIES ON `Z^d`)**:
    For EVERY dimension `d : Nat` and EVERY `x, h : Nat → Int`, letting `q(j) = ||x + j*h||_2^2` and `s = ||h||_2^2`:
      1. `q(-1) + q(1) = 2 * q(0) + 2 * s`,
      2. `q(-2) + q(2) = 2 * q(0) + 8 * s`,
      3. `(q(-2) + q(2)) - 4 * (q(-1) + q(1)) + 6 * q(0) = 0`. -/
theorem ruzsa_5ap_quadratic_shell_identity (d : Nat) (x h : Nat → Int) :
    let q : Int → Int := fun j => normSqZ d (fun i => x i + j * h i)
    let s : Int := normSqZ d h
    q (-1) + q 1 = 2 * q 0 + 2 * s ∧
    q (-2) + q 2 = 2 * q 0 + 8 * s ∧
    (q (-2) + q 2) - 4 * (q (-1) + q 1) + 6 * q 0 = 0 := by
  dsimp only
  have h1 : normSqZ d (fun i => x i + (-1) * h i) + normSqZ d (fun i => x i + 1 * h i) =
            2 * normSqZ d (fun i => x i + 0 * h i) + 2 * normSqZ d h := by
    unfold normSqZ
    rw [← intFinSum_add, ← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_add]
    apply intFinSum_congr d
    intro i _
    grind
  have h2 : normSqZ d (fun i => x i + (-2) * h i) + normSqZ d (fun i => x i + 2 * h i) =
            2 * normSqZ d (fun i => x i + 0 * h i) + 8 * normSqZ d h := by
    unfold normSqZ
    rw [← intFinSum_add, ← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_add]
    apply intFinSum_congr d
    intro i _
    grind
  refine ⟨h1, h2, ?_⟩
  omega


/-- **MAIN B02 THEOREM 4 (INFINITE-FAMILY `(1:4)`-AVERAGE-FREE QUADRATIC SHELL OBSTRUCTION)**:
    If a shell set `S ⊆ Z` avoids the `(1 : 4)` skewed average configuration
      `∃ r ∈ S, a1, b1, a2, b2 ∈ S, s > 0, a1 + b1 = 2*r + 2*s ∧ a2 + b2 = 2*r + 8*s`,
    then for EVERY dimension `d >= 1`, the Euclidean shell `A_S = {x ∈ Z^d : ||x||_2^2 ∈ S}`
    contains ZERO nontrivial 5-APs `(x - 2h, x - h, x, x + h, x + 2h)` (`h ≠ 0`). -/
theorem ruzsa_5ap_skew14_obstruction (d : Nat) (S : Int → Prop)
    (havoid : ∀ r a1 b1 a2 b2 s : Int,
      S r → S a1 → S b1 → S a2 → S b2 → 0 < s → a1 + b1 = 2 * r + 2 * s → a2 + b2 = 2 * r + 8 * s → False)
    (x h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0)
    (h_m2 : S (normSqZ d (fun i => x i + (-2) * h i)))
    (h_m1 : S (normSqZ d (fun i => x i + (-1) * h i)))
    (h_0  : S (normSqZ d (fun i => x i + 0 * h i)))
    (h_p1 : S (normSqZ d (fun i => x i + 1 * h i)))
    (h_p2 : S (normSqZ d (fun i => x i + 2 * h i))) : False := by
  have hid := ruzsa_5ap_quadratic_shell_identity d x h
  dsimp only at hid
  exact havoid _ _ _ _ _ (normSqZ d h) h_0 h_m1 h_p1 h_m2 h_p2
    (normSqZ_pos_of_nonzero d h i0 hi0 hnz) hid.1 hid.2.1


/-! ### Part 3: Non-Vacuity & Concrete All-Dimension Quadratic-Shell Instantiations -/


/-- Any 4-layer consecutive integer shell `[R, R + 3]` avoids the `(1 : 4)` skewed average
    configuration, since `a2 + b2 - 2*r <= 6 < 8 <= 8*s` for every `s > 0`. -/
theorem thin_shell_avoids_skew14 (R : Int) :
    ∀ r a1 b1 a2 b2 s : Int,
      (R <= r ∧ r <= R + 3) →
      (R <= a1 ∧ a1 <= R + 3) →
      (R <= b1 ∧ b1 <= R + 3) →
      (R <= a2 ∧ a2 <= R + 3) →
      (R <= b2 ∧ b2 <= R + 3) →
      0 < s → a1 + b1 = 2 * r + 2 * s → a2 + b2 = 2 * r + 8 * s → False := by
  intro r a1 b1 a2 b2 s hr _ _ ha2 hb2 hs _ h2
  omega


/-- Unconditional all-dimension corollary: for every `d : Nat` and `R : Int`, the 4-layer
    Euclidean shell `{x ∈ Z^d : R <= ||x||_2^2 <= R + 3}` contains ZERO nontrivial 5-APs. -/
theorem thin_shell_no_nontriv_5ap (d : Nat) (R : Int)
    (x h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0)
    (h_m2 : R <= normSqZ d (fun i => x i + (-2) * h i) ∧ normSqZ d (fun i => x i + (-2) * h i) <= R + 3)
    (h_m1 : R <= normSqZ d (fun i => x i + (-1) * h i) ∧ normSqZ d (fun i => x i + (-1) * h i) <= R + 3)
    (h_0  : R <= normSqZ d (fun i => x i + 0 * h i) ∧ normSqZ d (fun i => x i + 0 * h i) <= R + 3)
    (h_p1 : R <= normSqZ d (fun i => x i + 1 * h i) ∧ normSqZ d (fun i => x i + 1 * h i) <= R + 3)
    (h_p2 : R <= normSqZ d (fun i => x i + 2 * h i) ∧ normSqZ d (fun i => x i + 2 * h i) <= R + 3) :
    False :=
  ruzsa_5ap_skew14_obstruction d (fun z => R <= z ∧ z <= R + 3)
    (thin_shell_avoids_skew14 R) x h i0 hi0 hnz h_m2 h_m1 h_0 h_p1 h_p2


/-- Every two-shell set `S = {u, v}` (including any single Behrend sphere when `u = v`)
    avoids the `(1 : 4)` skewed average configuration: if `a1 + b1 - 2*r = 2*s > 0` then
    `2*s >= |v - u|`, forcing `a2 + b2 - 2*r = 8*s >= 4*|v - u| > 2*|v - u| >= a2 + b2 - 2*r`. -/
theorem two_shell_avoids_skew14 (u v : Int) :
    ∀ r a1 b1 a2 b2 s : Int,
      (r = u ∨ r = v) → (a1 = u ∨ a1 = v) → (b1 = u ∨ b1 = v) →
      (a2 = u ∨ a2 = v) → (b2 = u ∨ b2 = v) →
      0 < s → a1 + b1 = 2 * r + 2 * s → a2 + b2 = 2 * r + 8 * s → False := by
  intro r a1 b1 a2 b2 s hr ha1 hb1 ha2 hb2 hs h1 h2
  rcases hr with rfl | rfl <;>
    rcases ha1 with rfl | rfl <;>
    rcases hb1 with rfl | rfl <;>
    rcases ha2 with rfl | rfl <;>
    rcases hb2 with rfl | rfl <;>
    omega


/-- Unconditional all-dimension corollary: for every `d : Nat` and `u, v : Int`, the two-sphere
    shell `{x ∈ Z^d : ||x||_2^2 = u ∨ ||x||_2^2 = v}` contains ZERO nontrivial 5-APs. -/
theorem two_shell_no_nontriv_5ap (d : Nat) (u v : Int)
    (x h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0)
    (h_m2 : normSqZ d (fun i => x i + (-2) * h i) = u ∨ normSqZ d (fun i => x i + (-2) * h i) = v)
    (h_m1 : normSqZ d (fun i => x i + (-1) * h i) = u ∨ normSqZ d (fun i => x i + (-1) * h i) = v)
    (h_0  : normSqZ d (fun i => x i + 0 * h i) = u ∨ normSqZ d (fun i => x i + 0 * h i) = v)
    (h_p1 : normSqZ d (fun i => x i + 1 * h i) = u ∨ normSqZ d (fun i => x i + 1 * h i) = v)
    (h_p2 : normSqZ d (fun i => x i + 2 * h i) = u ∨ normSqZ d (fun i => x i + 2 * h i) = v) :
    False :=
  ruzsa_5ap_skew14_obstruction d (fun z => z = u ∨ z = v)
    (two_shell_avoids_skew14 u v) x h i0 hi0 hnz h_m2 h_m1 h_0 h_p1 h_p2


/-- Exact squared norm of a first-coordinate vector `c * e_0` in `Z^d` (`d >= 1`). -/
theorem normSqZ_e0 : ∀ (d : Nat), 0 < d → ∀ (c : Int),
    normSqZ d (fun i => if i = 0 then c else 0) = c * c
  | 0, hd, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, c => by simp [normSqZ, intFinSum]
  | m + 2, _, c => by
    have ih := normSqZ_e0 (m + 1) (Nat.succ_pos m) c
    unfold normSqZ at ih ⊢
    dsimp only at ih
    change intFinSum (fun i => (if i = 0 then c else 0) * (if i = 0 then c else 0)) (m + 1) +
      (if m + 1 = 0 then c else 0) * (if m + 1 = 0 then c else 0) = c * c
    rw [ih]
    simp


/-- **Non-vacuity & 4-AP/5-AP separation witness for `ruzsa_5ap_skew14_obstruction`:**
    In EVERY dimension `d >= 1`, the shell `S = {1, 9}` satisfies `havoid` (so `A_S` has
    ZERO nontrivial 5-APs via `ruzsa_5ap_skew14_obstruction`), YET `A_S ⊆ Z^d` is non-empty
    and explicitly contains the nontrivial 4-AP `(-3 e_0, -e_0, e_0, 3 e_0)` with step `2 e_0`. -/
theorem nonvacuity_ruzsa_5ap_skew14_obstruction (d : Nat) (hd : 0 < d) :
    ∃ S : Int → Prop,
      (∀ r a1 b1 a2 b2 s : Int,
        S r → S a1 → S b1 → S a2 → S b2 → 0 < s →
        a1 + b1 = 2 * r + 2 * s → a2 + b2 = 2 * r + 8 * s → False) ∧
      (∃ x h : Nat → Int, ∃ i0 : Nat, i0 < d ∧ h i0 ≠ 0 ∧
        S (normSqZ d (fun i => x i + 0 * h i)) ∧
        S (normSqZ d (fun i => x i + 1 * h i)) ∧
        S (normSqZ d (fun i => x i + 2 * h i)) ∧
        S (normSqZ d (fun i => x i + 3 * h i))) := by
  refine ⟨fun z => z = 1 ∨ z = 9, two_shell_avoids_skew14 1 9, ?_⟩
  let x : Nat → Int := fun i => if i = 0 then -3 else 0
  let h : Nat → Int := fun i => if i = 0 then 2 else 0
  refine ⟨x, h, 0, hd, by decide, ?_, ?_, ?_, ?_⟩
  · have hEq : (fun i => x i + 0 * h i) = (fun i => if i = 0 then (-3 : Int) else 0) := by
      funext i; dsimp only [x, h]; split <;> omega
    rw [hEq, normSqZ_e0 d hd (-3)]
    exact Or.inr (by decide)
  · have hEq : (fun i => x i + 1 * h i) = (fun i => if i = 0 then (-1 : Int) else 0) := by
      funext i; dsimp only [x, h]; split <;> omega
    rw [hEq, normSqZ_e0 d hd (-1)]
    exact Or.inl (by decide)
  · have hEq : (fun i => x i + 2 * h i) = (fun i => if i = 0 then (1 : Int) else 0) := by
      funext i; dsimp only [x, h]; split <;> omega
    rw [hEq, normSqZ_e0 d hd 1]
    exact Or.inl (by decide)
  · have hEq : (fun i => x i + 3 * h i) = (fun i => if i = 0 then (3 : Int) else 0) := by
      funext i; dsimp only [x, h]; split <;> omega
    rw [hEq, normSqZ_e0 d hd 3]
    exact Or.inr (by decide)


end Erdos142.ZRuzsaK5Obstruction
