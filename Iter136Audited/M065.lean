set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M065 — Abstract Multi-Round Quadratic Density-Increment Recursion & Universal-Oracle Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `F5_M03_MultiRound_QuadRecursion.lean` (Module 65, namespace `Erdos142.F5M03MultiRoundRecursion`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (9 tactic/syntax errors: redundant `; grind` after `simp` in base cases, `Nat.add_comm` pattern mismatch in `f5_m03_cumulative_codim_budget`, and `;` tactic chaining parsed inside `by omega` in `f5_m03_build_trajectory`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `F_ConditionalOrInfrastructure`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies the abstract density-increment halting bounds, quadratic codimension budget,
and multi-round iteration engine of Module 65:

1. **Exact Rational-Free Density-Increment Halting Bounds (Part 1 — Verified Verbatim):**
   Unconditionally proves `additive_density_increment_progress`, `additive_density_halts_bound`,
   `mult_density_increment_progress`, and `mult_density_halts_bound` verbatim without weakening.
2. **Exact Polynomial Codimension Budget (Part 2 — Verified Verbatim + Tightness):**
   Unconditionally proves `f5_m03_cumulative_codim_budget` verbatim (`d2 t ≤ t * Q_step` and
   `d1 t ≤ t * L_step + t * (t - 1) * Q_step * R` under the `2 * d2 * R` recurrence), together with
   `f5_m03_cumulative_codim_budget_exact` showing that the quadratic formula is attained with equality.
3. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Step Oracle):**
   In the original extract, both `f5_m03_build_trajectory` and `f5_m03_multiround_contradiction_mult`
   assume a universal single-round step oracle quantifying over **all** `st : QuadIterState` with
   `st.d1 + st.d2 + R_min ≤ n`, demanding a successor `st'` with
   `(q + p) * st.num * st'.den ≤ q * st'.num * st.den`.
   Because `QuadIterState` includes full-density states (`num = den > 0`, e.g. `⟨0, 0, 1, 1, _, _⟩`),
   and more generally every state above the density ceiling `q * st.den < (q + p) * st.num`, no valid
   successor `st'` with `st'.num ≤ st'.den` can exist whenever `0 < p` and `R_min ≤ n`.
   * Formally refuted in `defect_full_density_mult_forces_p_zero`, `defect_above_ceiling_no_mult_step`,
     `defect_above_ceiling_no_add_step`, `defect_quadStepOracle_iff_p_eq_zero` (`quadStepOracle ↔ p = 0`),
     `defect_quadStepOracle_refuted`, `defect_quadStepOracle_under_budget_refuted`,
     `defect_p_eq_zero_conclusion_trivial`, `defect_quadAddStepOracle_iff_p_eq_zero`, and
     `defect_quadAddStepOracle_refuted`.
   * Consequently, while the raw implications `f5_m03_build_trajectory` and
     `f5_m03_multiround_contradiction_mult` are preserved and proved verbatim (as logically valid
     implications), they are **vacuous for every positive density increment `0 < p`** (since `hbudget`
     implies `R_min ≤ n`, making `stepOracle` unsatisfiable) and collapse to the trivial inequality
     `q ^ T * init.num ≤ q ^ T * init.den` when `p = 0`.
4. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements, each paired with explicit positive-step
   (`0 < p`, `0 < q`, `0 < T`) non-vacuity witnesses:
   * **Finite-path bounds** (`f5_m03_finite_path_mult_corrected`, `f5_m03_finite_path_add_corrected`):
     deduce both cumulative codimension bounds and density halting bounds for any explicit finite
     trajectory `seq : Nat → QuadIterState` over `s < T`, with zero universal oracle premise.
   * **Bounded-density universal oracles & ceiling-hit dichotomy** (`quadBoundedMultOracle`,
     `quadBoundedAddOracle`, `f5_m03_build_trajectory_bounded_corrected`,
     `f5_m03_multiround_bounded_hits_ceiling_corrected`,
     `f5_m03_build_trajectory_bounded_add_corrected`,
     `f5_m03_multiround_bounded_add_hits_ceiling_corrected`): guard the universal oracle by the exact
     achievable ceiling `(q + p) * st.num ≤ q * st.den` (resp. `q * st.num + p * st.den ≤ q * st.den`),
     which is unconditionally satisfiable for every `0 < q` and every `p : Nat`, and prove that either
     a full `T`-round run exists or some round `t < T` enters the high-density regime above the ceiling
     within the codimension budget.
   * **Invariant-guarded multi-round contradiction engine**
     (`f5_m03_build_trajectory_invariant_corrected`,
     `f5_m03_multiround_contradiction_mult_invariant_corrected`,
     `f5_m03_multiround_contradiction_add_invariant_corrected`): restrict the step oracle to states
     satisfying an explicit invariant `P : QuadIterState → Prop` (modeling e.g. 4-AP-free instances),
     verified non-vacuous for `0 < p` via a concrete finite-room invariant chain.

This module formalizes abstract recursion and halting algebra only. It does **not** formalize `F_5^n`,
4-term arithmetic progressions, quadratic rank regularization, any Gowers `U^3` inverse theorem, or any
quasipolynomial or asymptotic upper bound on `r_4(F_5^n)` or `r_k(N)`.
-/

namespace Erdos142.F5M03MultiRoundRecursion

/-! ### Part 1: Exact Rational-Free Additive & Multiplicative Density-Increment Halting Theorems -/

/-- Exact Rational-Free Additive Density Progress:
    if `∀ s < t, (q * num s + p * den s) * den (s + 1) ≤ q * num (s + 1) * den s` and `0 < den s`,
    then `(q * num 0 + t * p * den 0) * den t ≤ q * num t * den 0`. -/
theorem additive_density_increment_progress (num den : Nat → Nat) (p q : Nat) (hq : 0 < q) :
    ∀ t,
      (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q * num s + p * den s) * den (s + 1) <= q * num (s + 1) * den s) →
      (q * num 0 + t * p * den 0) * den t <= q * num t * den 0
  | 0, _, _ => by
    have _ := hq
    simp
  | t + 1, hpos, hstep => by
    have ih := additive_density_increment_progress num den p q hq t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t <=
                 (q * num (t + 1) * den 0) * den t := by
      have hmid : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t =
                  ((q * num 0 + t * p * den 0) * den t) * den (t + 1) +
                  (p * den t * den (t + 1)) * den 0 := by grind
      have hmid2 : (q * num t * den 0) * den (t + 1) + (p * den t * den (t + 1)) * den 0 =
                   ((q * num t + p * den t) * den (t + 1)) * den 0 := by grind
      have hmid3 : (q * num (t + 1) * den t) * den 0 =
                   (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-- Exact Additive-Jump Halting Bound:
    if `num t ≤ den t` and `0 < den s` for all `s ≤ t`, then
    `q * num 0 + t * p * den 0 ≤ q * den 0` and `t * p ≤ q`. -/
theorem additive_density_halts_bound (num den : Nat → Nat) (p q t : Nat) (hq : 0 < q)
    (hpos : ∀ s, s <= t → 0 < den s)
    (hstep : ∀ s, s < t → (q * num s + p * den s) * den (s + 1) <= q * num (s + 1) * den s)
    (hle : num t <= den t) :
    q * num 0 + t * p * den 0 <= q * den 0 ∧ t * p <= q := by
  have hprog := additive_density_increment_progress num den p q hq t hpos hstep
  have hdt : 0 < den t := hpos t (Nat.le_refl t)
  have hd0 : 0 < den 0 := hpos 0 (Nat.zero_le t)
  have htop : q * num t * den 0 <= (q * den 0) * den t := by
    have h1 := Nat.mul_le_mul_left q hle
    have h2 := Nat.mul_le_mul_right (den 0) h1
    have hr : q * den t * den 0 = (q * den 0) * den t := by grind
    rw [hr] at h2
    exact h2
  have hcomb := Nat.le_trans hprog htop
  have h1 : q * num 0 + t * p * den 0 <= q * den 0 := Nat.le_of_mul_le_mul_right hcomb hdt
  have h2 : (t * p) * den 0 <= q * den 0 := by omega
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 hd0⟩

/-- Exact Rational-Free Multiplicative Density Progress:
    if `∀ s < t, (q + p) * num s * den (s + 1) ≤ q * num (s + 1) * den s` and `0 < den s`,
    then `(q + p) ^ t * num 0 * den t ≤ q ^ t * num t * den 0`. -/
theorem mult_density_increment_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t,
      (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := mult_density_increment_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_left (q + p) (Nat.mul_le_mul_right (den (t + 1)) ih)
    have h2 := Nat.mul_le_mul_left (q ^ t) (Nat.mul_le_mul_right (den 0) hst)
    have hL : (q + p) * ((q + p) ^ t * num 0 * den t * den (t + 1)) =
              ((q + p) ^ (t + 1) * num 0 * den (t + 1)) * den t := by
      rw [Nat.pow_succ]
      grind
    have hM : (q + p) * (q ^ t * num t * den 0 * den (t + 1)) =
              q ^ t * ((q + p) * num t * den (t + 1) * den 0) := by grind
    have hR : q ^ t * (q * num (t + 1) * den t * den 0) =
              (q ^ (t + 1) * num (t + 1) * den 0) * den t := by
      rw [Nat.pow_succ]
      grind
    rw [hL, hM] at h1
    rw [hR] at h2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hdt

/-- Exact Multiplicative-Jump Halting Bound:
    if `num t ≤ den t` and `0 < den s` for all `s ≤ t`, then
    `(q + p) ^ t * num 0 ≤ q ^ t * den 0`. -/
theorem mult_density_halts_bound (num den : Nat → Nat) (p q t : Nat)
    (hpos : ∀ s, s <= t → 0 < den s)
    (hstep : ∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s)
    (hle : num t <= den t) :
    (q + p) ^ t * num 0 <= q ^ t * den 0 := by
  have hprog := mult_density_increment_progress num den p q t hpos hstep
  have hdt : 0 < den t := hpos t (Nat.le_refl t)
  have htop : q ^ t * num t * den 0 <= (q ^ t * den 0) * den t := by
    have h1 := Nat.mul_le_mul_right (den 0) (Nat.mul_le_mul_left (q ^ t) hle)
    have hr : q ^ t * den t * den 0 = (q ^ t * den 0) * den t := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) hdt

/-! ### Part 2: Exact Polynomial Codimension Budget (`2 * d2 * R` Recurrence) -/

/-- Exact Polynomial Cumulative Codimension Budget:
    under `d1 0 = 0`, `d2 0 = 0`, `d2 (s + 1) ≤ d2 s + Q_step`, and
    `d1 (s + 1) ≤ d1 s + L_step + 2 * d2 s * R`:
      `d2 t ≤ t * Q_step` and `d1 t ≤ t * L_step + t * (t - 1) * Q_step * R`. -/
theorem f5_m03_cumulative_codim_budget (d1 d2 : Nat → Nat) (L_step Q_step R : Nat)
    (h01 : d1 0 = 0) (h02 : d2 0 = 0) :
    ∀ t,
      (∀ s, s < t → d2 (s + 1) <= d2 s + Q_step) →
      (∀ s, s < t → d1 (s + 1) <= d1 s + L_step + 2 * d2 s * R) →
      d2 t <= t * Q_step ∧ d1 t <= t * L_step + t * (t - 1) * Q_step * R
  | 0, _, _ => by simp [h01, h02]
  | t + 1, hq, hl => by
    have ⟨ih2, ih1⟩ := f5_m03_cumulative_codim_budget d1 d2 L_step Q_step R h01 h02 t
      (fun s hs => hq s (by omega)) (fun s hs => hl s (by omega))
    have hqt := hq t (Nat.lt_succ_self t)
    have hlt := hl t (Nat.lt_succ_self t)
    constructor
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · have h2d : 2 * d2 t * R <= 2 * (t * Q_step) * R :=
        Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 ih2)
      have htri : t * (t - 1) + 2 * t = (t + 1) * t := by
        cases t with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          grind
      have hsum : (t * L_step + t * (t - 1) * Q_step * R) + L_step + 2 * (t * Q_step) * R =
                  (t + 1) * L_step + (t + 1) * t * Q_step * R := by
        have hr : t * (t - 1) * Q_step * R + 2 * (t * Q_step) * R =
                  (t * (t - 1) + 2 * t) * Q_step * R := by grind
        have hre : (t * L_step + t * (t - 1) * Q_step * R) + L_step + 2 * (t * Q_step) * R =
                   (t * L_step + L_step) + (t * (t - 1) * Q_step * R + 2 * (t * Q_step) * R) := by
          omega
        have hl1 : t * L_step + L_step = (t + 1) * L_step := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hre, hl1, hr, htri]
      simp only [Nat.add_sub_cancel]
      omega

/-- Exact sharpness of `f5_m03_cumulative_codim_budget`:
    the quadratic trajectory `d2 s = s * Q_step`, `d1 s = s * L_step + s * (s - 1) * Q_step * R`
    satisfies the initial conditions and both recurrence steps with exact equality for every `s`. -/
theorem f5_m03_cumulative_codim_budget_exact (L_step Q_step R : Nat) :
    let d2 : Nat → Nat := fun s => s * Q_step
    let d1 : Nat → Nat := fun s => s * L_step + s * (s - 1) * Q_step * R
    d1 0 = 0 ∧ d2 0 = 0 ∧
    (∀ s, d2 (s + 1) = d2 s + Q_step) ∧
    (∀ s, d1 (s + 1) = d1 s + L_step + 2 * d2 s * R) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro s
    dsimp only
    rw [Nat.add_mul, Nat.one_mul]
  · intro s
    dsimp only
    have htri : s * (s - 1) + 2 * s = (s + 1) * s := by
      cases s with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        grind
    simp only [Nat.add_sub_cancel]
    have hl1 : (s + 1) * L_step = s * L_step + L_step := by
      rw [Nat.add_mul, Nat.one_mul]
    have hr : (s + 1) * s * Q_step * R =
              s * (s - 1) * Q_step * R + 2 * (s * Q_step) * R := by
      rw [← htri]
      grind
    rw [hl1, hr]
    omega

/-! ### Part 3: Original Universal-Oracle Statements (Preserved Verbatim) & Formal Defect Refutation -/

/-- State of an abstract quadratic density-increment iteration at round `t`. -/
structure QuadIterState where
  d1  : Nat
  d2  : Nat
  num : Nat
  den : Nat
  hpos : 0 < den
  hle  : num <= den

/-- Cumulative codimension budget after `T` rounds plus terminal reserve `R_min`. -/
def quadBudget (L_step Q_step R R_min T : Nat) : Nat :=
  T * L_step + T * (T - 1) * Q_step * R + T * Q_step + R_min

/-- Monotonicity of `quadBudget` in the round count `T`. -/
theorem quadBudget_mono (L_step Q_step R R_min : Nat) {T1 T2 : Nat} (h : T1 ≤ T2) :
    quadBudget L_step Q_step R R_min T1 ≤ quadBudget L_step Q_step R R_min T2 := by
  unfold quadBudget
  have h1 : T1 * L_step ≤ T2 * L_step := Nat.mul_le_mul_right L_step h
  have h2 : T1 * (T1 - 1) ≤ T2 * (T2 - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have h3 : T1 * (T1 - 1) * Q_step * R ≤ T2 * (T2 - 1) * Q_step * R :=
    Nat.mul_le_mul_right R (Nat.mul_le_mul_right Q_step h2)
  have h4 : T1 * Q_step ≤ T2 * Q_step := Nat.mul_le_mul_right Q_step h
  omega

/-- Single-round quadratic codimension step inequality. -/
def quadCodimStep (L_step Q_step R : Nat) (st st' : QuadIterState) : Prop :=
  st'.d2 ≤ st.d2 + Q_step ∧
  st'.d1 ≤ st.d1 + L_step + 2 * st.d2 * R

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def quadMultStep (p q : Nat) (st st' : QuadIterState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def quadAddStep (p q : Nat) (st st' : QuadIterState) : Prop :=
  (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den

/-- Original unguarded universal multiplicative step oracle from raw Part 3.
    **DEFECT:** Impossible whenever `R_min ≤ n` and `0 < p` (see `defect_quadStepOracle_refuted`). -/
def quadStepOracle (n L_step Q_step R R_min p q : Nat) : Prop :=
  ∀ st : QuadIterState,
    st.d1 + st.d2 + R_min ≤ n →
    ∃ st' : QuadIterState,
      quadCodimStep L_step Q_step R st st' ∧
      quadMultStep p q st st'

/-- Universal additive counterpart of raw Part 3's unguarded step oracle.
    **DEFECT:** Impossible whenever `R_min ≤ n` and `0 < p` (see `defect_quadAddStepOracle_refuted`). -/
def quadAddStepOracle (n L_step Q_step R R_min p q : Nat) : Prop :=
  ∀ st : QuadIterState,
    st.d1 + st.d2 + R_min ≤ n →
    ∃ st' : QuadIterState,
      quadCodimStep L_step Q_step R st st' ∧
      quadAddStep p q st st'

/-- Original trajectory builder preserved verbatim from the raw draft.
    **AUDIT WARNING (VACUITY FOR `0 < p`):** Because the budget hypothesis entails `R_min ≤ n`,
    the universal `stepOracle` premise is equivalent to `p = 0` (`defect_quadStepOracle_iff_p_eq_zero`,
    `defect_quadStepOracle_under_budget_refuted`). Thus this theorem is vacuously true for every
    positive increment `0 < p`. Use `f5_m03_finite_path_mult_corrected`,
    `f5_m03_build_trajectory_bounded_corrected`, or `f5_m03_build_trajectory_invariant_corrected`
    for non-vacuous positive-step reasoning. -/
theorem f5_m03_build_trajectory (n L_step Q_step R R_min p q : Nat)
    (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (stepOracle : ∀ st : QuadIterState,
      st.d1 + st.d2 + R_min <= n →
      ∃ st' : QuadIterState,
        st'.d2 <= st.d2 + Q_step ∧
        st'.d1 <= st.d1 + L_step + 2 * st.d2 * R ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    ∀ T,
      T * L_step + T * (T - 1) * Q_step * R + T * Q_step + R_min <= n →
      ∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s < T → (seq (s + 1)).d2 <= (seq s).d2 + Q_step) ∧
        (∀ s, s < T → (seq (s + 1)).d1 <= (seq s).d1 + L_step + 2 * (seq s).d2 * R) ∧
        (∀ s, s < T → (q + p) * (seq s).num * (seq (s + 1)).den <= q * (seq (s + 1)).num * (seq s).den)
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hbudget_prev : T * L_step + T * (T - 1) * Q_step * R + T * Q_step + R_min <= n :=
      Nat.le_trans (quadBudget_mono L_step Q_step R R_min (Nat.le_succ T)) hbudget
    match f5_m03_build_trajectory n L_step Q_step R R_min p q init h01 h02 stepOracle T hbudget_prev with
    | ⟨seq, hseq0, hq, hl, hinc⟩ =>
      have hcod := f5_m03_cumulative_codim_budget (fun s => (seq s).d1) (fun s => (seq s).d2)
        L_step Q_step R (by rw [hseq0, h01]) (by rw [hseq0, h02]) T hq hl
      have hroom : (seq T).d1 + (seq T).d2 + R_min <= n := by omega
      match stepOracle (seq T) hroom with
      | ⟨st_next, hnext2, hnext1, hnext_inc⟩ =>
        let seq' : Nat → QuadIterState := fun s => if s <= T then seq s else st_next
        refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s <= T := by omega
            have h2 : s + 1 <= T := by omega
            simp [seq', h1, h2]
            exact hq s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext2
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s <= T := by omega
            have h2 : s + 1 <= T := by omega
            simp [seq', h1, h2]
            exact hl s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext1
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s <= T := by omega
            have h2 : s + 1 <= T := by omega
            simp [seq', h1, h2]
            exact hinc s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_inc

/-- Original end-to-end multiplicative contradiction implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** Because `hbudget` implies
    `R_min ≤ n`, `stepOracle` forces `p = 0` (`defect_quadStepOracle_under_budget_refuted`).
    For `0 < p` this theorem holds only vacuously from an impossible premise; for `p = 0` its
    conclusion degenerates to `q ^ T * init.num ≤ q ^ T * init.den`, which follows immediately
    from `init.hle` without any iteration. See Part 4 for the non-vacuous corrected theorems. -/
theorem f5_m03_multiround_contradiction_mult (n L_step Q_step R R_min p q T : Nat)
    (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (hbudget : T * L_step + T * (T - 1) * Q_step * R + T * Q_step + R_min <= n)
    (stepOracle : ∀ st : QuadIterState,
      st.d1 + st.d2 + R_min <= n →
      ∃ st' : QuadIterState,
        st'.d2 <= st.d2 + Q_step ∧
        st'.d1 <= st.d1 + L_step + 2 * st.d2 * R ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  match f5_m03_build_trajectory n L_step Q_step R R_min p q init h01 h02 stepOracle T hbudget with
  | ⟨seq, hseq0, _, _, hinc⟩ =>
    have hhalt := mult_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc (seq T).hle
    rw [hseq0] at hhalt
    exact hhalt

/-! #### Formal Defect Refutations for the Raw Universal Step Oracle -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative increment step `st → st'` between `QuadIterState`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state whose density exceeds `q / (q + p)`
    (in particular, NO full-density state `num = den > 0` when `0 < p`, and also strict `< 1`
    states with `q * st.den < (q + p) * st.num`) can have any valid multiplicative successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : QuadIterState)
    (hstep : quadMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Forces `p = 0`):**
    From any full-density state (`st.num = st.den`), any multiplicative increment step forces `p = 0`. -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : QuadIterState)
    (hfull : st.num = st.den) (hstep : quadMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `QuadIterState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. In particular, no state with density strictly
    above `1 - p / q` (including density `1` when `0 < p`) can have an additive successor. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : QuadIterState)
    (hstep : quadAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT CHARACTERIZATION (Exact `OracleCases.quad_65` Equivalence):**
    Whenever `R_min ≤ n`, the universal multiplicative oracle `quadStepOracle` of raw M065
    holds if and only if `p = 0` (zero density increment). -/
theorem defect_quadStepOracle_iff_p_eq_zero (n L_step Q_step R R_min p q : Nat)
    (hroom : R_min ≤ n) :
    quadStepOracle n L_step Q_step R R_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : QuadIterState := ⟨0, 0, 1, 1, by decide, by decide⟩
    have hfit : stFull.d1 + stFull.d2 + R_min ≤ n := by simpa [stFull] using hroom
    rcases horacle stFull hfit with ⟨st', _, hmult⟩
    exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
  · intro hp st _
    refine ⟨st, ⟨by omega, by omega⟩, ?_⟩
    simp [quadMultStep, hp]

/-- **FORMAL DEFECT REFUTATION 1 (Universal Multiplicative Oracle Refuted for `0 < p`):**
    Whenever `R_min ≤ n` and `0 < p`, the universal step oracle of raw Part 3 is false. -/
theorem defect_quadStepOracle_refuted (n L_step Q_step R R_min p q : Nat)
    (hroom : R_min ≤ n) (hp : 0 < p) :
    ¬ quadStepOracle n L_step Q_step R R_min p q := by
  intro horacle
  have h0 : p = 0 := (defect_quadStepOracle_iff_p_eq_zero n L_step Q_step R R_min p q hroom).mp horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Exact Raw `stepOracle` Premise Under `hbudget` Refuted):**
    Under the exact budget hypothesis of raw `f5_m03_build_trajectory` and
    `f5_m03_multiround_contradiction_mult`, NO positive multiplicative increment (`0 < p`)
    can satisfy the raw `stepOracle` premise. -/
theorem defect_quadStepOracle_under_budget_refuted (n L_step Q_step R R_min p q T : Nat)
    (hbudget : T * L_step + T * (T - 1) * Q_step * R + T * Q_step + R_min <= n)
    (hp : 0 < p) :
    ¬ (∀ st : QuadIterState,
      st.d1 + st.d2 + R_min <= n →
      ∃ st' : QuadIterState,
        st'.d2 <= st.d2 + Q_step ∧
        st'.d1 <= st.d1 + L_step + 2 * st.d2 * R ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) := by
  intro hraw
  have hroom : R_min ≤ n := by omega
  apply defect_quadStepOracle_refuted n L_step Q_step R R_min p q hroom hp
  intro st hst
  rcases hraw st hst with ⟨st', h2, h1, hm⟩
  exact ⟨st', ⟨h2, h1⟩, hm⟩

/-- **DEFECT COMPLETENESS (The Only Satisfiable Case `p = 0` Is Trivial):**
    Together with `defect_quadStepOracle_under_budget_refuted`, this shows that raw
    `f5_m03_multiround_contradiction_mult` is vacuous for every `0 < p` and degenerates at `p = 0`
    to an unconditional consequence of `init.hle` requiring neither `stepOracle` nor `hbudget`. -/
theorem defect_p_eq_zero_conclusion_trivial (q T : Nat) (init : QuadIterState) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den := by
  simpa using Nat.mul_le_mul_left (q ^ T) init.hle

/-- **DEFECT CHARACTERIZATION (Additive Universal Oracle):**
    Whenever `R_min ≤ n`, the universal additive step oracle `quadAddStepOracle` holds
    if and only if `p = 0`. -/
theorem defect_quadAddStepOracle_iff_p_eq_zero (n L_step Q_step R R_min p q : Nat)
    (hroom : R_min ≤ n) :
    quadAddStepOracle n L_step Q_step R R_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : QuadIterState := ⟨0, 0, 1, 1, by decide, by decide⟩
    have hfit : stFull.d1 + stFull.d2 + R_min ≤ n := by simpa [stFull] using hroom
    rcases horacle stFull hfit with ⟨st', _, hadd⟩
    have hceil := defect_above_ceiling_no_add_step p q stFull st' hadd
    simp [stFull] at hceil
    omega
  · intro hp st _
    refine ⟨st, ⟨by omega, by omega⟩, ?_⟩
    simp [quadAddStep, hp]

/-- **FORMAL DEFECT REFUTATION 3 (Universal Additive Oracle Refuted for `0 < p`):** -/
theorem defect_quadAddStepOracle_refuted (n L_step Q_step R R_min p q : Nat)
    (hroom : R_min ≤ n) (hp : 0 < p) :
    ¬ quadAddStepOracle n L_step Q_step R R_min p q := by
  intro horacle
  have h0 : p = 0 :=
    (defect_quadAddStepOracle_iff_p_eq_zero n L_step Q_step R R_min p q hroom).mp horacle
  omega

/-! ### Part 4: Honestly Repaired Multi-Round Theorems (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Multi-Round Theorems (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Finite-Path Multiplicative Multi-Round Bound):**
    For any explicit `T`-step trajectory `seq : Nat → QuadIterState` starting at `(0, 0)` that
    obeys the quadratic codimension recurrences and multiplicative density increments for `s < T`,
    every round `s ≤ T` satisfies the exact polynomial codimension bounds AND the initial density
    satisfies `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`. -/
theorem f5_m03_finite_path_mult_corrected (L_step Q_step R p q T : Nat)
    (seq : Nat → QuadIterState)
    (h01 : (seq 0).d1 = 0) (h02 : (seq 0).d2 = 0)
    (hcod : ∀ s, s < T → quadCodimStep L_step Q_step R (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → quadMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T →
      (seq s).d2 ≤ s * Q_step ∧ (seq s).d1 ≤ s * L_step + s * (s - 1) * Q_step * R) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    exact f5_m03_cumulative_codim_budget (fun k => (seq k).d1) (fun k => (seq k).d2)
      L_step Q_step R h01 h02 s
      (fun k hk => (hcod k (by omega)).1)
      (fun k hk => (hcod k (by omega)).2)
  · exact mult_density_halts_bound (fun k => (seq k).num) (fun k => (seq k).den) p q T
      (fun k _ => (seq k).hpos) hmult (seq T).hle

/-- **CORRECTED THEOREM A2 (Finite-Path Additive Multi-Round Bound):**
    Additive-increment counterpart of `f5_m03_finite_path_mult_corrected`, deducing both the
    exact cumulative codimension bounds and `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den`
    together with `T * p ≤ q`. -/
theorem f5_m03_finite_path_add_corrected (L_step Q_step R p q T : Nat) (hq : 0 < q)
    (seq : Nat → QuadIterState)
    (h01 : (seq 0).d1 = 0) (h02 : (seq 0).d2 = 0)
    (hcod : ∀ s, s < T → quadCodimStep L_step Q_step R (seq s) (seq (s + 1)))
    (hadd : ∀ s, s < T → quadAddStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T →
      (seq s).d2 ≤ s * Q_step ∧ (seq s).d1 ≤ s * L_step + s * (s - 1) * Q_step * R) ∧
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hhalt := additive_density_halts_bound (fun k => (seq k).num) (fun k => (seq k).den)
    p q T hq (fun k _ => (seq k).hpos) hadd (seq T).hle
  refine ⟨?_, hhalt.1, hhalt.2⟩
  intro s hs
  exact f5_m03_cumulative_codim_budget (fun k => (seq k).d1) (fun k => (seq k).d2)
    L_step Q_step R h01 h02 s
    (fun k hk => (hcod k (by omega)).1)
    (fun k hk => (hcod k (by omega)).2)

/-! #### Repair B: Bounded-Density Universal Step Oracles & Ceiling-Hit Dichotomy -/

/-- Bounded-density multiplicative step oracle: requires a density jump by factor `(q + p) / q`
    only on states within room `st.d1 + st.d2 + R_min ≤ n` AND below the exact achievable
    density ceiling `(q + p) * st.num ≤ q * st.den`. Satisfiable for every `0 < q` and `p : Nat`. -/
def quadBoundedMultOracle (n L_step Q_step R R_min p q : Nat) : Prop :=
  ∀ st : QuadIterState,
    st.d1 + st.d2 + R_min ≤ n →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : QuadIterState,
      quadCodimStep L_step Q_step R st st' ∧
      quadMultStep p q st st'

/-- Bounded-density additive step oracle: requires an additive jump `+ p / q` only on states
    within room `st.d1 + st.d2 + R_min ≤ n` AND below the exact achievable density ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `0 < q` and `p : Nat`. -/
def quadBoundedAddOracle (n L_step Q_step R R_min p q : Nat) : Prop :=
  ∀ st : QuadIterState,
    st.d1 + st.d2 + R_min ≤ n →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : QuadIterState,
      quadCodimStep L_step Q_step R st st' ∧
      quadAddStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Multiplicative Trajectory Dichotomy):**
    Given a bounded-density multiplicative oracle and `quadBudget L_step Q_step R R_min T ≤ n`,
    starting from `init` (`d1 = d2 = 0`), EITHER:
    (1) a full `T`-step multiplicative trajectory exists (hence `(q + p) ^ T * init.num ≤ q ^ T * init.den`),
    OR
    (2) at some round `t < T`, the iteration reaches a state `seq t` within the `t`-round
        codimension budget (`(seq t).d1 + (seq t).d2 + R_min ≤ n`) whose density strictly exceeds
        the ceiling `q / (q + p)` (`q * (seq t).den < (q + p) * (seq t).num`). -/
theorem f5_m03_build_trajectory_bounded_corrected (n L_step Q_step R R_min p q : Nat)
    (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (oracle : quadBoundedMultOracle n L_step Q_step R R_min p q) :
    ∀ T,
      quadBudget L_step Q_step R R_min T ≤ n →
      (∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s < T → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → quadMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s < t → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → quadMultStep p q (seq s) (seq (s + 1))) ∧
        (seq t).d1 + (seq t).d2 + R_min ≤ n ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hbudget_prev : quadBudget L_step Q_step R R_min T ≤ n :=
      Nat.le_trans (quadBudget_mono L_step Q_step R R_min (Nat.le_succ T)) hbudget
    rcases f5_m03_build_trajectory_bounded_corrected n L_step Q_step R R_min p q
      init h01 h02 oracle T hbudget_prev with
      ⟨seq, hseq0, hcod, hmult⟩ | ⟨t, ht, seq, hseq0, hcod, hmult, hroom, hhi⟩
    · have hcum := f5_m03_cumulative_codim_budget (fun s => (seq s).d1) (fun s => (seq s).d2)
        L_step Q_step R (by rw [hseq0, h01]) (by rw [hseq0, h02]) T
        (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2)
      have hroom : (seq T).d1 + (seq T).d2 + R_min ≤ n := by
        unfold quadBudget at hbudget_prev
        omega
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_cod, hnext_mult⟩
        let seq' : Nat → QuadIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s ≤ T := by omega
            have h2 : s + 1 ≤ T := by omega
            simp [seq', h1, h2]
            exact hcod s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_cod
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s ≤ T := by omega
            have h2 : s + 1 ≤ T := by omega
            simp [seq', h1, h2]
            exact hmult s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_mult
      · have hhi : q * (seq T).den < (q + p) * (seq T).num := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hcod, hmult, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hcod, hmult, hroom, hhi⟩

/-- **CORRECTED THEOREM B2 (Bounded-Density Multiplicative High-Density Exit):**
    If `init` has density strictly exceeding `(q / (q + p)) ^ T`, i.e.,
    `q ^ T * init.den < (q + p) ^ T * init.num`, and `quadBudget L_step Q_step R R_min T ≤ n`,
    then any `quadBoundedMultOracle` MUST produce a state `seq t` at some round `t < T`
    within the `t`-round codimension budget whose density strictly exceeds `q / (q + p)`. -/
theorem f5_m03_multiround_bounded_hits_ceiling_corrected (n L_step Q_step R R_min p q T : Nat)
    (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (hbudget : quadBudget L_step Q_step R R_min T ≤ n)
    (oracle : quadBoundedMultOracle n L_step Q_step R R_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → QuadIterState,
      seq 0 = init ∧
      (∀ s, s < t → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → quadMultStep p q (seq s) (seq (s + 1))) ∧
      (seq t).d1 + (seq t).d2 + R_min ≤ n ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases f5_m03_build_trajectory_bounded_corrected n L_step Q_step R R_min p q
    init h01 h02 oracle T hbudget with ⟨seq, hseq0, _, hmult⟩ | hhit
  · exfalso
    have hhalt := mult_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hmult (seq T).hle
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-- **CORRECTED THEOREM B3 (Bounded-Density Additive Trajectory Dichotomy):**
    Additive counterpart of `f5_m03_build_trajectory_bounded_corrected`: either a full `T`-step
    additive trajectory exists, or some round `t < T` exceeds the ceiling `1 - p / q` within budget. -/
theorem f5_m03_build_trajectory_bounded_add_corrected (n L_step Q_step R R_min p q : Nat)
    (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (oracle : quadBoundedAddOracle n L_step Q_step R R_min p q) :
    ∀ T,
      quadBudget L_step Q_step R R_min T ≤ n →
      (∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s < T → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → quadAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s < t → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → quadAddStep p q (seq s) (seq (s + 1))) ∧
        (seq t).d1 + (seq t).d2 + R_min ≤ n ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hbudget_prev : quadBudget L_step Q_step R R_min T ≤ n :=
      Nat.le_trans (quadBudget_mono L_step Q_step R R_min (Nat.le_succ T)) hbudget
    rcases f5_m03_build_trajectory_bounded_add_corrected n L_step Q_step R R_min p q
      init h01 h02 oracle T hbudget_prev with
      ⟨seq, hseq0, hcod, hadd⟩ | ⟨t, ht, seq, hseq0, hcod, hadd, hroom, hhi⟩
    · have hcum := f5_m03_cumulative_codim_budget (fun s => (seq s).d1) (fun s => (seq s).d2)
        L_step Q_step R (by rw [hseq0, h01]) (by rw [hseq0, h02]) T
        (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2)
      have hroom : (seq T).d1 + (seq T).d2 + R_min ≤ n := by
        unfold quadBudget at hbudget_prev
        omega
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_cod, hnext_add⟩
        let seq' : Nat → QuadIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s ≤ T := by omega
            have h2 : s + 1 ≤ T := by omega
            simp [seq', h1, h2]
            exact hcod s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_cod
        · intro s hs
          by_cases hlt : s < T
          · have h1 : s ≤ T := by omega
            have h2 : s + 1 ≤ T := by omega
            simp [seq', h1, h2]
            exact hadd s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_add
      · have hhi : q * (seq T).den < q * (seq T).num + p * (seq T).den := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hcod, hadd, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hcod, hadd, hroom, hhi⟩

/-- **CORRECTED THEOREM B4 (Bounded-Density Additive High-Density Exit):**
    If `q * init.den < q * init.num + T * p * init.den`, `0 < q`, and `quadBudget ≤ n`,
    then any `quadBoundedAddOracle` must hit the ceiling `q * st.den < q * st.num + p * st.den`
    at some round `t < T` within the codimension budget. -/
theorem f5_m03_multiround_bounded_add_hits_ceiling_corrected (n L_step Q_step R R_min p q T : Nat)
    (hq : 0 < q) (init : QuadIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (hbudget : quadBudget L_step Q_step R R_min T ≤ n)
    (oracle : quadBoundedAddOracle n L_step Q_step R R_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → QuadIterState,
      seq 0 = init ∧
      (∀ s, s < t → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → quadAddStep p q (seq s) (seq (s + 1))) ∧
      (seq t).d1 + (seq t).d2 + R_min ≤ n ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases f5_m03_build_trajectory_bounded_add_corrected n L_step Q_step R R_min p q
    init h01 h02 oracle T hbudget with ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (additive_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den)
      p q T hq (fun s _ => (seq s).hpos) hadd (seq T).hle).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : QuadIterState → Prop`) Multi-Round Contradiction Engine -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Multiplicative Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : QuadIterState → Prop`
    (such as representing a 4-AP-free subset on a variety of codimension `(d1, d2)`) eliminates the
    full-density contradiction of the raw universal oracle while preserving multi-round trajectory
    construction whenever `P init` and `quadBudget L_step Q_step R R_min T ≤ n`. -/
theorem f5_m03_build_trajectory_invariant_corrected (n L_step Q_step R R_min p q : Nat)
    (P : QuadIterState → Prop) (init : QuadIterState)
    (hinitP : P init) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (stepOracleP : ∀ st : QuadIterState,
      P st →
      st.d1 + st.d2 + R_min ≤ n →
      ∃ st' : QuadIterState,
        P st' ∧
        quadCodimStep L_step Q_step R st st' ∧
        quadMultStep p q st st') :
    ∀ T,
      quadBudget L_step Q_step R R_min T ≤ n →
      ∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → quadMultStep p q (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hbudget_prev : quadBudget L_step Q_step R R_min T ≤ n :=
      Nat.le_trans (quadBudget_mono L_step Q_step R R_min (Nat.le_succ T)) hbudget
    rcases f5_m03_build_trajectory_invariant_corrected n L_step Q_step R R_min p q
      P init hinitP h01 h02 stepOracleP T hbudget_prev with
      ⟨seq, hseq0, hP, hcod, hmult⟩
    have hcum := f5_m03_cumulative_codim_budget (fun s => (seq s).d1) (fun s => (seq s).d2)
      L_step Q_step R (by rw [hseq0, h01]) (by rw [hseq0, h02]) T
      (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2)
    have hroom : (seq T).d1 + (seq T).d2 + R_min ≤ n := by
      unfold quadBudget at hbudget_prev
      omega
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_cod, hnext_mult⟩
    let seq' : Nat → QuadIterState := fun s => if s ≤ T then seq s else st_next
    refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
    · intro s _
      by_cases hle : s ≤ T
      · simp [seq', hle]
        exact hP s hle
      · simp [seq', hle]
        exact hnextP
    · intro s hs
      by_cases hlt : s < T
      · have h1 : s ≤ T := by omega
        have h2 : s + 1 ≤ T := by omega
        simp [seq', h1, h2]
        exact hcod s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_cod
    · intro s hs
      by_cases hlt : s < T
      · have h1 : s ≤ T := by omega
        have h2 : s + 1 ≤ T := by omega
        simp [seq', h1, h2]
        exact hmult s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_mult

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Multiplicative Contradiction Engine):**
    Drop-in non-vacuous replacement for raw `f5_m03_multiround_contradiction_mult`:
    for any invariant `P` satisfied by `init` and preserved by `stepOracleP`, every `T` fitting
    within `quadBudget L_step Q_step R R_min T ≤ n` obeys `(q + p) ^ T * init.num ≤ q ^ T * init.den`. -/
theorem f5_m03_multiround_contradiction_mult_invariant_corrected
    (n L_step Q_step R R_min p q T : Nat)
    (P : QuadIterState → Prop) (init : QuadIterState)
    (hinitP : P init) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (hbudget : quadBudget L_step Q_step R R_min T ≤ n)
    (stepOracleP : ∀ st : QuadIterState,
      P st →
      st.d1 + st.d2 + R_min ≤ n →
      ∃ st' : QuadIterState,
        P st' ∧
        quadCodimStep L_step Q_step R st st' ∧
        quadMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases f5_m03_build_trajectory_invariant_corrected n L_step Q_step R R_min p q
    P init hinitP h01 h02 stepOracleP T hbudget with ⟨seq, hseq0, _, _, hmult⟩
  have hhalt := mult_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult (seq T).hle
  rw [hseq0] at hhalt
  exact hhalt

/-- **CORRECTED THEOREM C3 (Invariant-Guarded Additive Contradiction Engine):**
    Additive-increment companion of `f5_m03_multiround_contradiction_mult_invariant_corrected`. -/
theorem f5_m03_multiround_contradiction_add_invariant_corrected
    (n L_step Q_step R R_min p q T : Nat) (hq : 0 < q)
    (P : QuadIterState → Prop) (init : QuadIterState)
    (hinitP : P init) (h01 : init.d1 = 0) (h02 : init.d2 = 0)
    (hbudget : quadBudget L_step Q_step R R_min T ≤ n)
    (stepOracleP : ∀ st : QuadIterState,
      P st →
      st.d1 + st.d2 + R_min ≤ n →
      ∃ st' : QuadIterState,
        P st' ∧
        quadCodimStep L_step Q_step R st st' ∧
        quadAddStep p q st st') :
    q * init.num + T * p * init.den ≤ q * init.den ∧ T * p ≤ q := by
  have hbuild : ∀ K, quadBudget L_step Q_step R R_min K ≤ n →
      ∃ seq : Nat → QuadIterState,
        seq 0 = init ∧
        (∀ s, s ≤ K → P (seq s)) ∧
        (∀ s, s < K → quadCodimStep L_step Q_step R (seq s) (seq (s + 1))) ∧
        (∀ s, s < K → quadAddStep p q (seq s) (seq (s + 1))) := by
    intro K
    induction K with
    | zero =>
      intro _
      exact ⟨fun _ => init, rfl, fun _ _ => hinitP,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ K ih =>
      intro hbk
      have hbp : quadBudget L_step Q_step R R_min K ≤ n :=
        Nat.le_trans (quadBudget_mono L_step Q_step R R_min (Nat.le_succ K)) hbk
      rcases ih hbp with ⟨seq, hseq0, hP, hcod, hadd⟩
      have hcum := f5_m03_cumulative_codim_budget (fun s => (seq s).d1) (fun s => (seq s).d2)
        L_step Q_step R (by rw [hseq0, h01]) (by rw [hseq0, h02]) K
        (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2)
      have hroom : (seq K).d1 + (seq K).d2 + R_min ≤ n := by
        unfold quadBudget at hbp
        omega
      rcases stepOracleP (seq K) (hP K (Nat.le_refl K)) hroom with
        ⟨st_next, hnextP, hnext_cod, hnext_add⟩
      let seq' : Nat → QuadIterState := fun s => if s ≤ K then seq s else st_next
      refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
      · intro s _
        by_cases hle : s ≤ K
        · simp [seq', hle]
          exact hP s hle
        · simp [seq', hle]
          exact hnextP
      · intro s hs
        by_cases hlt : s < K
        · have h1 : s ≤ K := by omega
          have h2 : s + 1 ≤ K := by omega
          simp [seq', h1, h2]
          exact hcod s hlt
        · have heq : s = K := by omega
          subst heq
          simp [seq', Nat.not_succ_le_self]
          exact hnext_cod
      · intro s hs
        by_cases hlt : s < K
        · have h1 : s ≤ K := by omega
          have h2 : s + 1 ≤ K := by omega
          simp [seq', h1, h2]
          exact hadd s hlt
        · have heq : s = K := by omega
          subst heq
          simp [seq', Nat.not_succ_le_self]
          exact hnext_add
  rcases hbuild T hbudget with ⟨seq, hseq0, _, _, hadd⟩
  have hhalt := additive_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den)
    p q T hq (fun s _ => (seq s).hpos) hadd (seq T).hle
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity Witnesses for All True & Corrected Theorems -/

/-- Non-vacuity witness for `additive_density_increment_progress` and `additive_density_halts_bound`
    with positive step `p = 1, q = 4, t = 3` (`1/4 → 2/4 → 3/4 → 4/4`), attaining exact equality. -/
theorem nonvacuity_additive_density_halts :
    ∃ (num den : Nat → Nat),
      0 < (4 : Nat) ∧
      (∀ s, s ≤ 3 → 0 < den s) ∧
      (∀ s, s < 3 → (4 * num s + 1 * den s) * den (s + 1) ≤ 4 * num (s + 1) * den s) ∧
      num 3 ≤ den 3 ∧
      4 * num 0 + 3 * 1 * den 0 = 4 * den 0 := by
  refine ⟨fun s => s + 1, fun _ => 4, by decide, ?_, ?_, by decide, by decide⟩
  · intro _ _
    dsimp only
    decide
  · intro s _
    dsimp only
    omega

/-- Non-vacuity witness for `mult_density_increment_progress` and `mult_density_halts_bound`
    with positive multiplicative step `p = 1, q = 1, t = 2` (`1/4 → 2/4 → 4/4`), attaining equality. -/
theorem nonvacuity_mult_density_halts :
    ∃ (num den : Nat → Nat),
      (∀ s, s ≤ 2 → 0 < den s) ∧
      (∀ s, s < 2 → (1 + 1) * num s * den (s + 1) ≤ 1 * num (s + 1) * den s) ∧
      num 2 ≤ den 2 ∧
      (1 + 1) ^ 2 * num 0 = 1 ^ 2 * den 0 := by
  let num : Nat → Nat := fun s => if s = 0 then 1 else if s = 1 then 2 else 4
  let den : Nat → Nat := fun _ => 4
  refine ⟨num, den, ?_, ?_, by dsimp only [num, den]; decide, by dsimp only [num, den]; decide⟩
  · intro _ _
    dsimp only [den]
    decide
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> dsimp only [num, den] <;> decide

/-- Non-vacuity witness for `f5_m03_finite_path_mult_corrected` and `f5_m03_finite_path_add_corrected`:
    a concrete 2-step positive-increment trajectory `(0,0,1/4) → (1,1,2/4) → (4,2,4/4)` attaining
    tight quadratic codimension growth (`L_step = Q_step = R = R_min = 1`, `n = 7`) and both
    multiplicative (`p = 1, q = 1`) and additive (`p = 1, q = 4`) density increments. -/
theorem nonvacuity_f5_m03_finite_path_corrected :
    ∃ seq : Nat → QuadIterState,
      (seq 0).d1 = 0 ∧ (seq 0).d2 = 0 ∧
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      quadBudget 1 1 1 1 2 ≤ 7 ∧
      (∀ s, s < 2 → quadCodimStep 1 1 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → quadMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → quadAddStep 1 4 (seq s) (seq (s + 1))) := by
  let s0 : QuadIterState := ⟨0, 0, 1, 4, by decide, by decide⟩
  let s1 : QuadIterState := ⟨1, 1, 2, 4, by decide, by decide⟩
  let s2 : QuadIterState := ⟨4, 2, 4, 4, by decide, by decide⟩
  let seq : Nat → QuadIterState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, quadCodimStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, quadMultStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, quadAddStep]

/-- Universal non-vacuity of `quadBoundedMultOracle`: satisfiable for ALL parameters with `0 < q`,
    including arbitrarily large positive multiplicative jumps `p > 0` (in sharp contrast to raw
    `quadStepOracle`, which is refuted for all `0 < p` whenever `R_min ≤ n`). -/
theorem nonvacuity_quadBoundedMultOracle (n L_step Q_step R R_min p q : Nat) (hq : 0 < q) :
    quadBoundedMultOracle n L_step Q_step R R_min p q := by
  intro st _ hcap
  let st' : QuadIterState :=
    ⟨st.d1, st.d2, (q + p) * st.num, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', quadCodimStep]
    exact ⟨by omega, by omega⟩
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Universal non-vacuity of `quadBoundedAddOracle`: satisfiable for ALL parameters with `0 < q`,
    including arbitrarily large positive additive jumps `p > 0`. -/
theorem nonvacuity_quadBoundedAddOracle (n L_step Q_step R R_min p q : Nat) (hq : 0 < q) :
    quadBoundedAddOracle n L_step Q_step R R_min p q := by
  intro st _ hcap
  let st' : QuadIterState :=
    ⟨st.d1, st.d2, q * st.num + p * st.den, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', quadCodimStep]
    exact ⟨by omega, by omega⟩
  · change (q * st.num + p * st.den) * (q * st.den) ≤ q * (q * st.num + p * st.den) * st.den
    have heq : (q * st.num + p * st.den) * (q * st.den) =
               q * (q * st.num + p * st.den) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for `f5_m03_multiround_bounded_hits_ceiling_corrected`
    and `f5_m03_multiround_bounded_add_hits_ceiling_corrected` with `p = 1, q = 1, T = 2, n = 7`
    and initial density `3/4 > (1/2)^2`. -/
theorem nonvacuity_f5_m03_multiround_bounded_hits_ceiling :
    ∃ init : QuadIterState,
      init.d1 = 0 ∧ init.d2 = 0 ∧
      quadBudget 1 1 1 1 2 ≤ 7 ∧
      quadBoundedMultOracle 7 1 1 1 1 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num ∧
      quadBoundedAddOracle 7 1 1 1 1 1 2 ∧
      2 * init.den < 2 * init.num + 2 * 1 * init.den := by
  let init : QuadIterState := ⟨0, 0, 3, 4, by decide, by decide⟩
  exact ⟨init, rfl, rfl, by decide,
    nonvacuity_quadBoundedMultOracle 7 1 1 1 1 1 1 (by decide), by simp [init],
    nonvacuity_quadBoundedAddOracle 7 1 1 1 1 1 2 (by decide), by simp [init]⟩

/-- Concrete non-vacuity witness for BOTH `f5_m03_multiround_contradiction_mult_invariant_corrected`
    (`p = 1, q = 1, T = 2`) and `f5_m03_multiround_contradiction_add_invariant_corrected`
    (`p = 1, q = 8, T = 2`) on `n = 7` (`L_step = Q_step = R = R_min = 1`):
    the 4-state chain `(0,0,1/8) → (1,1,2/8) → (4,2,4/8) → (9,3,8/8)` leaves the room threshold
    at the full-density endpoint (`9 + 3 + 1 = 13 > 7`), making both positive-increment `P`-oracles
    jointly satisfiable with `P init` and `quadBudget 1 1 1 1 2 ≤ 7`. -/
theorem nonvacuity_f5_m03_multiround_invariant_corrected :
    ∃ (P : QuadIterState → Prop) (init : QuadIterState),
      P init ∧ init.d1 = 0 ∧ init.d2 = 0 ∧
      quadBudget 1 1 1 1 2 ≤ 7 ∧
      (∀ st : QuadIterState, P st → st.d1 + st.d2 + 1 ≤ 7 →
        ∃ st' : QuadIterState, P st' ∧ quadCodimStep 1 1 1 st st' ∧ quadMultStep 1 1 st st') ∧
      (∀ st : QuadIterState, P st → st.d1 + st.d2 + 1 ≤ 7 →
        ∃ st' : QuadIterState, P st' ∧ quadCodimStep 1 1 1 st st' ∧ quadAddStep 1 8 st st') := by
  let s0 : QuadIterState := ⟨0, 0, 1, 8, by decide, by decide⟩
  let s1 : QuadIterState := ⟨1, 1, 2, 8, by decide, by decide⟩
  let s2 : QuadIterState := ⟨4, 2, 4, 8, by decide, by decide⟩
  let s3 : QuadIterState := ⟨9, 3, 8, 8, by decide, by decide⟩
  let P : QuadIterState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, quadCodimStep], by simp [s0, s1, quadMultStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, quadCodimStep], by simp [s1, s2, quadMultStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, quadCodimStep], by simp [s2, s3, quadMultStep]⟩
    · exfalso
      simp [s3] at hroom
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, quadCodimStep], by simp [s0, s1, quadAddStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, quadCodimStep], by simp [s1, s2, quadAddStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, quadCodimStep], by simp [s2, s3, quadAddStep]⟩
    · exfalso
      simp [s3] at hroom

end Erdos142.F5M03MultiRoundRecursion
