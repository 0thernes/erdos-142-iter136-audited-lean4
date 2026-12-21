set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M066 — Abstract Multi-Round Cubic Density-Increment Recursion & Universal-Oracle Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `F7_M04_MultiRound_CubicRecursion.lean` (Module 66, namespace `Erdos142.F7M04MultiRoundCubic`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (21 tactic/syntax errors across 5 theorems: generalized `hex` in `nat_pow_mono_exp`, `Nat.add_comm` rewrite mismatch and `omega` failure in `conditioned_cubic_rank_poly_budget`, redundant `; grind` after `simp` in the `0`-cases of `mult_density_halts` and `add_density_halts`, and `;` tactic chaining parsed inside `by omega` across all 8 branches of `f7_m04_build_cubic_trajectory`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `F_ConditionalOrInfrastructure`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies the abstract exponential cascade bound, single-atom conditioned cubic rank
polynomial budget, exponent monotonicity, and multi-round density-increment iteration engine of
Module 66:

1. **Naive Full-Factor Cascade Blowup & Conditioned Cubic Budget (Parts 1–2 — Verified Verbatim + Sharpness):**
   Unconditionally proves `naive_full_factor_cascade_exp_blowup` (together with exact sharpness
   `naive_full_factor_cascade_exp_blowup_exact` attained by `d2 t = 2 ^ t - 1`), `nat_pow_mono_base`,
   `nat_pow_mono_exp`, `conditioned_cubic_rank_poly_budget`, and `m04_tensor_exponent_propagation`
   verbatim without weakening. Also clarifies the raw docstring's "strictly lowers" phrasing by proving
   `m04_tensor_exponent_propagation_strict` under the exact strict-decrease hypotheses (`2 ≤ t * Q3 + K`,
   `1 ≤ t`, `1 ≤ C_reg`, `D1 < D2`).
2. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Step Oracles in Both Engines A2 & A1):**
   While the generic trajectory builder `f7_m04_build_cubic_trajectory` (parameterized by an arbitrary
   relation `P_inc : CubicIterState → CubicIterState → Prop`) is non-vacuously satisfiable for bounded
   relations (see `nonvacuity_f7_m04_build_cubic_trajectory`), both specialized end-to-end engines in raw
   Part 3 — `f7_m04_multiround_contradiction_mult` (Engine A2) and `f7_m04_multiround_contradiction_add`
   (Engine A1) — instantiate `P_inc` with an **unguarded** multiplicative or additive density increment
   and universally quantify `stepOracle` over **all** `st : CubicIterState` with
   `st.d1 + st.d2 + st.d3 + R_min ≤ n`.
   Because `CubicIterState` includes full-density states (`num = den > 0`, e.g. `⟨0, 0, 0, 1, 1, _, _⟩`),
   and more generally every state above the multiplicative ceiling `q * st.den < (q + p) * st.num` or
   additive ceiling `q * st.den < q * st.num + p * st.den`, no valid successor `st'` with
   `st'.num ≤ st'.den` can exist whenever `0 < p` and `R_min ≤ n`.
   * Formally characterized and refuted in `defect_above_ceiling_no_mult_step`,
     `defect_full_density_mult_forces_p_zero`, `defect_above_ceiling_no_add_step`,
     `defect_full_density_add_forces_p_zero`, `defect_cubicOracles_iff_p_eq_zero` (both universal oracles
     hold iff `p = 0` whenever `R_min ≤ n`), `defect_cubicMultOracle_refuted`,
     `defect_cubicAddOracle_refuted`, `defect_raw_mult_stepOracle_under_budget_refuted`,
     `defect_raw_add_stepOracle_under_budget_refuted`, and `defect_p_eq_zero_conclusions_trivial`.
   * Consequently, while the raw implications `f7_m04_multiround_contradiction_mult` and
     `f7_m04_multiround_contradiction_add` are preserved and proved verbatim (as logically valid
     implications), both are **vacuous for every positive density increment `0 < p`** (since `hbudget`
     entails `R_min ≤ n`, making `stepOracle` unsatisfiable) and degenerate at `p = 0` to trivial
     consequences of `init.hle` requiring neither `stepOracle` nor `hbudget`.
3. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements for BOTH Engine A2 (multiplicative)
   and Engine A1 (additive), each paired with concrete positive-step (`0 < p`, `0 < q`, `0 < T`)
   non-vacuity witnesses:
   * **Finite-path bounds** (`f7_m04_finite_path_mult_corrected`, `f7_m04_finite_path_add_corrected`):
     deduce cumulative cubic codimension bounds (including total budget `≤ cubicCodimBudget ... s`) and
     exact density halting bounds for any explicit `T`-step trajectory `seq : Nat → CubicIterState`, with
     zero universal oracle premise.
   * **Bounded-density universal oracles & ceiling-hit dichotomy** (`cubicBoundedMultOracle`,
     `cubicBoundedAddOracle`, `f7_m04_build_cubic_trajectory_bounded_mult_corrected`,
     `f7_m04_multiround_bounded_mult_hits_ceiling_corrected`,
     `f7_m04_build_cubic_trajectory_bounded_add_corrected`,
     `f7_m04_multiround_bounded_add_hits_ceiling_corrected`): guard the universal oracles by the exact
     achievable ceilings `(q + p) * st.num ≤ q * st.den` and `q * st.num + p * st.den ≤ q * st.den`
     (unconditionally satisfiable for every `0 < q` and every `p : Nat`), proving that either a full
     `T`-round run exists or some round `t < T` enters the high-density regime above the ceiling within
     the codimension budget.
   * **Invariant-guarded multi-round engines** (`f7_m04_build_cubic_trajectory_invariant_corrected`,
     `f7_m04_multiround_contradiction_mult_invariant_corrected`,
     `f7_m04_multiround_contradiction_add_invariant_corrected`): restrict the step oracle to states
     satisfying an explicit invariant `P : CubicIterState → Prop` (modeling e.g. 5-AP-free instances),
     verified jointly non-vacuous for `0 < p` via a concrete 4-state cubic chain whose full-density
     endpoint exits the room threshold `d1 + d2 + d3 + R_min ≤ n`.

This module formalizes abstract natural-number recursion, polynomial codimension bookkeeping, and
halting algebra only. It does **not** formalize `F_7^n`, 5-term arithmetic progressions, cubic rank
regularization, symmetric 3-tensor partition-vs-analytic rank inequalities, Gowers `U^4` inverse
theory, or any quasipolynomial, polylogarithmic, or asymptotic bound on `r_5(F_7^n)` or `r_k(N)`.
-/

namespace Erdos142.F7M04MultiRoundCubic

/-! ### Part 1: Formal Certification of the Naive `2^{d_3}` Full-Factor Cascade Recurrence -/

/-- **Original Theorem 1 (Exact `2^t` Exponential Blowup Recurrence):**
    Under `2 * d2 s + 1 ≤ d2 (s + 1)` for all `s`, every round `t` satisfies `2 ^ t ≤ d2 t + 1`. -/
theorem naive_full_factor_cascade_exp_blowup (d2 : Nat → Nat)
    (hstep : ∀ s, 2 * d2 s + 1 <= d2 (s + 1)) :
    ∀ t, 2 ^ t <= d2 t + 1
  | 0 => by simp
  | t + 1 => by
    have ih := naive_full_factor_cascade_exp_blowup d2 hstep t
    have hst := hstep t
    rw [Nat.pow_succ]
    omega

/-- Exact sharpness of `naive_full_factor_cascade_exp_blowup`:
    the sequence `d2 t = 2 ^ t - 1` starts at `0`, satisfies the doubling recurrence with exact
    equality at every step, and attains `2 ^ t = d2 t + 1` for every `t`. -/
theorem naive_full_factor_cascade_exp_blowup_exact :
    let d2 : Nat → Nat := fun t => 2 ^ t - 1
    d2 0 = 0 ∧
    (∀ s, 2 * d2 s + 1 = d2 (s + 1)) ∧
    (∀ t, 2 ^ t = d2 t + 1) := by
  have hpos : ∀ t, 1 ≤ 2 ^ t := fun t => Nat.one_le_pow t 2 (by decide)
  refine ⟨by decide, ?_, ?_⟩
  · intro s
    dsimp only
    have hs := hpos s
    rw [Nat.pow_succ]
    omega
  · intro t
    dsimp only
    have ht := hpos t
    omega

/-! ### Part 2: Exact Single-Atom Conditioned Cubic Rank Polynomial Budget & Exponent Monotonicity -/

/-- Base monotonicity of natural-number exponentiation. -/
theorem nat_pow_mono_base {a b : Nat} (hab : a <= b) : ∀ D, a ^ D <= b ^ D
  | 0 => by simp
  | D + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_mono_base hab D) hab

/-- Exponent monotonicity of natural-number exponentiation for base `1 ≤ a`. -/
theorem nat_pow_mono_exp {a : Nat} (ha : 1 <= a) : ∀ D1 D2, D1 <= D2 → a ^ D1 <= a ^ D2 := by
  intro D1 D2 hle
  have haux : ∀ k, a ^ D1 <= a ^ (D1 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_succ, Nat.pow_succ]
      have h1 : a ^ (D1 + r) * 1 <= a ^ (D1 + r) * a := Nat.mul_le_mul_left _ ha
      simp only [Nat.mul_one] at h1
      exact Nat.le_trans ih h1
  have hdecomp : D1 + (D2 - D1) = D2 := by omega
  rw [← hdecomp]
  exact haux (D2 - D1)

/-- **Original Theorem 2 (Exact Single-Atom Conditioned Cubic Rank Polynomial Budget):**
    Under initial zero codimensions and the decoupled `(d3, d2, d1)` recurrence where the `d2` step
    cost `Q2 + C_reg * (d3 s + K) ^ D` depends on `d3` (not `d2`), cumulative `(d3, d2, d1)` stay
    explicitly bounded by polynomials in `t`. -/
theorem conditioned_cubic_rank_poly_budget (d1 d2 d3 : Nat → Nat) (L1 Q2 Q3 C_reg K D R_q : Nat)
    (h01 : d1 0 = 0) (h02 : d2 0 = 0) (h03 : d3 0 = 0) :
    ∀ t,
      (∀ s, s < t → d3 (s + 1) <= d3 s + Q3) →
      (∀ s, s < t → d2 (s + 1) <= d2 s + Q2 + C_reg * (d3 s + K) ^ D) →
      (∀ s, s < t → d1 (s + 1) <= d1 s + L1 + 2 * d2 s * R_q) →
      d3 t <= t * Q3 ∧
      d2 t <= t * (Q2 + C_reg * (t * Q3 + K) ^ D) ∧
      d1 t <= t * L1 + t * (t - 1) * (Q2 + C_reg * (t * Q3 + K) ^ D) * R_q
  | 0, _, _, _ => by simp [h01, h02, h03]
  | t + 1, h3, h2, h1 => by
    have ⟨ih3, ih2, ih1⟩ := conditioned_cubic_rank_poly_budget d1 d2 d3 L1 Q2 Q3 C_reg K D R_q h01 h02 h03 t
      (fun s hs => h3 s (by omega)) (fun s hs => h2 s (by omega)) (fun s hs => h1 s (by omega))
    have hs3 := h3 t (Nat.lt_succ_self t)
    have hs2 := h2 t (Nat.lt_succ_self t)
    have hs1 := h1 t (Nat.lt_succ_self t)
    have hd3_next : d3 (t + 1) <= (t + 1) * Q3 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow_mono : (t * Q3 + K) ^ D <= ((t + 1) * Q3 + K) ^ D := by
      apply nat_pow_mono_base
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow_d3 : (d3 t + K) ^ D <= ((t + 1) * Q3 + K) ^ D :=
      Nat.le_trans (nat_pow_mono_base (by omega : d3 t + K <= t * Q3 + K) D) hpow_mono
    have hstep_Q : Q2 + C_reg * (t * Q3 + K) ^ D <= Q2 + C_reg * ((t + 1) * Q3 + K) ^ D := by
      have := Nat.mul_le_mul_left C_reg hpow_mono
      omega
    have hd2_next : d2 (t + 1) <= (t + 1) * (Q2 + C_reg * ((t + 1) * Q3 + K) ^ D) := by
      have hih_up : d2 t <= t * (Q2 + C_reg * ((t + 1) * Q3 + K) ^ D) :=
        Nat.le_trans ih2 (Nat.mul_le_mul_left t hstep_Q)
      have hcr : C_reg * (d3 t + K) ^ D <= C_reg * ((t + 1) * Q3 + K) ^ D :=
        Nat.mul_le_mul_left C_reg hpow_d3
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hd1_next : d1 (t + 1) <= (t + 1) * L1 + (t + 1) * t * (Q2 + C_reg * ((t + 1) * Q3 + K) ^ D) * R_q := by
      let B := Q2 + C_reg * ((t + 1) * Q3 + K) ^ D
      have hih1_up : d1 t <= t * L1 + t * (t - 1) * B * R_q :=
        Nat.le_trans ih1 (Nat.add_le_add_left (Nat.mul_le_mul_right R_q (Nat.mul_le_mul_left (t * (t - 1)) hstep_Q)) _)
      have hih2_up : d2 t <= t * B := Nat.le_trans ih2 (Nat.mul_le_mul_left t hstep_Q)
      have h2d : 2 * d2 t * R_q <= 2 * (t * B) * R_q :=
        Nat.mul_le_mul_right R_q (Nat.mul_le_mul_left 2 hih2_up)
      have htri : t * (t - 1) + 2 * t = (t + 1) * t := by
        cases t with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          grind
      have hsum : (t * L1 + t * (t - 1) * B * R_q) + L1 + 2 * (t * B) * R_q =
                  (t + 1) * L1 + (t + 1) * t * B * R_q := by
        have hr : t * (t - 1) * B * R_q + 2 * (t * B) * R_q = (t * (t - 1) + 2 * t) * B * R_q := by grind
        have hre : (t * L1 + t * (t - 1) * B * R_q) + L1 + 2 * (t * B) * R_q =
                   (t * L1 + L1) + (t * (t - 1) * B * R_q + 2 * (t * B) * R_q) := by omega
        have hl1 : t * L1 + L1 = (t + 1) * L1 := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hre, hl1, hr, htri]
      have hgoalB : d1 (t + 1) <= (t + 1) * L1 + (t + 1) * t * B * R_q := by omega
      exact hgoalB
    exact ⟨hd3_next, hd2_next, by simp only [Nat.add_sub_cancel]; exact hd1_next⟩

/-- **Original Theorem 3 (Exponent Monotonicity of the Cumulative Cubic Codimension Budget):**
    Lowering the exponent `D1 ≤ D2` weakly lowers (`≤`) the cumulative codimension budget
    whenever `1 ≤ t * Q3 + K`. (For strict inequality `<`, see `m04_tensor_exponent_propagation_strict`.) -/
theorem m04_tensor_exponent_propagation (t L1 Q2 Q3 C_reg K R_q D1 D2 : Nat)
    (hbase : 1 <= t * Q3 + K) (hD : D1 <= D2) :
    let tot := fun D => t * Q3 + t * (Q2 + C_reg * (t * Q3 + K) ^ D) + (t * L1 + t * (t - 1) * (Q2 + C_reg * (t * Q3 + K) ^ D) * R_q)
    tot D1 <= tot D2 := by
  dsimp only
  have hp := nat_pow_mono_exp hbase D1 D2 hD
  have hB : Q2 + C_reg * (t * Q3 + K) ^ D1 <= Q2 + C_reg * (t * Q3 + K) ^ D2 := by
    have := Nat.mul_le_mul_left C_reg hp
    omega
  have h1 := Nat.mul_le_mul_left t hB
  have h2 := Nat.mul_le_mul_right R_q (Nat.mul_le_mul_left (t * (t - 1)) hB)
  omega

/-- Strict exponent monotonicity companion to `m04_tensor_exponent_propagation`:
    when `2 ≤ t * Q3 + K`, `1 ≤ t`, `1 ≤ C_reg`, and `D1 < D2`, tightening the exponent strictly
    lowers (`<`) the cumulative codimension budget. -/
theorem m04_tensor_exponent_propagation_strict (t L1 Q2 Q3 C_reg K R_q D1 D2 : Nat)
    (hbase : 2 ≤ t * Q3 + K) (ht : 1 ≤ t) (hC : 1 ≤ C_reg) (hD : D1 < D2) :
    let tot := fun D => t * Q3 + t * (Q2 + C_reg * (t * Q3 + K) ^ D) + (t * L1 + t * (t - 1) * (Q2 + C_reg * (t * Q3 + K) ^ D) * R_q)
    tot D1 < tot D2 := by
  dsimp only
  let base := t * Q3 + K
  have hbase1 : 1 ≤ base := by omega
  have hpow1 : 1 ≤ base ^ D1 := Nat.one_le_pow D1 base hbase1
  have hstep : base ^ D1 < base ^ (D1 + 1) := by
    rw [Nat.pow_succ]
    have hmul : base ^ D1 * 2 ≤ base ^ D1 * base := Nat.mul_le_mul_left _ hbase
    omega
  have hup : base ^ (D1 + 1) ≤ base ^ D2 := nat_pow_mono_exp hbase1 (D1 + 1) D2 (by omega)
  have hpow_lt : base ^ D1 < base ^ D2 := Nat.lt_of_lt_of_le hstep hup
  have hC_lt : C_reg * base ^ D1 < C_reg * base ^ D2 := Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
  have hB_lt : Q2 + C_reg * base ^ D1 < Q2 + C_reg * base ^ D2 := by omega
  have h1 : t * (Q2 + C_reg * base ^ D1) < t * (Q2 + C_reg * base ^ D2) :=
    Nat.mul_lt_mul_of_pos_left hB_lt (by omega)
  have h2 : t * (t - 1) * (Q2 + C_reg * base ^ D1) * R_q ≤
            t * (t - 1) * (Q2 + C_reg * base ^ D2) * R_q :=
    Nat.mul_le_mul_right R_q (Nat.mul_le_mul_left (t * (t - 1)) (Nat.le_of_lt hB_lt))
  dsimp only [base] at h1 h2
  omega

/-! ### Part 3: Original Multi-Round Cubic Engine Statements (Preserved Verbatim) & Formal Defect Refutation -/

/-- State of an abstract multi-round cubic density-increment iteration at round `t`. -/
structure CubicIterState where
  d1  : Nat
  d2  : Nat
  d3  : Nat
  num : Nat
  den : Nat
  hpos : 0 < den
  hle  : num <= den

/-- Cumulative cubic codimension budget after `T` rounds. -/
def cubicCodimBudget (L1 Q2 Q3 C_reg K D R_q T : Nat) : Nat :=
  let B := Q2 + C_reg * (T * Q3 + K) ^ D
  T * Q3 + T * B + (T * L1 + T * (T - 1) * B * R_q)

/-- Single-round cubic codimension step inequality. -/
def cubicCodimStep (L1 Q2 Q3 C_reg K D R_q : Nat) (st st' : CubicIterState) : Prop :=
  st'.d3 ≤ st.d3 + Q3 ∧
  st'.d2 ≤ st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
  st'.d1 ≤ st.d1 + L1 + 2 * st.d2 * R_q

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def cubicMultStep (p q : Nat) (st st' : CubicIterState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def cubicAddStep (p q : Nat) (st st' : CubicIterState) : Prop :=
  (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den

/-- Generic universal cubic step oracle parameterized by a transition relation `P_inc`. -/
def cubicStepOracle (n L1 Q2 Q3 C_reg K D R_q R_min : Nat)
    (P_inc : CubicIterState → CubicIterState → Prop) : Prop :=
  ∀ st : CubicIterState,
    st.d1 + st.d2 + st.d3 + R_min ≤ n →
    ∃ st' : CubicIterState,
      cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
      P_inc st st'

/-- Original unguarded universal multiplicative step oracle from raw Engine A2.
    **DEFECT:** Impossible whenever `R_min ≤ n` and `0 < p` (see `defect_cubicMultOracle_refuted`). -/
def cubicMultOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) : Prop :=
  cubicStepOracle n L1 Q2 Q3 C_reg K D R_q R_min (cubicMultStep p q)

/-- Original unguarded universal additive step oracle from raw Engine A1.
    **DEFECT:** Impossible whenever `R_min ≤ n` and `0 < p` (see `defect_cubicAddOracle_refuted`). -/
def cubicAddOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) : Prop :=
  cubicStepOracle n L1 Q2 Q3 C_reg K D R_q R_min (cubicAddStep p q)

/-- Step monotonicity of `cubicCodimBudget` in the round count `T`. -/
theorem cubicCodimBudget_mono_T (L1 Q2 Q3 C_reg K D R_q T : Nat) :
    cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T <= cubicCodimBudget L1 Q2 Q3 C_reg K D R_q (T + 1) := by
  unfold cubicCodimBudget
  dsimp only
  have hp : (T * Q3 + K) ^ D <= ((T + 1) * Q3 + K) ^ D := by
    apply nat_pow_mono_base
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hB : Q2 + C_reg * (T * Q3 + K) ^ D <= Q2 + C_reg * ((T + 1) * Q3 + K) ^ D := by
    have := Nat.mul_le_mul_left C_reg hp
    omega
  have m1 : T * Q3 <= (T + 1) * Q3 := Nat.mul_le_mul_right Q3 (Nat.le_succ T)
  have m2 : T * (Q2 + C_reg * (T * Q3 + K) ^ D) <= (T + 1) * (Q2 + C_reg * ((T + 1) * Q3 + K) ^ D) :=
    Nat.mul_le_mul (Nat.le_succ T) hB
  have m3 : T * L1 <= (T + 1) * L1 := Nat.mul_le_mul_right L1 (Nat.le_succ T)
  have mt : T * (T - 1) <= (T + 1) * T := by
    cases T with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have m4 : T * (T - 1) * (Q2 + C_reg * (T * Q3 + K) ^ D) * R_q <=
            (T + 1) * T * (Q2 + C_reg * ((T + 1) * Q3 + K) ^ D) * R_q :=
    Nat.mul_le_mul_right R_q (Nat.mul_le_mul mt hB)
  simp only [Nat.add_sub_cancel]
  omega

/-- General monotonicity of `cubicCodimBudget` for arbitrary `T1 ≤ T2`. -/
theorem cubicCodimBudget_mono (L1 Q2 Q3 C_reg K D R_q : Nat) {T1 T2 : Nat} (h : T1 ≤ T2) :
    cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T1 ≤ cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T2 := by
  have haux : ∀ k, cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T1 ≤
                   cubicCodimBudget L1 Q2 Q3 C_reg K D R_q (T1 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_succ]
      exact Nat.le_trans ih (cubicCodimBudget_mono_T L1 Q2 Q3 C_reg K D R_q (T1 + r))
  have hdecomp : T1 + (T2 - T1) = T2 := by omega
  rw [← hdecomp]
  exact haux (T2 - T1)

/-- Exact Rational-Free Multiplicative Density Progress (preserved verbatim from raw M066). -/
theorem mult_density_halts (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := mult_density_halts num den p q t (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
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

/-- Multiplicative-jump halting bound corollary when `num t ≤ den t`. -/
theorem mult_density_halts_bound (num den : Nat → Nat) (p q t : Nat)
    (hpos : ∀ s, s ≤ t → 0 < den s)
    (hstep : ∀ s, s < t → (q + p) * num s * den (s + 1) ≤ q * num (s + 1) * den s)
    (hle : num t ≤ den t) :
    (q + p) ^ t * num 0 ≤ q ^ t * den 0 := by
  have hprog := mult_density_halts num den p q t hpos hstep
  have hdt : 0 < den t := hpos t (Nat.le_refl t)
  have htop : q ^ t * num t * den 0 ≤ (q ^ t * den 0) * den t := by
    have h1 := Nat.mul_le_mul_right (den 0) (Nat.mul_le_mul_left (q ^ t) hle)
    have hr : q ^ t * den t * den 0 = (q ^ t * den 0) * den t := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) hdt

/-- Exact Rational-Free Additive Density Progress (preserved verbatim from raw M066). -/
theorem add_density_halts (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q * num s + p * den s) * den (s + 1) <= q * num (s + 1) * den s) →
      (q * num 0 + t * p * den 0) * den t <= q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := add_density_halts num den p q t (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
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

/-- Additive-jump halting bound corollary when `num t ≤ den t`. -/
theorem add_density_halts_bound (num den : Nat → Nat) (p q t : Nat)
    (hpos : ∀ s, s ≤ t → 0 < den s)
    (hstep : ∀ s, s < t → (q * num s + p * den s) * den (s + 1) ≤ q * num (s + 1) * den s)
    (hle : num t ≤ den t) :
    q * num 0 + t * p * den 0 ≤ q * den 0 ∧ t * p ≤ q := by
  have hprog := add_density_halts num den p q t hpos hstep
  have hdt : 0 < den t := hpos t (Nat.le_refl t)
  have hd0 : 0 < den 0 := hpos 0 (Nat.zero_le t)
  have htop : q * num t * den 0 ≤ (q * den 0) * den t := by
    have h1 := Nat.mul_le_mul_right (den 0) (Nat.mul_le_mul_left q hle)
    have hr : q * den t * den 0 = (q * den 0) * den t := by grind
    rw [hr] at h1
    exact h1
  have h1 : q * num 0 + t * p * den 0 ≤ q * den 0 :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) hdt
  have h2 : (t * p) * den 0 ≤ q * den 0 := by omega
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 hd0⟩

/-- Original generic cubic trajectory builder preserved verbatim from raw Part 3.
    Because `P_inc` is arbitrary, this builder IS non-vacuously satisfiable for bounded transition
    relations (see `nonvacuity_f7_m04_build_cubic_trajectory`); however, instantiating `P_inc`
    with an unguarded positive multiplicative or additive density increment makes `stepOracle`
    unsatisfiable whenever `R_min ≤ n` (see `defect_cubicOracles_iff_p_eq_zero`). -/
theorem f7_m04_build_cubic_trajectory (n L1 Q2 Q3 C_reg K D R_q R_min : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (P_inc : CubicIterState → CubicIterState → Prop)
    (stepOracle : ∀ st : CubicIterState,
      st.d1 + st.d2 + st.d3 + R_min <= n →
      ∃ st' : CubicIterState,
        st'.d3 <= st.d3 + Q3 ∧
        st'.d2 <= st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
        st'.d1 <= st.d1 + L1 + 2 * st.d2 * R_q ∧
        P_inc st st') :
    ∀ T, cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n →
      ∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s < T → (seq (s + 1)).d3 <= (seq s).d3 + Q3) ∧
        (∀ s, s < T → (seq (s + 1)).d2 <= (seq s).d2 + Q2 + C_reg * ((seq s).d3 + K) ^ D) ∧
        (∀ s, s < T → (seq (s + 1)).d1 <= (seq s).d1 + L1 + 2 * (seq s).d2 * R_q) ∧
        (∀ s, s < T → P_inc (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hprev : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n :=
      Nat.le_trans (Nat.add_le_add_right (cubicCodimBudget_mono_T L1 Q2 Q3 C_reg K D R_q T) R_min) hbudget
    match f7_m04_build_cubic_trajectory n L1 Q2 Q3 C_reg K D R_q R_min init h01 h02 h03 P_inc stepOracle T hprev with
    | ⟨seq, hseq0, h3, h2, h1, hinc⟩ =>
      have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
        (fun s => (seq s).d1) (fun s => (seq s).d2) (fun s => (seq s).d3) L1 Q2 Q3 C_reg K D R_q
        (by rw [hseq0, h01]) (by rw [hseq0, h02]) (by rw [hseq0, h03]) T h3 h2 h1
      have hroom : (seq T).d1 + (seq T).d2 + (seq T).d3 + R_min <= n := by
        unfold cubicCodimBudget at hprev
        dsimp only at hprev
        omega
      match stepOracle (seq T) hroom with
      | ⟨st_next, hn3, hn2, hn1, hninc⟩ =>
        let seq' : Nat → CubicIterState := fun s => if s <= T then seq s else st_next
        refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact h3 s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hn3
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact h2 s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hn2
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact h1 s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hn1
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact hinc s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hninc

/-- Original Engine A2 (multiplicative multi-round implication) preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** Because `hbudget` entails
    `R_min ≤ n`, the universal `stepOracle` premise forces `p = 0`
    (`defect_raw_mult_stepOracle_under_budget_refuted`). For every `0 < p` this theorem holds only
    vacuously from an impossible premise; for `p = 0` its conclusion degenerates to
    `q ^ T * init.num ≤ q ^ T * init.den` (`defect_p_eq_zero_conclusions_trivial`). See Part 4 for
    the non-vacuous corrected theorems. -/
theorem f7_m04_multiround_contradiction_mult (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n)
    (stepOracle : ∀ st : CubicIterState,
      st.d1 + st.d2 + st.d3 + R_min <= n →
      ∃ st' : CubicIterState,
        st'.d3 <= st.d3 + Q3 ∧ st'.d2 <= st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
        st'.d1 <= st.d1 + L1 + 2 * st.d2 * R_q ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  match f7_m04_build_cubic_trajectory n L1 Q2 Q3 C_reg K D R_q R_min init h01 h02 h03
      (fun st st' => (q + p) * st.num * st'.den <= q * st'.num * st.den) stepOracle T hbudget with
  | ⟨seq, hseq0, _, _, _, hinc⟩ =>
    have hprog := mult_density_halts (fun s => (seq s).num) (fun s => (seq s).den) p q T (fun s _ => (seq s).hpos) hinc
    have htop : q ^ T * (seq T).num * (seq 0).den <= (q ^ T * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
      have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-- Original Engine A1 (additive multi-round implication) preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** Because `hbudget` entails
    `R_min ≤ n`, the universal `stepOracle` premise forces `p = 0`
    (`defect_raw_add_stepOracle_under_budget_refuted`). For every `0 < p` this theorem holds only
    vacuously from an impossible premise; for `p = 0` its conclusion degenerates to
    `q * init.num ≤ q * init.den` (`defect_p_eq_zero_conclusions_trivial`). See Part 4 for the
    non-vacuous corrected theorems. -/
theorem f7_m04_multiround_contradiction_add (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n)
    (stepOracle : ∀ st : CubicIterState,
      st.d1 + st.d2 + st.d3 + R_min <= n →
      ∃ st' : CubicIterState,
        st'.d3 <= st.d3 + Q3 ∧ st'.d2 <= st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
        st'.d1 <= st.d1 + L1 + 2 * st.d2 * R_q ∧
        (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den) :
    q * init.num + T * p * init.den <= q * init.den := by
  match f7_m04_build_cubic_trajectory n L1 Q2 Q3 C_reg K D R_q R_min init h01 h02 h03
      (fun st st' => (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den) stepOracle T hbudget with
  | ⟨seq, hseq0, _, _, _, hinc⟩ =>
    have hprog := add_density_halts (fun s => (seq s).num) (fun s => (seq s).den) p q T (fun s _ => (seq s).hpos) hinc
    have htop : q * (seq T).num * (seq 0).den <= (q * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
      have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-! #### Formal Defect Refutations for Both Raw Universal Step Oracles (Engines A2 & A1) -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative increment step `st → st'` between `CubicIterState`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state with density strictly exceeding
    `q / (q + p)` (in particular, NO full-density state `num = den > 0` when `0 < p`) can have
    a valid multiplicative successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : CubicIterState)
    (hstep : cubicMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Multiplicative Step Forces `p = 0`):**
    From any full-density state (`st.num = st.den`), any multiplicative increment step forces `p = 0`. -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : CubicIterState)
    (hfull : st.num = st.den) (hstep : cubicMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `CubicIterState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. Equivalently, NO state with density strictly exceeding
    `1 - p / q` (in particular, NO full-density state `num = den > 0` when `0 < p`) can have a
    valid additive successor. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : CubicIterState)
    (hstep : cubicAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 4 (Full-Density Additive Step Forces `p = 0`):**
    From any full-density state (`st.num = st.den`), any additive increment step forces `p = 0`. -/
theorem defect_full_density_add_forces_p_zero (p q : Nat) (st st' : CubicIterState)
    (hfull : st.num = st.den) (hstep : cubicAddStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_add_step p q st st' hstep
  rw [hfull] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT CHARACTERIZATION (Exact `OracleCases.cubic_66` Equivalence for Both Engines):**
    Whenever `R_min ≤ n`, BOTH raw universal step oracles — multiplicative (`cubicMultOracle`) and
    additive (`cubicAddOracle`) — hold if and only if `p = 0` (zero density increment). -/
theorem defect_cubicOracles_iff_p_eq_zero (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat)
    (hroom : R_min ≤ n) :
    (cubicMultOracle n L1 Q2 Q3 C_reg K D R_q R_min p q ↔ p = 0) ∧
    (cubicAddOracle n L1 Q2 Q3 C_reg K D R_q R_min p q ↔ p = 0) := by
  let stFull : CubicIterState := ⟨0, 0, 0, 1, 1, by decide, by decide⟩
  have hfit : stFull.d1 + stFull.d2 + stFull.d3 + R_min ≤ n := by simpa [stFull] using hroom
  constructor
  · constructor
    · intro horacle
      rcases horacle stFull hfit with ⟨st', _, hmult⟩
      exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
    · intro hp st _
      refine ⟨st, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp [cubicMultStep, hp]
  · constructor
    · intro horacle
      rcases horacle stFull hfit with ⟨st', _, hadd⟩
      exact defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
    · intro hp st _
      refine ⟨st, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp [cubicAddStep, hp]

/-- **FORMAL DEFECT REFUTATION 1 (Universal Multiplicative Oracle Refuted for `0 < p`):**
    Whenever `R_min ≤ n` and `0 < p`, `cubicMultOracle` is false. -/
theorem defect_cubicMultOracle_refuted (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat)
    (hroom : R_min ≤ n) (hp : 0 < p) :
    ¬ cubicMultOracle n L1 Q2 Q3 C_reg K D R_q R_min p q := by
  intro horacle
  have h0 : p = 0 :=
    (defect_cubicOracles_iff_p_eq_zero n L1 Q2 Q3 C_reg K D R_q R_min p q hroom).1.mp horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Universal Additive Oracle Refuted for `0 < p`):**
    Whenever `R_min ≤ n` and `0 < p`, `cubicAddOracle` is false. -/
theorem defect_cubicAddOracle_refuted (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat)
    (hroom : R_min ≤ n) (hp : 0 < p) :
    ¬ cubicAddOracle n L1 Q2 Q3 C_reg K D R_q R_min p q := by
  intro horacle
  have h0 : p = 0 :=
    (defect_cubicOracles_iff_p_eq_zero n L1 Q2 Q3 C_reg K D R_q R_min p q hroom).2.mp horacle
  omega

/-- **FORMAL DEFECT REFUTATION 3 (Exact Raw Engine A2 Premise Under `hbudget` Refuted):**
    Under the exact budget hypothesis of raw `f7_m04_multiround_contradiction_mult`, NO positive
    multiplicative increment (`0 < p`) can satisfy its raw `stepOracle` premise. -/
theorem defect_raw_mult_stepOracle_under_budget_refuted
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n)
    (hp : 0 < p) :
    ¬ (∀ st : CubicIterState,
      st.d1 + st.d2 + st.d3 + R_min <= n →
      ∃ st' : CubicIterState,
        st'.d3 <= st.d3 + Q3 ∧ st'.d2 <= st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
        st'.d1 <= st.d1 + L1 + 2 * st.d2 * R_q ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) := by
  intro hraw
  have hroom : R_min ≤ n := by omega
  apply defect_cubicMultOracle_refuted n L1 Q2 Q3 C_reg K D R_q R_min p q hroom hp
  intro st hst
  rcases hraw st hst with ⟨st', h3, h2, h1, hm⟩
  exact ⟨st', ⟨h3, h2, h1⟩, hm⟩

/-- **FORMAL DEFECT REFUTATION 4 (Exact Raw Engine A1 Premise Under `hbudget` Refuted):**
    Under the exact budget hypothesis of raw `f7_m04_multiround_contradiction_add`, NO positive
    additive increment (`0 < p`) can satisfy its raw `stepOracle` premise. -/
theorem defect_raw_add_stepOracle_under_budget_refuted
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min <= n)
    (hp : 0 < p) :
    ¬ (∀ st : CubicIterState,
      st.d1 + st.d2 + st.d3 + R_min <= n →
      ∃ st' : CubicIterState,
        st'.d3 <= st.d3 + Q3 ∧ st'.d2 <= st.d2 + Q2 + C_reg * (st.d3 + K) ^ D ∧
        st'.d1 <= st.d1 + L1 + 2 * st.d2 * R_q ∧
        (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den) := by
  intro hraw
  have hroom : R_min ≤ n := by omega
  apply defect_cubicAddOracle_refuted n L1 Q2 Q3 C_reg K D R_q R_min p q hroom hp
  intro st hst
  rcases hraw st hst with ⟨st', h3, h2, h1, ha⟩
  exact ⟨st', ⟨h3, h2, h1⟩, ha⟩

/-- **DEFECT COMPLETENESS (The Only Satisfiable Case `p = 0` Is Trivial for Both Engines):**
    Together with `defect_raw_mult_stepOracle_under_budget_refuted` and
    `defect_raw_add_stepOracle_under_budget_refuted`, this proves that BOTH raw Part 3 engines
    are vacuous for every `0 < p` and degenerate at `p = 0` to unconditional consequences of
    `init.hle` requiring neither `stepOracle` nor `hbudget`. -/
theorem defect_p_eq_zero_conclusions_trivial (q T : Nat) (init : CubicIterState) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den ∧
    q * init.num + T * 0 * init.den ≤ q * init.den := by
  constructor
  · simpa using Nat.mul_le_mul_left (q ^ T) init.hle
  · simpa using Nat.mul_le_mul_left q init.hle

/-! ### Part 4: Honestly Repaired Multi-Round Cubic Engines (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Multi-Round Theorems (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Finite-Path Multiplicative Multi-Round Cubic Bound):**
    For any explicit `T`-step trajectory `seq : Nat → CubicIterState` starting at `(0, 0, 0)` that
    obeys the cubic codimension recurrences and multiplicative density increments for `s < T`,
    every round `s ≤ T` satisfies the exact polynomial codimension bounds (and total codimension
    `≤ cubicCodimBudget ... s`) AND `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`. -/
theorem f7_m04_finite_path_mult_corrected (L1 Q2 Q3 C_reg K D R_q p q T : Nat)
    (seq : Nat → CubicIterState)
    (h01 : (seq 0).d1 = 0) (h02 : (seq 0).d2 = 0) (h03 : (seq 0).d3 = 0)
    (hcod : ∀ s, s < T → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → cubicMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T →
      (seq s).d3 ≤ s * Q3 ∧
      (seq s).d2 ≤ s * (Q2 + C_reg * (s * Q3 + K) ^ D) ∧
      (seq s).d1 ≤ s * L1 + s * (s - 1) * (Q2 + C_reg * (s * Q3 + K) ^ D) * R_q ∧
      (seq s).d1 + (seq s).d2 + (seq s).d3 ≤ cubicCodimBudget L1 Q2 Q3 C_reg K D R_q s) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
      (fun k => (seq k).d1) (fun k => (seq k).d2) (fun k => (seq k).d3) L1 Q2 Q3 C_reg K D R_q
      h01 h02 h03 s
      (fun k hk => (hcod k (by omega)).1)
      (fun k hk => (hcod k (by omega)).2.1)
      (fun k hk => (hcod k (by omega)).2.2)
    refine ⟨hd3, hd2, hd1, ?_⟩
    unfold cubicCodimBudget
    dsimp only
    omega
  · exact mult_density_halts_bound (fun k => (seq k).num) (fun k => (seq k).den) p q T
      (fun k _ => (seq k).hpos) hmult (seq T).hle

/-- **CORRECTED THEOREM A2 (Finite-Path Additive Multi-Round Cubic Bound):**
    Additive-increment counterpart of `f7_m04_finite_path_mult_corrected`, deducing all cumulative
    cubic codimension bounds for `s ≤ T` AND `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den`
    together with `T * p ≤ q`. -/
theorem f7_m04_finite_path_add_corrected (L1 Q2 Q3 C_reg K D R_q p q T : Nat)
    (seq : Nat → CubicIterState)
    (h01 : (seq 0).d1 = 0) (h02 : (seq 0).d2 = 0) (h03 : (seq 0).d3 = 0)
    (hcod : ∀ s, s < T → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1)))
    (hadd : ∀ s, s < T → cubicAddStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T →
      (seq s).d3 ≤ s * Q3 ∧
      (seq s).d2 ≤ s * (Q2 + C_reg * (s * Q3 + K) ^ D) ∧
      (seq s).d1 ≤ s * L1 + s * (s - 1) * (Q2 + C_reg * (s * Q3 + K) ^ D) * R_q ∧
      (seq s).d1 + (seq s).d2 + (seq s).d3 ≤ cubicCodimBudget L1 Q2 Q3 C_reg K D R_q s) ∧
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hhalt := add_density_halts_bound (fun k => (seq k).num) (fun k => (seq k).den)
    p q T (fun k _ => (seq k).hpos) hadd (seq T).hle
  refine ⟨?_, hhalt.1, hhalt.2⟩
  intro s hs
  have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
    (fun k => (seq k).d1) (fun k => (seq k).d2) (fun k => (seq k).d3) L1 Q2 Q3 C_reg K D R_q
    h01 h02 h03 s
    (fun k hk => (hcod k (by omega)).1)
    (fun k hk => (hcod k (by omega)).2.1)
    (fun k hk => (hcod k (by omega)).2.2)
  refine ⟨hd3, hd2, hd1, ?_⟩
  unfold cubicCodimBudget
  dsimp only
  omega

/-! #### Repair B: Bounded-Density Universal Step Oracles & Ceiling-Hit Dichotomy -/

/-- Bounded-density multiplicative cubic oracle: requires a density jump by factor `(q + p) / q`
    only on states within room `st.d1 + st.d2 + st.d3 + R_min ≤ n` AND below the exact achievable
    density ceiling `(q + p) * st.num ≤ q * st.den`. Satisfiable for every `0 < q` and `p : Nat`. -/
def cubicBoundedMultOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) : Prop :=
  ∀ st : CubicIterState,
    st.d1 + st.d2 + st.d3 + R_min ≤ n →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : CubicIterState,
      cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
      cubicMultStep p q st st'

/-- Bounded-density additive cubic oracle: requires an additive jump `+ p / q` only on states
    within room `st.d1 + st.d2 + st.d3 + R_min ≤ n` AND below the exact achievable density ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `0 < q` and `p : Nat`. -/
def cubicBoundedAddOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) : Prop :=
  ∀ st : CubicIterState,
    st.d1 + st.d2 + st.d3 + R_min ≤ n →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : CubicIterState,
      cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
      cubicAddStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Multiplicative Trajectory Dichotomy):**
    Given a `cubicBoundedMultOracle` and `cubicCodimBudget ... T + R_min ≤ n`, starting from `init`
    (`d1 = d2 = d3 = 0`), EITHER a full `T`-step multiplicative cubic trajectory exists, OR at some
    round `t < T` the iteration reaches a state within budget whose density strictly exceeds the
    multiplicative ceiling `q / (q + p)`. -/
theorem f7_m04_build_cubic_trajectory_bounded_mult_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (oracle : cubicBoundedMultOracle n L1 Q2 Q3 C_reg K D R_q R_min p q) :
    ∀ T,
      cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n →
      (∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s < T → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → cubicMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s < t → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → cubicMultStep p q (seq s) (seq (s + 1))) ∧
        (seq t).d1 + (seq t).d2 + (seq t).d3 + R_min ≤ n ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hprev : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n :=
      Nat.le_trans (Nat.add_le_add_right (cubicCodimBudget_mono_T L1 Q2 Q3 C_reg K D R_q T) R_min) hbudget
    rcases f7_m04_build_cubic_trajectory_bounded_mult_corrected
      n L1 Q2 Q3 C_reg K D R_q R_min p q init h01 h02 h03 oracle T hprev with
      ⟨seq, hseq0, hcod, hmult⟩ | ⟨t, ht, seq, hseq0, hcod, hmult, hroom, hhi⟩
    · have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
        (fun s => (seq s).d1) (fun s => (seq s).d2) (fun s => (seq s).d3) L1 Q2 Q3 C_reg K D R_q
        (by rw [hseq0, h01]) (by rw [hseq0, h02]) (by rw [hseq0, h03]) T
        (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2.1) (fun s hs => (hcod s hs).2.2)
      have hroom : (seq T).d1 + (seq T).d2 + (seq T).d3 + R_min ≤ n := by
        unfold cubicCodimBudget at hprev
        dsimp only at hprev
        omega
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_cod, hnext_mult⟩
        let seq' : Nat → CubicIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hcod s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_cod
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hmult s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_mult
      · have hhi : q * (seq T).den < (q + p) * (seq T).num := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hcod, hmult, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hcod, hmult, hroom, hhi⟩

/-- **CORRECTED THEOREM B2 (Bounded-Density Multiplicative High-Density Exit):**
    If `q ^ T * init.den < (q + p) ^ T * init.num` and `cubicCodimBudget ... T + R_min ≤ n`, then
    any `cubicBoundedMultOracle` MUST produce a state `seq t` at some round `t < T` within budget
    whose density strictly exceeds `q / (q + p)`. -/
theorem f7_m04_multiround_bounded_mult_hits_ceiling_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n)
    (oracle : cubicBoundedMultOracle n L1 Q2 Q3 C_reg K D R_q R_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → CubicIterState,
      seq 0 = init ∧
      (∀ s, s < t → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → cubicMultStep p q (seq s) (seq (s + 1))) ∧
      (seq t).d1 + (seq t).d2 + (seq t).d3 + R_min ≤ n ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases f7_m04_build_cubic_trajectory_bounded_mult_corrected
    n L1 Q2 Q3 C_reg K D R_q R_min p q init h01 h02 h03 oracle T hbudget with
    ⟨seq, hseq0, _, hmult⟩ | hhit
  · exfalso
    have hhalt := mult_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hmult (seq T).hle
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-- **CORRECTED THEOREM B3 (Bounded-Density Additive Trajectory Dichotomy):**
    Additive counterpart of `f7_m04_build_cubic_trajectory_bounded_mult_corrected`. -/
theorem f7_m04_build_cubic_trajectory_bounded_add_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (oracle : cubicBoundedAddOracle n L1 Q2 Q3 C_reg K D R_q R_min p q) :
    ∀ T,
      cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n →
      (∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s < T → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → cubicAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s < t → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → cubicAddStep p q (seq s) (seq (s + 1))) ∧
        (seq t).d1 + (seq t).d2 + (seq t).d3 + R_min ≤ n ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hprev : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n :=
      Nat.le_trans (Nat.add_le_add_right (cubicCodimBudget_mono_T L1 Q2 Q3 C_reg K D R_q T) R_min) hbudget
    rcases f7_m04_build_cubic_trajectory_bounded_add_corrected
      n L1 Q2 Q3 C_reg K D R_q R_min p q init h01 h02 h03 oracle T hprev with
      ⟨seq, hseq0, hcod, hadd⟩ | ⟨t, ht, seq, hseq0, hcod, hadd, hroom, hhi⟩
    · have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
        (fun s => (seq s).d1) (fun s => (seq s).d2) (fun s => (seq s).d3) L1 Q2 Q3 C_reg K D R_q
        (by rw [hseq0, h01]) (by rw [hseq0, h02]) (by rw [hseq0, h03]) T
        (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2.1) (fun s hs => (hcod s hs).2.2)
      have hroom : (seq T).d1 + (seq T).d2 + (seq T).d3 + R_min ≤ n := by
        unfold cubicCodimBudget at hprev
        dsimp only at hprev
        omega
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_cod, hnext_add⟩
        let seq' : Nat → CubicIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hcod s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_cod
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hadd s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_add
      · have hhi : q * (seq T).den < q * (seq T).num + p * (seq T).den := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hcod, hadd, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hcod, hadd, hroom, hhi⟩

/-- **CORRECTED THEOREM B4 (Bounded-Density Additive High-Density Exit):**
    If `q * init.den < q * init.num + T * p * init.den` and `cubicCodimBudget ... T + R_min ≤ n`,
    then any `cubicBoundedAddOracle` MUST hit the ceiling `q * st.den < q * st.num + p * st.den`
    at some round `t < T` within budget. -/
theorem f7_m04_multiround_bounded_add_hits_ceiling_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (init : CubicIterState) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n)
    (oracle : cubicBoundedAddOracle n L1 Q2 Q3 C_reg K D R_q R_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → CubicIterState,
      seq 0 = init ∧
      (∀ s, s < t → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → cubicAddStep p q (seq s) (seq (s + 1))) ∧
      (seq t).d1 + (seq t).d2 + (seq t).d3 + R_min ≤ n ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases f7_m04_build_cubic_trajectory_bounded_add_corrected
    n L1 Q2 Q3 C_reg K D R_q R_min p q init h01 h02 h03 oracle T hbudget with
    ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (add_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den)
      p q T (fun s _ => (seq s).hpos) hadd (seq T).hle).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : CubicIterState → Prop`) Multi-Round Contradiction Engines -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Generic Cubic Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : CubicIterState → Prop`
    (such as representing a 5-AP-free subset on a cubic factor of codimension `(d1, d2, d3)`)
    eliminates the full-density contradiction of the raw universal oracle while preserving multi-round
    trajectory construction for any transition relation `P_inc`. -/
theorem f7_m04_build_cubic_trajectory_invariant_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min : Nat)
    (P : CubicIterState → Prop) (P_inc : CubicIterState → CubicIterState → Prop)
    (init : CubicIterState) (hinitP : P init)
    (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (stepOracleP : ∀ st : CubicIterState,
      P st →
      st.d1 + st.d2 + st.d3 + R_min ≤ n →
      ∃ st' : CubicIterState,
        P st' ∧
        cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
        P_inc st st') :
    ∀ T,
      cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n →
      ∃ seq : Nat → CubicIterState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → cubicCodimStep L1 Q2 Q3 C_reg K D R_q (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → P_inc (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hbudget => by
    have hprev : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n :=
      Nat.le_trans (Nat.add_le_add_right (cubicCodimBudget_mono_T L1 Q2 Q3 C_reg K D R_q T) R_min) hbudget
    rcases f7_m04_build_cubic_trajectory_invariant_corrected
      n L1 Q2 Q3 C_reg K D R_q R_min P P_inc init hinitP h01 h02 h03 stepOracleP T hprev with
      ⟨seq, hseq0, hP, hcod, hinc⟩
    have ⟨hd3, hd2, hd1⟩ := conditioned_cubic_rank_poly_budget
      (fun s => (seq s).d1) (fun s => (seq s).d2) (fun s => (seq s).d3) L1 Q2 Q3 C_reg K D R_q
      (by rw [hseq0, h01]) (by rw [hseq0, h02]) (by rw [hseq0, h03]) T
      (fun s hs => (hcod s hs).1) (fun s hs => (hcod s hs).2.1) (fun s hs => (hcod s hs).2.2)
    have hroom : (seq T).d1 + (seq T).d2 + (seq T).d3 + R_min ≤ n := by
      unfold cubicCodimBudget at hprev
      dsimp only at hprev
      omega
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_cod, hnext_inc⟩
    let seq' : Nat → CubicIterState := fun s => if s ≤ T then seq s else st_next
    refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
    · intro s _
      by_cases hle : s ≤ T
      · simp [seq', hle]
        exact hP s hle
      · simp [seq', hle]
        exact hnextP
    · intro s hs
      by_cases hlt : s < T
      · have e1 : s ≤ T := by omega
        have e2 : s + 1 ≤ T := by omega
        simp [seq', e1, e2]
        exact hcod s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_cod
    · intro s hs
      by_cases hlt : s < T
      · have e1 : s ≤ T := by omega
        have e2 : s + 1 ≤ T := by omega
        simp [seq', e1, e2]
        exact hinc s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_inc

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Engine A2 — Multiplicative Contradiction):**
    Drop-in non-vacuous replacement for raw `f7_m04_multiround_contradiction_mult`. -/
theorem f7_m04_multiround_contradiction_mult_invariant_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (P : CubicIterState → Prop) (init : CubicIterState)
    (hinitP : P init) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n)
    (stepOracleP : ∀ st : CubicIterState,
      P st →
      st.d1 + st.d2 + st.d3 + R_min ≤ n →
      ∃ st' : CubicIterState,
        P st' ∧
        cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
        cubicMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases f7_m04_build_cubic_trajectory_invariant_corrected
    n L1 Q2 Q3 C_reg K D R_q R_min P (cubicMultStep p q) init hinitP h01 h02 h03 stepOracleP T hbudget with
    ⟨seq, hseq0, _, _, hmult⟩
  have hhalt := mult_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult (seq T).hle
  rw [hseq0] at hhalt
  exact hhalt

/-- **CORRECTED THEOREM C3 (Invariant-Guarded Engine A1 — Additive Contradiction):**
    Drop-in non-vacuous replacement for raw `f7_m04_multiround_contradiction_add`. -/
theorem f7_m04_multiround_contradiction_add_invariant_corrected
    (n L1 Q2 Q3 C_reg K D R_q R_min p q T : Nat)
    (P : CubicIterState → Prop) (init : CubicIterState)
    (hinitP : P init) (h01 : init.d1 = 0) (h02 : init.d2 = 0) (h03 : init.d3 = 0)
    (hbudget : cubicCodimBudget L1 Q2 Q3 C_reg K D R_q T + R_min ≤ n)
    (stepOracleP : ∀ st : CubicIterState,
      P st →
      st.d1 + st.d2 + st.d3 + R_min ≤ n →
      ∃ st' : CubicIterState,
        P st' ∧
        cubicCodimStep L1 Q2 Q3 C_reg K D R_q st st' ∧
        cubicAddStep p q st st') :
    q * init.num + T * p * init.den ≤ q * init.den ∧ T * p ≤ q := by
  rcases f7_m04_build_cubic_trajectory_invariant_corrected
    n L1 Q2 Q3 C_reg K D R_q R_min P (cubicAddStep p q) init hinitP h01 h02 h03 stepOracleP T hbudget with
    ⟨seq, hseq0, _, _, hadd⟩
  have hhalt := add_density_halts_bound (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hadd (seq T).hle
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity Witnesses for All Conditional & Corrected Theorems -/

/-- Concrete positive-parameter non-vacuity witness for `conditioned_cubic_rank_poly_budget`
    (`L1 = Q2 = Q3 = C_reg = K = D = R_q = 1`, `t = 2`). -/
theorem nonvacuity_conditioned_cubic_rank_poly_budget :
    ∃ (d1 d2 d3 : Nat → Nat),
      d1 0 = 0 ∧ d2 0 = 0 ∧ d3 0 = 0 ∧
      (∀ s, s < 2 → d3 (s + 1) ≤ d3 s + 1) ∧
      (∀ s, s < 2 → d2 (s + 1) ≤ d2 s + 1 + 1 * (d3 s + 1) ^ 1) ∧
      (∀ s, s < 2 → d1 (s + 1) ≤ d1 s + 1 + 2 * d2 s * 1) := by
  let d3 : Nat → Nat := fun s => s
  let d2 : Nat → Nat := fun s => if s = 0 then 0 else if s = 1 then 2 else 5
  let d1 : Nat → Nat := fun s => if s = 0 then 0 else if s = 1 then 1 else 6
  refine ⟨d1, d2, d3, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro s _
    dsimp only [d3]
    omega
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [d2, d3]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [d1, d2]

/-- Non-vacuity witness for `mult_density_halts` (`p = 1, q = 1, t = 2`: `1/4 → 2/4 → 4/4`) and
    `add_density_halts` (`p = 1, q = 4, t = 3`: `1/4 → 2/4 → 3/4 → 4/4`), both attaining equality. -/
theorem nonvacuity_mult_and_add_density_halts :
    (∃ (num den : Nat → Nat),
      (∀ s, s ≤ 2 → 0 < den s) ∧
      (∀ s, s < 2 → (1 + 1) * num s * den (s + 1) ≤ 1 * num (s + 1) * den s) ∧
      num 2 ≤ den 2 ∧
      (1 + 1) ^ 2 * num 0 = 1 ^ 2 * den 0) ∧
    (∃ (num den : Nat → Nat),
      (∀ s, s ≤ 3 → 0 < den s) ∧
      (∀ s, s < 3 → (4 * num s + 1 * den s) * den (s + 1) ≤ 4 * num (s + 1) * den s) ∧
      num 3 ≤ den 3 ∧
      4 * num 0 + 3 * 1 * den 0 = 4 * den 0) := by
  constructor
  · let num : Nat → Nat := fun s => if s = 0 then 1 else if s = 1 then 2 else 4
    let den : Nat → Nat := fun _ => 4
    refine ⟨num, den, ?_, ?_, by dsimp only [num, den]; decide, by dsimp only [num, den]; decide⟩
    · intro _ _
      dsimp only [den]
      decide
    · intro s hs
      have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl <;> dsimp only [num, den] <;> decide
  · refine ⟨fun s => s + 1, fun _ => 4, ?_, ?_, by decide, by decide⟩
    · intro _ _
      dsimp only
      decide
    · intro s _
      dsimp only
      omega

/-- Universal non-vacuity of `cubicBoundedMultOracle`: satisfiable for ALL parameters with `0 < q`,
    including arbitrarily large positive multiplicative jumps `p > 0` (in sharp contrast to raw
    `cubicMultOracle`, which is refuted for all `0 < p` whenever `R_min ≤ n`). -/
theorem nonvacuity_cubicBoundedMultOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) (hq : 0 < q) :
    cubicBoundedMultOracle n L1 Q2 Q3 C_reg K D R_q R_min p q := by
  intro st _ hcap
  let st' : CubicIterState :=
    ⟨st.d1, st.d2, st.d3, (q + p) * st.num, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', cubicCodimStep]
    exact ⟨by omega, by omega, by omega⟩
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Universal non-vacuity of `cubicBoundedAddOracle`: satisfiable for ALL parameters with `0 < q`,
    including arbitrarily large positive additive jumps `p > 0`. -/
theorem nonvacuity_cubicBoundedAddOracle (n L1 Q2 Q3 C_reg K D R_q R_min p q : Nat) (hq : 0 < q) :
    cubicBoundedAddOracle n L1 Q2 Q3 C_reg K D R_q R_min p q := by
  intro st _ hcap
  let st' : CubicIterState :=
    ⟨st.d1, st.d2, st.d3, q * st.num + p * st.den, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', cubicCodimStep]
    exact ⟨by omega, by omega, by omega⟩
  · change (q * st.num + p * st.den) * (q * st.den) ≤ q * (q * st.num + p * st.den) * st.den
    have heq : (q * st.num + p * st.den) * (q * st.den) =
               q * (q * st.num + p * st.den) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Non-vacuity witness for the raw generic builder `f7_m04_build_cubic_trajectory`:
    instantiating `P_inc` with the ceiling-guarded positive multiplicative step
    `fun st st' => (1 + 1) * st.num ≤ 1 * st.den → cubicMultStep 1 1 st st'` makes all hypotheses
    of `f7_m04_build_cubic_trajectory` jointly satisfiable at `T = 2, n = 21`. -/
theorem nonvacuity_f7_m04_build_cubic_trajectory :
    ∃ (init : CubicIterState) (P_inc : CubicIterState → CubicIterState → Prop),
      init.d1 = 0 ∧ init.d2 = 0 ∧ init.d3 = 0 ∧
      cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 ≤ 21 ∧
      (∀ st : CubicIterState,
        st.d1 + st.d2 + st.d3 + 1 ≤ 21 →
        ∃ st' : CubicIterState,
          st'.d3 ≤ st.d3 + 1 ∧
          st'.d2 ≤ st.d2 + 1 + 1 * (st.d3 + 1) ^ 1 ∧
          st'.d1 ≤ st.d1 + 1 + 2 * st.d2 * 1 ∧
          P_inc st st') := by
  let init : CubicIterState := ⟨0, 0, 0, 1, 4, by decide, by decide⟩
  let P_inc : CubicIterState → CubicIterState → Prop :=
    fun st st' => (1 + 1) * st.num ≤ 1 * st.den → cubicMultStep 1 1 st st'
  refine ⟨init, P_inc, rfl, rfl, rfl, by decide, ?_⟩
  intro st hroom
  by_cases hcap : (1 + 1) * st.num ≤ 1 * st.den
  · rcases nonvacuity_cubicBoundedMultOracle 21 1 1 1 1 1 1 1 1 1 1 (by decide) st hroom hcap with
      ⟨st', ⟨h3, h2, h1⟩, hmult⟩
    exact ⟨st', h3, h2, h1, fun _ => hmult⟩
  · exact ⟨st, by omega, by omega, by omega, fun h => absurd h hcap⟩

/-- Concrete non-vacuity witness for `f7_m04_finite_path_mult_corrected` and
    `f7_m04_finite_path_add_corrected`: a 2-step positive-increment cubic trajectory
    `(0,0,0,1/4) → (1,2,1,2/4) → (6,5,2,4/4)` within `cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 = 21`
    satisfying both multiplicative (`p = 1, q = 1`) and additive (`p = 1, q = 4`) increments. -/
theorem nonvacuity_f7_m04_finite_path_corrected :
    ∃ seq : Nat → CubicIterState,
      (seq 0).d1 = 0 ∧ (seq 0).d2 = 0 ∧ (seq 0).d3 = 0 ∧
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 ≤ 21 ∧
      (∀ s, s < 2 → cubicCodimStep 1 1 1 1 1 1 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → cubicMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → cubicAddStep 1 4 (seq s) (seq (s + 1))) := by
  let s0 : CubicIterState := ⟨0, 0, 0, 1, 4, by decide, by decide⟩
  let s1 : CubicIterState := ⟨1, 2, 1, 2, 4, by decide, by decide⟩
  let s2 : CubicIterState := ⟨6, 5, 2, 4, 4, by decide, by decide⟩
  let seq : Nat → CubicIterState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, cubicCodimStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, cubicMultStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, cubicAddStep]

/-- Concrete joint non-vacuity witness for `f7_m04_multiround_bounded_mult_hits_ceiling_corrected`
    and `f7_m04_multiround_bounded_add_hits_ceiling_corrected` at `T = 2, n = 21`, `init = 3/4`. -/
theorem nonvacuity_f7_m04_multiround_bounded_hits_ceiling :
    ∃ init : CubicIterState,
      init.d1 = 0 ∧ init.d2 = 0 ∧ init.d3 = 0 ∧
      cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 ≤ 21 ∧
      cubicBoundedMultOracle 21 1 1 1 1 1 1 1 1 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num ∧
      cubicBoundedAddOracle 21 1 1 1 1 1 1 1 1 1 2 ∧
      2 * init.den < 2 * init.num + 2 * 1 * init.den := by
  let init : CubicIterState := ⟨0, 0, 0, 3, 4, by decide, by decide⟩
  exact ⟨init, rfl, rfl, rfl, by decide,
    nonvacuity_cubicBoundedMultOracle 21 1 1 1 1 1 1 1 1 1 1 (by decide), by simp [init],
    nonvacuity_cubicBoundedAddOracle 21 1 1 1 1 1 1 1 1 1 2 (by decide), by simp [init]⟩

/-- Concrete joint non-vacuity witness for BOTH invariant-guarded engines
    (`f7_m04_multiround_contradiction_mult_invariant_corrected` at `p = 1, q = 1, T = 2` and
    `f7_m04_multiround_contradiction_add_invariant_corrected` at `p = 1, q = 8, T = 2`) on `n = 21`:
    the 4-state cubic chain `(0,0,0,1/8) → (1,2,1,2/8) → (6,5,2,4/8) → (17,9,3,8/8)` leaves the
    room threshold right at the full-density endpoint (`17 + 9 + 3 + 1 = 30 > 21`), making both
    positive-increment `P`-oracles jointly satisfiable with `P init` and
    `cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 ≤ 21`. -/
theorem nonvacuity_f7_m04_multiround_invariant_corrected :
    ∃ (P : CubicIterState → Prop) (init : CubicIterState),
      P init ∧ init.d1 = 0 ∧ init.d2 = 0 ∧ init.d3 = 0 ∧
      cubicCodimBudget 1 1 1 1 1 1 1 2 + 1 ≤ 21 ∧
      (∀ st : CubicIterState, P st → st.d1 + st.d2 + st.d3 + 1 ≤ 21 →
        ∃ st' : CubicIterState, P st' ∧ cubicCodimStep 1 1 1 1 1 1 1 st st' ∧ cubicMultStep 1 1 st st') ∧
      (∀ st : CubicIterState, P st → st.d1 + st.d2 + st.d3 + 1 ≤ 21 →
        ∃ st' : CubicIterState, P st' ∧ cubicCodimStep 1 1 1 1 1 1 1 st st' ∧ cubicAddStep 1 8 st st') := by
  let s0 : CubicIterState := ⟨0, 0, 0, 1, 8, by decide, by decide⟩
  let s1 : CubicIterState := ⟨1, 2, 1, 2, 8, by decide, by decide⟩
  let s2 : CubicIterState := ⟨6, 5, 2, 4, 8, by decide, by decide⟩
  let s3 : CubicIterState := ⟨17, 9, 3, 8, 8, by decide, by decide⟩
  let P : CubicIterState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, cubicCodimStep], by simp [s0, s1, cubicMultStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, cubicCodimStep], by simp [s1, s2, cubicMultStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, cubicCodimStep], by simp [s2, s3, cubicMultStep]⟩
    · exfalso
      simp [s3] at hroom
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, cubicCodimStep], by simp [s0, s1, cubicAddStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, cubicCodimStep], by simp [s1, s2, cubicAddStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, cubicCodimStep], by simp [s2, s3, cubicAddStep]⟩
    · exfalso
      simp [s3] at hroom

end Erdos142.F7M04MultiRoundCubic
