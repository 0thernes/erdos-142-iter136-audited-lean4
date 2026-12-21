set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M067 — Abstract Nil-Bohr Multi-Round Volume/Density Recursion & Universal-Oracle Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `Z_M04_NilBohr_MultiRound_Core.lean` (Module 67, namespace `Erdos142.ZM04NilBohrMultiRound`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (11 tactic/syntax errors: 3 redundant `; grind` calls after `simp` in base cases of `additive_upper_progress`, `add_density_progress`, and `mult_density_progress`, plus 4 pairs of `;` tactic chains parsed inside `by omega` in `z_m04_build_nilbohr_trajectory`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `F_ConditionalOrInfrastructure`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies the abstract multi-round volume-survival and density-increment recursion
algebra of Module 67:

1. **Power-Root Collapse vs. Multiplicative Volume Survival (Part 1 — Verified Verbatim):**
   Unconditionally proves `nat_pow_mono_base`, `killerA_power_root_collapse`
   (`len (s + 1) ^ K ≤ len s` implies `len t ^ (K ^ t) ≤ len 0`), and
   `nilbohr_mult_volume_survival` (`vol s ≤ vol (s + 1) * K` implies `vol 0 ≤ vol t * K ^ t`)
   verbatim without weakening, together with tight equality witnesses in Part 5.
2. **Additive `1/K` Upper Progress & Round Lower Bound (Part 2 — Verified Verbatim):**
   Unconditionally proves `additive_upper_progress` and `killerB_additive_Kinv_rounds_lb`
   (`K * (den 0 - num 0) ≤ t * den 0` whenever per-round density growth is at most `+1 / K` and
   round `t` reaches `den t ≤ num t`) verbatim, together with a tight equality witness in Part 5.
3. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Step Oracles):**
   While `add_density_progress`, `mult_density_progress`, and the generic trajectory builder
   `z_m04_build_nilbohr_trajectory` (for an arbitrary feasible relation `P_inc`) are sound and
   non-vacuous, BOTH headline halting theorems in raw Part 3 (`z_m04_nilbohr_polyadd_halting` and
   `z_m04_nilbohr_mult_halting`) instantiate `z_m04_build_nilbohr_trajectory` with a universal
   `stepOracle` quantifying over **all** `st : NilBohrIterState` with `V_min ≤ st.den`, demanding
   a successor `st'` obeying either the additive jump
   `(q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den` or the multiplicative jump
   `(q + p) * st.num * st'.den ≤ q * st'.num * st.den`.
   Because `NilBohrIterState` includes full-density states at every volume threshold
   (specifically `⟨V_min + 1, V_min + 1, _, _⟩`, which satisfies `V_min ≤ st.den` unconditionally),
   and more generally every state above the ceiling `q * st.den < q * st.num + p * st.den`
   (resp. `q * st.den < (q + p) * st.num`), no valid successor `st'` with `st'.num ≤ st'.den` can
   exist whenever `0 < p`.
   * Formally refuted in `defect_above_ceiling_no_add_step`, `defect_above_ceiling_no_mult_step`,
     `defect_full_density_add_forces_p_zero`, `defect_full_density_mult_forces_p_zero`,
     `defect_nilBohrAddOracle_iff_p_eq_zero` (`nilBohrAddOracle ↔ p = 0` for `1 ≤ K`),
     `defect_nilBohrMultOracle_iff_p_eq_zero` (`nilBohrMultOracle ↔ p = 0` for `1 ≤ K`),
     `defect_nilBohrAddOracle_refuted`, `defect_nilBohrMultOracle_refuted`,
     `defect_raw_polyadd_stepOracle_refuted`, `defect_raw_mult_stepOracle_refuted`,
     `defect_p_eq_zero_polyadd_conclusion_trivial`, and
     `defect_p_eq_zero_mult_conclusion_trivial`.
   * Consequently, while the raw implications `z_m04_nilbohr_polyadd_halting` and
     `z_m04_nilbohr_mult_halting` are preserved and proved verbatim (as logically valid
     implications), BOTH are **vacuously true for every positive density increment `0 < p`**
     (unconditionally, without even invoking `hvol`) and degenerate at `p = 0` to trivial
     consequences of `init.hle` (`q * init.num ≤ q * init.den` and
     `q ^ T * init.num ≤ q ^ T * init.den`).
4. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements, each paired with explicit
   positive-step (`0 < p`, `0 < q`, `0 < T`) non-vacuity witnesses:
   * **Explicit finite-path bounds** (`nilBohr_additive_path_corrected`,
     `nilBohr_multiplicative_path_corrected`, `z_m04_finite_path_polyadd_corrected`,
     `z_m04_finite_path_mult_corrected`): deduce exact volume survival and density halting bounds
     for any concrete `T`-step trajectory `seq : Nat → NilBohrIterState`, with zero universal
     oracle premise.
   * **Bounded-density universal oracles & ceiling-hit dichotomy** (`nilBohrBoundedAddOracle`,
     `nilBohrBoundedMultOracle`, `z_m04_build_trajectory_bounded_add_corrected`,
     `z_m04_nilbohr_polyadd_bounded_hits_ceiling_corrected`,
     `z_m04_build_trajectory_bounded_mult_corrected`,
     `z_m04_nilbohr_mult_bounded_hits_ceiling_corrected`): guard the universal step oracle by the
     exact achievable density ceiling (`q * st.num + p * st.den ≤ q * st.den`, resp.
     `(q + p) * st.num ≤ q * st.den`), which is unconditionally satisfiable for every `1 ≤ K`,
     `0 < q`, and `p : Nat`, and prove that dense initial states must exit above the ceiling at
     some round `t < T` while still retaining volume `V_min ≤ (seq t).den`.
   * **Invariant-guarded multi-round halting engine**
     (`z_m04_build_nilbohr_trajectory_invariant_corrected`,
     `z_m04_nilbohr_polyadd_halting_invariant_corrected`,
     `z_m04_nilbohr_mult_halting_invariant_corrected`): restrict the step oracle to states
     satisfying an explicit invariant `P : NilBohrIterState → Prop` (modeling e.g. `k`-AP-free
     subsets inside Nil-Bohr ambient sets), verified non-vacuous for `0 < p` via a concrete
     halving-volume doubling-density chain whose full-density endpoint falls below `V_min`.

This module formalizes abstract natural-number volume and density recursion only. Despite the
informal commentary in the raw draft, it does **not** formalize `Z/NZ`, Nil-Bohr sets, 1D
arithmetic progressions, `k`-APs, Gowers norms, nilsequences, any single-round density increment
over `Z/NZ`, or any polylogarithmic or quasipolynomial upper bound on `r_k(N)`.
-/

namespace Erdos142.ZM04NilBohrMultiRound

/-! ### Part 1: Formal Certification of Killer A vs. Nil-Bohr Multiplicative Volume Survival -/

/-- Monotonicity of natural-number exponentiation in the base. -/
theorem nat_pow_mono_base {a b : Nat} (hab : a <= b) : ∀ e, a ^ e <= b ^ e
  | 0 => by simp
  | e + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_mono_base hab e) hab

/-- **ORIGINAL THEOREM 1 (Abstract Power-Root Collapse Recurrence — Verified Verbatim):**
    If `len (s + 1) ^ K ≤ len s` for all `s`, then `len t ^ (K ^ t) ≤ len 0` for all `t`. -/
theorem killerA_power_root_collapse (len : Nat → Nat) (K : Nat)
    (hstep : ∀ s, len (s + 1) ^ K <= len s) :
    ∀ t, len t ^ (K ^ t) <= len 0
  | 0 => by simp
  | t + 1 => by
    have ih := killerA_power_root_collapse len K hstep t
    have hst := hstep t
    have hpow := nat_pow_mono_base hst (K ^ t)
    rw [← Nat.pow_mul, ← Nat.pow_succ'] at hpow
    exact Nat.le_trans hpow ih

/-- **ORIGINAL THEOREM 2 (Abstract Multiplicative Volume Survival — Verified Verbatim):**
    If `vol s ≤ vol (s + 1) * K` for all `s < t`, then `vol 0 ≤ vol t * K ^ t`. -/
theorem nilbohr_mult_volume_survival (vol : Nat → Nat) (K : Nat) :
    ∀ t, (∀ s, s < t → vol s <= vol (s + 1) * K) → vol 0 <= vol t * K ^ t
  | 0, _ => by simp
  | t + 1, hstep => by
    have ih := nilbohr_mult_volume_survival vol K t (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have h1 := Nat.mul_le_mul_right (K ^ t) hst
    have hr : vol (t + 1) * K * K ^ t = vol (t + 1) * K ^ (t + 1) := by
      rw [Nat.pow_succ]
      grind
    rw [hr] at h1
    exact Nat.le_trans ih h1

/-! ### Part 2: Formal Certification of Killer B (Additive `K^{-1}` Round Lower Bound) -/

/-- Exact rational-free upper progress bound when density increases by at most `+1 / K` per round:
    `K * num t * den 0 ≤ (K * num 0 + t * den 0) * den t`. -/
theorem additive_upper_progress (num den : Nat → Nat) (K : Nat) :
    ∀ t,
      (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → K * num (s + 1) * den s <= (K * num s + den s) * den (s + 1)) →
      K * num t * den 0 <= (K * num 0 + t * den 0) * den t
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := additive_upper_progress num den K t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : (K * num (t + 1) * den 0) * den t <=
                 ((K * num 0 + (t + 1) * den 0) * den (t + 1)) * den t := by
      have hl : (K * num (t + 1) * den 0) * den t = (K * num (t + 1) * den t) * den 0 := by grind
      have hm : ((K * num t + den t) * den (t + 1)) * den 0 =
                (K * num t * den 0) * den (t + 1) + (den t * den (t + 1)) * den 0 := by grind
      have hr : ((K * num 0 + (t + 1) * den 0) * den (t + 1)) * den t =
                ((K * num 0 + t * den 0) * den t) * den (t + 1) +
                (den t * den (t + 1)) * den 0 := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-- **ORIGINAL THEOREM 3 (Additive `1/K` Round Lower Bound — Verified Verbatim):**
    If density grows by at most `+1 / K` per round and reaches `den t ≤ num t`,
    then `K * (den 0 - num 0) ≤ t * den 0`. -/
theorem killerB_additive_Kinv_rounds_lb (num den : Nat → Nat) (K t : Nat)
    (hpos : ∀ s, s <= t → 0 < den s)
    (hstep : ∀ s, s < t → K * num (s + 1) * den s <= (K * num s + den s) * den (s + 1))
    (hreach : den t <= num t) :
    K * (den 0 - num 0) <= t * den 0 := by
  have hup := additive_upper_progress num den K t hpos hstep
  have hdt : 0 < den t := hpos t (Nat.le_refl t)
  have hlb : (K * den 0) * den t <= K * num t * den 0 := by
    have h1 := Nat.mul_le_mul_right (den 0) (Nat.mul_le_mul_left K hreach)
    have hl : K * den t * den 0 = (K * den 0) * den t := by grind
    rw [hl] at h1
    exact h1
  have hcomb := Nat.le_of_mul_le_mul_right (Nat.le_trans hlb hup) hdt
  by_cases hle : num 0 <= den 0
  · have hmul : K * (den 0 - num 0) + K * num 0 = K * den 0 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    omega
  · have h0 : den 0 - num 0 = 0 := by omega
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _

/-! ### Part 3: Original Multi-Round States, Verbatim Implications & Formal Defect Refutation -/

/-- Abstract iteration state tracking subset cardinality `num` inside ambient volume `den`. -/
structure NilBohrIterState where
  num : Nat
  den : Nat
  hpos : 0 < den
  hle  : num <= den

/-- Single-round multiplicative volume survival inequality `st.den ≤ st'.den * K`. -/
def nilBohrVolStep (K : Nat) (st st' : NilBohrIterState) : Prop :=
  st.den ≤ st'.den * K

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def nilBohrAddStep (p q : Nat) (st st' : NilBohrIterState) : Prop :=
  (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def nilBohrMultStep (p q : Nat) (st st' : NilBohrIterState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Generic universal step oracle over all states with volume `V_min ≤ st.den`. -/
def nilBohrUniversalOracle (K V_min : Nat)
    (P_inc : NilBohrIterState → NilBohrIterState → Prop) : Prop :=
  ∀ st : NilBohrIterState, V_min ≤ st.den →
    ∃ st' : NilBohrIterState, nilBohrVolStep K st st' ∧ P_inc st st'

/-- Unguarded universal additive step oracle of raw Theorem 4.
    **DEFECT:** Impossible for every `0 < p` (see `defect_nilBohrAddOracle_refuted`). -/
def nilBohrAddOracle (K V_min p q : Nat) : Prop :=
  nilBohrUniversalOracle K V_min (nilBohrAddStep p q)

/-- Unguarded universal multiplicative step oracle of raw Theorem 5.
    **DEFECT:** Impossible for every `0 < p` (see `defect_nilBohrMultOracle_refuted`). -/
def nilBohrMultOracle (K V_min p q : Nat) : Prop :=
  nilBohrUniversalOracle K V_min (nilBohrMultStep p q)

/-- Exact rational-free additive density progress (verified verbatim). -/
theorem add_density_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q * num s + p * den s) * den (s + 1) <= q * num (s + 1) * den s) →
      (q * num 0 + t * p * den 0) * den t <= q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := add_density_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t <=
                 (q * num (t + 1) * den 0) * den t := by
      have hm1 : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t =
                 ((q * num 0 + t * p * den 0) * den t) * den (t + 1) +
                 (p * den t * den (t + 1)) * den 0 := by grind
      have hm2 : (q * num t * den 0) * den (t + 1) + (p * den t * den (t + 1)) * den 0 =
                 ((q * num t + p * den t) * den (t + 1)) * den 0 := by grind
      have hm3 : (q * num (t + 1) * den t) * den 0 = (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-- Exact rational-free multiplicative density progress (verified verbatim). -/
theorem mult_density_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := mult_density_progress num den p q t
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

/-- Generic multi-round trajectory builder preserved verbatim from raw Part 3.
    Sound and non-vacuous for feasible transition relations `P_inc` (see
    `nonvacuity_z_m04_build_nilbohr_trajectory_generic`), but its `stepOracle` hypothesis becomes
    unsatisfiable whenever `P_inc` demands a strict positive density increment (`0 < p`) on all
    states above `V_min`. -/
theorem z_m04_build_nilbohr_trajectory (K V_min : Nat) (hK : 1 <= K) (init : NilBohrIterState)
    (P_inc : NilBohrIterState → NilBohrIterState → Prop)
    (stepOracle : ∀ st : NilBohrIterState, V_min <= st.den →
      ∃ st' : NilBohrIterState, st.den <= st'.den * K ∧ P_inc st st') :
    ∀ T, V_min * K ^ T <= init.den →
      ∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s < T → (seq s).den <= (seq (s + 1)).den * K) ∧
        (∀ s, s < T → P_inc (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T <= K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T <= init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    match z_m04_build_nilbohr_trajectory K V_min hK init P_inc stepOracle T hprev with
    | ⟨seq, hseq0, hret, hinc⟩ =>
      have hsurv := nilbohr_mult_volume_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min <= (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
      match stepOracle (seq T) hroom with
      | ⟨st_next, hnext_vol, hnext_inc⟩ =>
        let seq' : Nat → NilBohrIterState := fun s => if s <= T then seq s else st_next
        refine ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact hret s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_vol
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s <= T := by omega
            have e2 : s + 1 <= T := by omega
            simp [seq', e1, e2]
            exact hinc s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_inc

/-- Original additive halting implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** The universal `stepOracle`
    premise is equivalent to `p = 0` (`defect_nilBohrAddOracle_iff_p_eq_zero`,
    `defect_raw_polyadd_stepOracle_refuted`). Hence this implication is vacuously true for every
    positive additive jump `0 < p` and degenerates at `p = 0` to `q * init.num ≤ q * init.den`
    (`defect_p_eq_zero_polyadd_conclusion_trivial`). See Part 4 for non-vacuous replacements. -/
theorem z_m04_nilbohr_polyadd_halting (K V_min p q T : Nat) (hK : 1 <= K)
    (init : NilBohrIterState) (hvol : V_min * K ^ T <= init.den)
    (stepOracle : ∀ st : NilBohrIterState, V_min <= st.den →
      ∃ st' : NilBohrIterState,
        st.den <= st'.den * K ∧
        (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den) :
    q * init.num + T * p * init.den <= q * init.den := by
  match z_m04_build_nilbohr_trajectory K V_min hK init
      (fun st st' => (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den)
      stepOracle T hvol with
  | ⟨seq, hseq0, _, hinc⟩ =>
    have hprog := add_density_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc
    have htop : q * (seq T).num * (seq 0).den <= (q * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
      have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-- Original multiplicative halting implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** The universal `stepOracle`
    premise is equivalent to `p = 0` (`defect_nilBohrMultOracle_iff_p_eq_zero`,
    `defect_raw_mult_stepOracle_refuted`). Hence this implication is vacuously true for every
    positive multiplicative jump `0 < p` and degenerates at `p = 0` to
    `q ^ T * init.num ≤ q ^ T * init.den` (`defect_p_eq_zero_mult_conclusion_trivial`).
    See Part 4 for non-vacuous replacements. -/
theorem z_m04_nilbohr_mult_halting (K V_min p q T : Nat) (hK : 1 <= K)
    (init : NilBohrIterState) (hvol : V_min * K ^ T <= init.den)
    (stepOracle : ∀ st : NilBohrIterState, V_min <= st.den →
      ∃ st' : NilBohrIterState,
        st.den <= st'.den * K ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  match z_m04_build_nilbohr_trajectory K V_min hK init
      (fun st st' => (q + p) * st.num * st'.den <= q * st'.num * st.den)
      stepOracle T hvol with
  | ⟨seq, hseq0, _, hinc⟩ =>
    have hprog := mult_density_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc
    have htop : q ^ T * (seq T).num * (seq 0).den <= (q ^ T * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
      have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-! #### Formal Defect Refutations for the Raw Universal Step Oracles -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Additive Ceiling):**
    Any valid additive step `st → st'` between `NilBohrIterState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. Equivalently, NO state whose density exceeds
    `1 - p / q` (in particular, NO full-density state when `0 < p`) can have an additive
    successor. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : NilBohrIterState)
    (hstep : nilBohrAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative step `st → st'` between `NilBohrIterState`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state whose density exceeds `q / (q + p)`
    (in particular, NO full-density state when `0 < p`) can have a multiplicative successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : NilBohrIterState)
    (hstep : nilBohrMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 3 (Full-Density Additive Step Forces `p = 0`):**
    From any full-density state (`st.num = st.den`), any additive increment step forces `p = 0`. -/
theorem defect_full_density_add_forces_p_zero (p q : Nat) (st st' : NilBohrIterState)
    (hfull : st.num = st.den) (hstep : nilBohrAddStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_add_step p q st st' hstep
  rw [hfull] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 4 (Full-Density Multiplicative Step Forces `p = 0`):**
    From any full-density state (`st.num = st.den`), any multiplicative increment step forces
    `p = 0`. -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : NilBohrIterState)
    (hfull : st.num = st.den) (hstep : nilBohrMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT CHARACTERIZATION 1 (Exact Additive Oracle Equivalence):**
    For every `1 ≤ K`, `V_min`, `p`, and `q`, the universal additive step oracle of raw Theorem 4
    holds if and only if `p = 0` (zero density increment). -/
theorem defect_nilBohrAddOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    nilBohrAddOracle K V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : NilBohrIterState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
    exact defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  · intro hp st _
    refine ⟨st, ?_, ?_⟩
    · change st.den ≤ st.den * K
      simpa using Nat.mul_le_mul_left st.den hK
    · simp [nilBohrAddStep, hp]

/-- **DEFECT CHARACTERIZATION 2 (Exact Multiplicative Oracle Equivalence):**
    For every `1 ≤ K`, `V_min`, `p`, and `q`, the universal multiplicative step oracle of raw
    Theorem 5 holds if and only if `p = 0` (zero density increment). -/
theorem defect_nilBohrMultOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    nilBohrMultOracle K V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : NilBohrIterState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
    exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
  · intro hp st _
    refine ⟨st, ?_, ?_⟩
    · change st.den ≤ st.den * K
      simpa using Nat.mul_le_mul_left st.den hK
    · simp [nilBohrMultStep, hp]

/-- **FORMAL DEFECT REFUTATION 1 (Universal Additive Oracle Refuted for Every `0 < p`):**
    Unconditionally false for ALL `K, V_min, q : Nat` whenever `0 < p`. -/
theorem defect_nilBohrAddOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ nilBohrAddOracle K V_min p q := by
  intro horacle
  let stFull : NilBohrIterState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
  have h0 : p = 0 := defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Universal Multiplicative Oracle Refuted for Every `0 < p`):**
    Unconditionally false for ALL `K, V_min, q : Nat` whenever `0 < p`. -/
theorem defect_nilBohrMultOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ nilBohrMultOracle K V_min p q := by
  intro horacle
  let stFull : NilBohrIterState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
  have h0 : p = 0 := defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
  omega

/-- **FORMAL DEFECT REFUTATION 3 (Literal Raw `z_m04_nilbohr_polyadd_halting` Premise Refuted):**
    No positive additive increment `0 < p` can satisfy the exact literal `stepOracle` premise of
    raw `z_m04_nilbohr_polyadd_halting`. -/
theorem defect_raw_polyadd_stepOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : NilBohrIterState, V_min <= st.den →
      ∃ st' : NilBohrIterState,
        st.den <= st'.den * K ∧
        (q * st.num + p * st.den) * st'.den <= q * st'.num * st.den) :=
  defect_nilBohrAddOracle_refuted K V_min p q hp

/-- **FORMAL DEFECT REFUTATION 4 (Literal Raw `z_m04_nilbohr_mult_halting` Premise Refuted):**
    No positive multiplicative increment `0 < p` can satisfy the exact literal `stepOracle`
    premise of raw `z_m04_nilbohr_mult_halting`. -/
theorem defect_raw_mult_stepOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : NilBohrIterState, V_min <= st.den →
      ∃ st' : NilBohrIterState,
        st.den <= st'.den * K ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :=
  defect_nilBohrMultOracle_refuted K V_min p q hp

/-- **DEFECT COMPLETENESS 1 (Unique Satisfiable Additive Case `p = 0` Is Trivial):**
    At `p = 0`, the conclusion of raw `z_m04_nilbohr_polyadd_halting` degenerates to an
    unconditional consequence of `init.hle` requiring neither `stepOracle` nor `hvol`. -/
theorem defect_p_eq_zero_polyadd_conclusion_trivial (q T : Nat) (init : NilBohrIterState) :
    q * init.num + T * 0 * init.den ≤ q * init.den := by
  simpa using Nat.mul_le_mul_left q init.hle

/-- **DEFECT COMPLETENESS 2 (Unique Satisfiable Multiplicative Case `p = 0` Is Trivial):**
    At `p = 0`, the conclusion of raw `z_m04_nilbohr_mult_halting` degenerates to an
    unconditional consequence of `init.hle` requiring neither `stepOracle` nor `hvol`. -/
theorem defect_p_eq_zero_mult_conclusion_trivial (q T : Nat) (init : NilBohrIterState) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den := by
  simpa using Nat.mul_le_mul_left (q ^ T) init.hle

/-! ### Part 4: Honestly Repaired Multi-Round Theorems (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Multi-Round Theorems (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Pure Finite-Path Additive Density Halting):**
    Any explicit `T`-step additive density-increment path `seq : Nat → NilBohrIterState` obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and `T * p ≤ q`, with zero
    universal oracle premise. -/
theorem nilBohr_additive_path_corrected (p q T : Nat) (seq : Nat → NilBohrIterState)
    (hadd : ∀ s, s < T → nilBohrAddStep p q (seq s) (seq (s + 1))) :
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hprog := add_density_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hadd
  have htop : q * (seq T).num * (seq 0).den ≤ (q * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
    have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  have h1 : q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
  have h2 : (T * p) * (seq 0).den ≤ q * (seq 0).den := by omega
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 (seq 0).hpos⟩

/-- **CORRECTED THEOREM A2 (Pure Finite-Path Multiplicative Density Halting):**
    Any explicit `T`-step multiplicative density-increment path `seq : Nat → NilBohrIterState`
    obeys `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`, with zero universal oracle premise. -/
theorem nilBohr_multiplicative_path_corrected (p q T : Nat) (seq : Nat → NilBohrIterState)
    (hmult : ∀ s, s < T → nilBohrMultStep p q (seq s) (seq (s + 1))) :
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  have hprog := mult_density_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult
  have htop : q ^ T * (seq T).num * (seq 0).den ≤ (q ^ T * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
    have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos

/-- **CORRECTED THEOREM A3 (Coupled Finite-Path Volume-Survival & Additive Halting):**
    For any explicit `T`-step trajectory satisfying per-round multiplicative volume survival and
    additive density increment, every round `s ≤ T` satisfies `(seq 0).den ≤ (seq s).den * K ^ s`
    AND the initial density obeys `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and
    `T * p ≤ q`. -/
theorem z_m04_finite_path_polyadd_corrected (K p q T : Nat) (seq : Nat → NilBohrIterState)
    (hvol : ∀ s, s < T → nilBohrVolStep K (seq s) (seq (s + 1)))
    (hadd : ∀ s, s < T → nilBohrAddStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧
    T * p ≤ q := by
  have hhalt := nilBohr_additive_path_corrected p q T seq hadd
  refine ⟨?_, hhalt.1, hhalt.2⟩
  intro s hs
  exact nilbohr_mult_volume_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))

/-- **CORRECTED THEOREM A4 (Coupled Finite-Path Volume-Survival & Multiplicative Halting):**
    For any explicit `T`-step trajectory satisfying per-round multiplicative volume survival and
    multiplicative density increment, every round `s ≤ T` satisfies
    `(seq 0).den ≤ (seq s).den * K ^ s` AND `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`. -/
theorem z_m04_finite_path_mult_corrected (K p q T : Nat) (seq : Nat → NilBohrIterState)
    (hvol : ∀ s, s < T → nilBohrVolStep K (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → nilBohrMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    exact nilbohr_mult_volume_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))
  · exact nilBohr_multiplicative_path_corrected p q T seq hmult

/-! #### Repair B: Bounded-Density Universal Step Oracles & Ceiling-Hit Dichotomy -/

/-- Bounded-density additive step oracle: requires an additive jump `+ p / q` only on states
    with volume room `V_min ≤ st.den` AND below the exact achievable additive density ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `1 ≤ K`, `0 < q`, `V_min`, `p`. -/
def nilBohrBoundedAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrIterState,
    V_min ≤ st.den →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : NilBohrIterState,
      nilBohrVolStep K st st' ∧
      nilBohrAddStep p q st st'

/-- Bounded-density multiplicative step oracle: requires a multiplicative jump `(q + p) / q`
    only on states with volume room `V_min ≤ st.den` AND below the exact achievable
    multiplicative density ceiling `(q + p) * st.num ≤ q * st.den`.
    Satisfiable for every `1 ≤ K`, `0 < q`, `V_min`, `p`. -/
def nilBohrBoundedMultOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrIterState,
    V_min ≤ st.den →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : NilBohrIterState,
      nilBohrVolStep K st st' ∧
      nilBohrMultStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Additive Trajectory Dichotomy):**
    Given `1 ≤ K`, a `nilBohrBoundedAddOracle`, and initial volume `V_min * K ^ T ≤ init.den`,
    EITHER:
    (1) a full `T`-step additive trajectory exists (hence
        `q * init.num + T * p * init.den ≤ q * init.den`),
    OR
    (2) at some round `t < T`, the iteration reaches a state `seq t` still satisfying
        `V_min ≤ (seq t).den` whose density strictly exceeds the additive ceiling `1 - p / q`
        (`q * (seq t).den < q * (seq t).num + p * (seq t).den`). -/
theorem z_m04_build_trajectory_bounded_add_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : NilBohrIterState) (oracle : nilBohrBoundedAddOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s < T → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → nilBohrAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s < t → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → nilBohrAddStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases z_m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hadd⟩ | ⟨t, ht, seq, hseq0, hret, hadd, hroom, hhi⟩
    · have hsurv := nilbohr_mult_volume_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_add⟩
        let seq' : Nat → NilBohrIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hret s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_vol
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
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hret, hadd, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hret, hadd, hroom, hhi⟩

/-- **CORRECTED THEOREM B2 (Bounded-Density Additive High-Density Exit):**
    If `init` satisfies `q * init.den < q * init.num + T * p * init.den` and
    `V_min * K ^ T ≤ init.den` with `1 ≤ K`, then any `nilBohrBoundedAddOracle` MUST produce a
    state `seq t` at some round `t < T` with `V_min ≤ (seq t).den` whose density strictly exceeds
    the additive ceiling `1 - p / q`. -/
theorem z_m04_nilbohr_polyadd_bounded_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : NilBohrIterState) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : nilBohrBoundedAddOracle K V_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → NilBohrIterState,
      seq 0 = init ∧
      (∀ s, s < t → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → nilBohrAddStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases z_m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (nilBohr_additive_path_corrected p q T seq hadd).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-- **CORRECTED THEOREM B3 (Bounded-Density Multiplicative Trajectory Dichotomy):**
    Given `1 ≤ K`, a `nilBohrBoundedMultOracle`, and initial volume `V_min * K ^ T ≤ init.den`,
    EITHER:
    (1) a full `T`-step multiplicative trajectory exists (hence
        `(q + p) ^ T * init.num ≤ q ^ T * init.den`),
    OR
    (2) at some round `t < T`, the iteration reaches a state `seq t` still satisfying
        `V_min ≤ (seq t).den` whose density strictly exceeds the multiplicative ceiling `q / (q + p)`
        (`q * (seq t).den < (q + p) * (seq t).num`). -/
theorem z_m04_build_trajectory_bounded_mult_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : NilBohrIterState) (oracle : nilBohrBoundedMultOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s < T → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → nilBohrMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s < t → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → nilBohrMultStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases z_m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hmult⟩ | ⟨t, ht, seq, hseq0, hret, hmult, hroom, hhi⟩
    · have hsurv := nilbohr_mult_volume_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_mult⟩
        let seq' : Nat → NilBohrIterState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hret s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_vol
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
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hret, hmult, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hret, hmult, hroom, hhi⟩

/-- **CORRECTED THEOREM B4 (Bounded-Density Multiplicative High-Density Exit):**
    If `init` satisfies `q ^ T * init.den < (q + p) ^ T * init.num` and
    `V_min * K ^ T ≤ init.den` with `1 ≤ K`, then any `nilBohrBoundedMultOracle` MUST produce a
    state `seq t` at some round `t < T` with `V_min ≤ (seq t).den` whose density strictly exceeds
    the multiplicative ceiling `q / (q + p)`. -/
theorem z_m04_nilbohr_mult_bounded_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : NilBohrIterState) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : nilBohrBoundedMultOracle K V_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → NilBohrIterState,
      seq 0 = init ∧
      (∀ s, s < t → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → nilBohrMultStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases z_m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hmult⟩ | hhit
  · exfalso
    have hhalt := nilBohr_multiplicative_path_corrected p q T seq hmult
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : NilBohrIterState → Prop`) Multi-Round Halting Engine -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Multi-Round Trajectory Builder):**
    Restricting the universal step oracle to states satisfying an explicit preserved invariant
    `P : NilBohrIterState → Prop` (modeling e.g. `k`-AP-free subsets inside Nil-Bohr sets)
    eliminates the full-density contradiction while building full `T`-round trajectories whenever
    `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem z_m04_build_nilbohr_trajectory_invariant_corrected (K V_min : Nat) (hK : 1 ≤ K)
    (P : NilBohrIterState → Prop) (init : NilBohrIterState) (hinitP : P init)
    (P_inc : NilBohrIterState → NilBohrIterState → Prop)
    (stepOracleP : ∀ st : NilBohrIterState, P st → V_min ≤ st.den →
      ∃ st' : NilBohrIterState, P st' ∧ nilBohrVolStep K st st' ∧ P_inc st st') :
    ∀ T, V_min * K ^ T ≤ init.den →
      ∃ seq : Nat → NilBohrIterState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → nilBohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → P_inc (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases z_m04_build_nilbohr_trajectory_invariant_corrected K V_min hK P init hinitP
        P_inc stepOracleP T hprev with ⟨seq, hseq0, hP, hret, hinc⟩
    have hsurv := nilbohr_mult_volume_survival (fun s => (seq s).den) K T hret
    rw [hseq0] at hsurv
    have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
    have hroom : V_min ≤ (seq T).den :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_vol, hnext_inc⟩
    let seq' : Nat → NilBohrIterState := fun s => if s ≤ T then seq s else st_next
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
        exact hret s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_vol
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

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Additive Multi-Round Halting):**
    Drop-in non-vacuous replacement for raw `z_m04_nilbohr_polyadd_halting`: for any invariant `P`
    satisfied by `init` and preserved by `stepOracleP`, whenever `V_min * K ^ T ≤ init.den` we
    have `q * init.num + T * p * init.den ≤ q * init.den` and `T * p ≤ q`. -/
theorem z_m04_nilbohr_polyadd_halting_invariant_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (P : NilBohrIterState → Prop) (init : NilBohrIterState) (hinitP : P init)
    (hvol : V_min * K ^ T ≤ init.den)
    (stepOracleP : ∀ st : NilBohrIterState, P st → V_min ≤ st.den →
      ∃ st' : NilBohrIterState, P st' ∧ nilBohrVolStep K st st' ∧ nilBohrAddStep p q st st') :
    q * init.num + T * p * init.den ≤ q * init.den ∧ T * p ≤ q := by
  rcases z_m04_build_nilbohr_trajectory_invariant_corrected K V_min hK P init hinitP
      (nilBohrAddStep p q) stepOracleP T hvol with ⟨seq, hseq0, _, _, hadd⟩
  have hhalt := nilBohr_additive_path_corrected p q T seq hadd
  rw [hseq0] at hhalt
  exact hhalt

/-- **CORRECTED THEOREM C3 (Invariant-Guarded Multiplicative Multi-Round Halting):**
    Drop-in non-vacuous replacement for raw `z_m04_nilbohr_mult_halting`: for any invariant `P`
    satisfied by `init` and preserved by `stepOracleP`, whenever `V_min * K ^ T ≤ init.den` we
    have `(q + p) ^ T * init.num ≤ q ^ T * init.den`. -/
theorem z_m04_nilbohr_mult_halting_invariant_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (P : NilBohrIterState → Prop) (init : NilBohrIterState) (hinitP : P init)
    (hvol : V_min * K ^ T ≤ init.den)
    (stepOracleP : ∀ st : NilBohrIterState, P st → V_min ≤ st.den →
      ∃ st' : NilBohrIterState, P st' ∧ nilBohrVolStep K st st' ∧ nilBohrMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases z_m04_build_nilbohr_trajectory_invariant_corrected K V_min hK P init hinitP
      (nilBohrMultStep p q) stepOracleP T hvol with ⟨seq, hseq0, _, _, hmult⟩
  have hhalt := nilBohr_multiplicative_path_corrected p q T seq hmult
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity & Sharpness Witnesses for All True & Corrected Theorems -/

/-- Non-vacuity and sharpness witness for `killerA_power_root_collapse`:
    with `K = 2` and `len = [16, 4, 2, 1, 1, ...]`, `len (s + 1) ^ 2 ≤ len s` holds for all `s`
    and round `t = 2` attains exact equality `len 2 ^ (2 ^ 2) = len 0` (`2 ^ 4 = 16`). -/
theorem nonvacuity_killerA_power_root_collapse :
    ∃ len : Nat → Nat,
      (∀ s, len (s + 1) ^ 2 ≤ len s) ∧
      len 2 ^ (2 ^ 2) = len 0 ∧
      len 0 = 16 := by
  let len : Nat → Nat := fun s =>
    if s = 0 then 16 else if s = 1 then 4 else if s = 2 then 2 else 1
  refine ⟨len, ?_, by decide, rfl⟩
  intro s
  match s with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | s + 3 =>
    have h2 : s + 3 ≠ 1 := by omega
    have h3 : s + 3 ≠ 2 := by omega
    have h6 : s + 3 + 1 ≠ 2 := by omega
    simp [len, h2, h3, h6]

/-- Non-vacuity and sharpness witness for `nilbohr_mult_volume_survival`:
    with `K = 2`, `t = 3`, and `vol s = 2 ^ (3 - s)` (`8 → 4 → 2 → 1`), exact equality
    `vol 0 = vol 3 * 2 ^ 3` holds. -/
theorem nonvacuity_nilbohr_mult_volume_survival :
    ∃ vol : Nat → Nat,
      (∀ s, s < 3 → vol s ≤ vol (s + 1) * 2) ∧
      vol 0 = vol 3 * 2 ^ 3 ∧
      vol 0 = 8 := by
  let vol : Nat → Nat := fun s => 2 ^ (3 - s)
  refine ⟨vol, ?_, by decide, rfl⟩
  intro s hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Non-vacuity and sharpness witness for `additive_upper_progress` and
    `killerB_additive_Kinv_rounds_lb`:
    with `K = 4, t = 3`, `1/4 → 2/4 → 3/4 → 4/4` attains exact equality `4 * (4 - 1) = 3 * 4`. -/
theorem nonvacuity_killerB_additive_Kinv_rounds_lb :
    ∃ (num den : Nat → Nat),
      (∀ s, s ≤ 3 → 0 < den s) ∧
      (∀ s, s < 3 → 4 * num (s + 1) * den s ≤ (4 * num s + den s) * den (s + 1)) ∧
      den 3 ≤ num 3 ∧
      4 * (den 0 - num 0) = 3 * den 0 := by
  refine ⟨fun s => s + 1, fun _ => 4, ?_, ?_, by decide, by decide⟩
  · intro _ _
    dsimp only
    decide
  · intro s _
    dsimp only
    omega

/-- Non-vacuity and sharpness witness for `add_density_progress` (`p = 1, q = 4, t = 3`) and
    `mult_density_progress` (`p = 1, q = 1, t = 2`). -/
theorem nonvacuity_add_and_mult_density_progress :
    (∃ (num den : Nat → Nat),
      (∀ s, s ≤ 3 → 0 < den s) ∧
      (∀ s, s < 3 → (4 * num s + 1 * den s) * den (s + 1) ≤ 4 * num (s + 1) * den s) ∧
      (4 * num 0 + 3 * 1 * den 0) * den 3 = 4 * num 3 * den 0) ∧
    (∃ (num den : Nat → Nat),
      (∀ s, s ≤ 2 → 0 < den s) ∧
      (∀ s, s < 2 → (1 + 1) * num s * den (s + 1) ≤ 1 * num (s + 1) * den s) ∧
      (1 + 1) ^ 2 * num 0 * den 2 = 1 ^ 2 * num 2 * den 0) := by
  constructor
  · refine ⟨fun s => s + 1, fun _ => 4, ?_, ?_, by decide⟩
    · intro _ _
      dsimp only
      decide
    · intro s _
      dsimp only
      omega
  · let num : Nat → Nat := fun s => if s = 0 then 1 else if s = 1 then 2 else 4
    let den : Nat → Nat := fun _ => 4
    refine ⟨num, den, ?_, ?_, by dsimp only [num, den]; decide⟩
    · intro _ _
      dsimp only [den]
      decide
    · intro s hs
      have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl <;> dsimp only [num, den] <;> decide

/-- Non-vacuity of the generic builder `z_m04_build_nilbohr_trajectory` for a feasible transition
    relation `P_inc` (non-decreasing density), illustrating that vacuity arises specifically when
    `P_inc` demands a strict positive density increment universally over all states. -/
theorem nonvacuity_z_m04_build_nilbohr_trajectory_generic :
    ∃ (init : NilBohrIterState) (P_inc : NilBohrIterState → NilBohrIterState → Prop),
      1 ≤ (2 : Nat) ∧
      2 * 2 ^ 2 ≤ init.den ∧
      (∀ st : NilBohrIterState, 2 ≤ st.den →
        ∃ st' : NilBohrIterState, st.den ≤ st'.den * 2 ∧ P_inc st st') := by
  let init : NilBohrIterState := ⟨1, 8, by decide, by decide⟩
  let P_inc : NilBohrIterState → NilBohrIterState → Prop :=
    fun st st' => st.num * st'.den ≤ st'.num * st.den
  refine ⟨init, P_inc, by decide, by simp [init], ?_⟩
  intro st _
  exact ⟨st, by omega, Nat.le_refl _⟩

/-- Non-vacuity and sharpness witness for `nilBohr_additive_path_corrected`,
    `nilBohr_multiplicative_path_corrected`, `z_m04_finite_path_polyadd_corrected`, and
    `z_m04_finite_path_mult_corrected`: the concrete 2-step trajectory `1/4 → 1/2 → 1/1` halves
    volume at each step (`K = 2`) while satisfying both additive (`p = 1, q = 4`) and
    multiplicative (`p = 1, q = 1`) positive increments and ending at full density `1`. -/
theorem nonvacuity_z_m04_finite_path_corrected :
    ∃ seq : Nat → NilBohrIterState,
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      (∀ s, s < 2 → nilBohrVolStep 2 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → nilBohrAddStep 1 4 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → nilBohrMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (seq 0).den = (seq 2).den * 2 ^ 2 ∧
      (1 + 1) ^ 2 * (seq 0).num = 1 ^ 2 * (seq 0).den := by
  let s0 : NilBohrIterState := ⟨1, 4, by decide, by decide⟩
  let s1 : NilBohrIterState := ⟨1, 2, by decide, by decide⟩
  let s2 : NilBohrIterState := ⟨1, 1, by decide, by decide⟩
  let seq : Nat → NilBohrIterState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, ?_, ?_, ?_, by decide, by decide⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrVolStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrAddStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrMultStep]

/-- Universal non-vacuity of `nilBohrBoundedAddOracle`: satisfiable for ALL `1 ≤ K`, `0 < q`,
    `V_min`, and arbitrarily large positive additive increments `p > 0` (in sharp contrast to raw
    `nilBohrAddOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_nilBohrBoundedAddOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    nilBohrBoundedAddOracle K V_min p q := by
  intro st _ hcap
  let st' : NilBohrIterState :=
    ⟨q * st.num + p * st.den, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · change st.den ≤ (q * st.den) * K
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega)
    have h2 : st.den * 1 ≤ st.den * (q * K) := Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = (q * st.den) * K := by grind
    omega
  · change (q * st.num + p * st.den) * (q * st.den) ≤ q * (q * st.num + p * st.den) * st.den
    have heq : (q * st.num + p * st.den) * (q * st.den) =
               q * (q * st.num + p * st.den) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Universal non-vacuity of `nilBohrBoundedMultOracle`: satisfiable for ALL `1 ≤ K`, `0 < q`,
    `V_min`, and arbitrarily large positive multiplicative increments `p > 0` (in sharp contrast to
    raw `nilBohrMultOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_nilBohrBoundedMultOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    nilBohrBoundedMultOracle K V_min p q := by
  intro st _ hcap
  let st' : NilBohrIterState :=
    ⟨(q + p) * st.num, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · change st.den ≤ (q * st.den) * K
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega)
    have h2 : st.den * 1 ≤ st.den * (q * K) := Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = (q * st.den) * K := by grind
    omega
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for BOTH `z_m04_nilbohr_polyadd_bounded_hits_ceiling_corrected`
    (`p = 1, q = 2, T = 2`) and `z_m04_nilbohr_mult_bounded_hits_ceiling_corrected`
    (`p = 1, q = 1, T = 2`) with `K = 2, V_min = 1` and `init = 3/4`. -/
theorem nonvacuity_z_m04_bounded_hits_ceiling :
    ∃ init : NilBohrIterState,
      1 ≤ (2 : Nat) ∧
      1 * 2 ^ 2 ≤ init.den ∧
      nilBohrBoundedAddOracle 2 1 1 2 ∧
      2 * init.den < 2 * init.num + 2 * 1 * init.den ∧
      nilBohrBoundedMultOracle 2 1 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num := by
  let init : NilBohrIterState := ⟨3, 4, by decide, by decide⟩
  exact ⟨init, by decide, by simp [init],
    nonvacuity_nilBohrBoundedAddOracle 2 1 1 2 (by decide) (by decide), by simp [init],
    nonvacuity_nilBohrBoundedMultOracle 2 1 1 1 (by decide) (by decide), by simp [init]⟩

/-- Concrete non-vacuity witness for BOTH `z_m04_nilbohr_polyadd_halting_invariant_corrected`
    (`p = 1, q = 8, T = 2`) and `z_m04_nilbohr_mult_halting_invariant_corrected`
    (`p = 1, q = 1, T = 2`) with `K = 2, V_min = 2`:
    the 4-state halving-volume chain `1/8 → 1/4 → 1/2 → 1/1` reaches full density at `den = 1 < 2`,
    below the volume threshold `V_min = 2`, making both positive-increment `P`-oracles jointly
    satisfiable with `P init` and `V_min * K ^ T = 8 ≤ init.den`. -/
theorem nonvacuity_z_m04_invariant_halting_corrected :
    ∃ (P : NilBohrIterState → Prop) (init : NilBohrIterState),
      1 ≤ (2 : Nat) ∧
      P init ∧
      2 * 2 ^ 2 ≤ init.den ∧
      (∀ st : NilBohrIterState, P st → 2 ≤ st.den →
        ∃ st' : NilBohrIterState, P st' ∧ nilBohrVolStep 2 st st' ∧ nilBohrAddStep 1 8 st st') ∧
      (∀ st : NilBohrIterState, P st → 2 ≤ st.den →
        ∃ st' : NilBohrIterState, P st' ∧ nilBohrVolStep 2 st st' ∧ nilBohrMultStep 1 1 st st') := by
  let s0 : NilBohrIterState := ⟨1, 8, by decide, by decide⟩
  let s1 : NilBohrIterState := ⟨1, 4, by decide, by decide⟩
  let s2 : NilBohrIterState := ⟨1, 2, by decide, by decide⟩
  let s3 : NilBohrIterState := ⟨1, 1, by decide, by decide⟩
  let P : NilBohrIterState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, by decide, Or.inl rfl, by simp [s0], ?_, ?_⟩
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, nilBohrVolStep],
        by simp [s0, s1, nilBohrAddStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, nilBohrVolStep],
        by simp [s1, s2, nilBohrAddStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, nilBohrVolStep],
        by simp [s2, s3, nilBohrAddStep]⟩
    · exfalso
      simp [s3] at hroom
  · intro st hP hroom
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, nilBohrVolStep],
        by simp [s0, s1, nilBohrMultStep]⟩
    · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, nilBohrVolStep],
        by simp [s1, s2, nilBohrMultStep]⟩
    · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, nilBohrVolStep],
        by simp [s2, s3, nilBohrMultStep]⟩
    · exfalso
      simp [s3] at hroom

end Erdos142.ZM04NilBohrMultiRound
