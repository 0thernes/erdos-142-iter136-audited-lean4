set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M099 — Finite Subset Averaging, `Z/NZ` 5-AP Majorant `L^2`-Transfer & `NilBohrFactor` Universal-Oracle Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `M04_NilBohr_RuzsaBypass_MajorantCore.lean` (Module 99, namespace `Erdos142.M04NilBohrRuzsaBypassMajorant`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (8 compilation errors across `nat_cs_1d`, `m04_structured_step_averaging_bypass`, and `m04_killers_abc_simultaneous_neutralization`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies all 8 original theorem statements of Module 99 verbatim, formally refutes its
mathematical defects in Part 3, and proves non-vacuous corrected multi-round halting theorems:

1. **Finite Sums, 1D `Nat` Cauchy–Schwarz & Subset Averaging (Part 1 — Verified Verbatim):**
   Unconditionally proves `natFinSum_congr`, `natFinSum_zero`, `natFinSum_mono`,
   `natFinSum_mul_right`, `nat_cs_1d`, and `m04_structured_step_averaging_bypass`:
   for any nonempty subset `D : Nat → Bool` on `{0, ..., N - 1}` and `T_step : Nat → Nat`,
   `C0 ≤ ∑_{d < N, D d} T_step d` implies `∃ d0 < N, D d0 = true ∧ C0 ≤ |D| * T_step d0`.
   Mathematically this is the elementary finite averaging / maximum principle over an arbitrary
   boolean predicate `D` (not a Nil-Bohr structure theorem or Ruzsa `k = 5` bypass).
2. **Finite `Z/NZ` 5-AP Weighted Count & Majorant `L^2`-Transfer Inequality (Part 2 — Verified Verbatim):**
   Unconditionally proves `m04_sparse_majorant_5ap_L2_transfer`: for every `N : Nat` and
   `f, ν : Nat → Nat` satisfying `∀ x < N, f x ≤ ν x`,
   `(T5_weighted N f)^2 ≤ (∑_{x < N} ν(x)^2) * (∑_{x < N} (dual5 N f x)^2)`,
   together with its indicator specialization `m04_sparse_majorant_5ap_L2_transfer_indicator_exact`.
   This is an unconditional consequence of 1D Cauchy–Schwarz and pointwise monotonicity `f ≤ ν`
   without `L^∞` bounds on `ν`; it does **not** establish a Green–Tao / relative Szemerédi
   transference theorem, Gowers `U^4` control, or any bound on `r_5(N)`.
3. **CRITICAL DEFECTS FOUND & FORMALLY REFUTED in Raw Part 3 (`NilBohrFactor` Universal Oracle & Unused `err` Field):**
   * **Defect 1 (Impossible Universal Density-Increment Oracle):** Raw
     `m04_killers_abc_simultaneous_neutralization` assumes an `oracle` quantifying universally over
     **all** `st : NilBohrFactor` with `V_min ≤ st.den`, demanding a successor `st'` satisfying
     `st.den ≤ st'.den * K` and `(q + p) * st.num * st'.den ≤ q * st'.num * st.den`.
     Because `NilBohrFactor` admits full-density states at every volume threshold
     (e.g. `⟨V_min + 1, V_min + 1, 0, _, _, _⟩`), and more generally every state above the sharp
     multiplicative ceiling `q * st.den < (q + p) * st.num`, NO valid successor `st'` with
     `st'.num ≤ st'.den` can exist whenever `0 < p`.
     Formally characterized and refuted in `defect_above_ceiling_no_mult_step`,
     `defect_full_density_mult_forces_p_zero`, `defect_nilBohrFactorOracle_forces_p_zero`,
     `defect_nilBohrFactorOracle_iff_p_eq_zero` (`nilBohrFactorOracle ↔ p = 0` for `1 ≤ K`),
     `defect_nilBohrFactorOracle_refuted`, `defect_raw_oracle_refuted`,
     `defect_p_eq_zero_conclusion_trivial`, and additive counterparts
     `defect_above_ceiling_no_add_step`, `defect_full_density_add_forces_p_zero`,
     `defect_nilBohrFactorAddOracle_iff_p_eq_zero`, `defect_nilBohrFactorAddOracle_refuted`,
     and `defect_no_universal_add_or_mult_oracle`.
     Consequently, while raw `m04_killers_abc_simultaneous_neutralization` is preserved and proved
     verbatim (as a valid implication), it is **vacuously true for every positive density increment
     `0 < p`** and collapses at `p = 0` to the trivial consequence `q ^ T * init.num ≤ q ^ T * init.den`
     of `init.hle`.
   * **Defect 2 (Decorative / Unused `err` Field — "Killer C" Disconnect):** Although the raw
     commentary claims majorant-controlled counting defect `err_s ≤ |B_s|` neutralizes "Killer C",
     neither `err` nor `herr` appears in the raw `oracle`, `hvol`, proof, or conclusion of
     `m04_killers_abc_simultaneous_neutralization` (`defect_err_field_decoupled_from_raw_step`),
     and Part 3 is completely uncoupled from Parts 1–2.
4. **Honest Non-Vacuous Repairs & Witnesses (Parts 4–5):**
   Provides four complementary non-vacuous replacements, each backed by explicit positive-step
   (`0 < p`) non-vacuity and sharpness witnesses:
   * **Explicit finite-path volume-survival & halting bounds**
     (`nilBohrFactor_multiplicative_path_corrected`, `nilBohrFactor_additive_path_corrected`,
     `m04_finite_path_halting_corrected`, `m04_finite_path_volume_floor_corrected`): deduce exact
     multi-round volume survival, volume-floor preservation, and multiplicative/additive density
     halting for any explicit `T`-step path with zero universal oracle premise.
   * **Error-coupled finite-path halting** (`nilBohrFactorGrossErrStep`,
     `nilBohrFactor_err_step_to_net_mult`, `m04_finite_path_error_coupled_corrected`): genuinely
     couples `NilBohrFactor.err` to the density increment by absorbing relative counting defects
     `E * st'.err ≤ st'.num` into a strictly positive net multiplicative step when `q < E * p_gross`,
     witnessed by a tight `T = 3` nonzero-error trajectory.
   * **Bounded-density universal step oracles & ceiling-hit dichotomy**
     (`nilBohrFactorBoundedMultOracle`, `nilBohrFactorBoundedAddOracle`,
     `m04_build_trajectory_bounded_mult_corrected`, `m04_killers_abc_bounded_hits_ceiling_corrected`,
     `m04_build_trajectory_bounded_add_corrected`, `m04_killers_abc_bounded_add_hits_ceiling_corrected`):
     guard the universal oracle by the exact achievable ceiling `(q + p) * st.num ≤ q * st.den`
     (resp. `q * st.num + p * st.den ≤ q * st.den`), universally satisfiable for every `1 ≤ K` and
     `0 < q`, and prove that dense initial states must exit above the ceiling at some round `t < T`
     while retaining `V_min ≤ (seq t).den`.
   * **Invariant-guarded (`P : NilBohrFactor → Prop`) multi-round halting**
     (`m04_build_trajectory_invariant_corrected`, `m04_killers_abc_invariant_corrected`): restrict
     the step oracle to states satisfying an explicit invariant `P`, verified non-vacuous for
     `p = 1 > 0` via a halving-volume chain whose full-density endpoint falls below `V_min`.

This module formalizes finite averaging, Cauchy–Schwarz majorant monotonicity on `Z/NZ`, and
abstract natural-number density/volume halting recursion only. It does **not** formalize Nil-Bohr
sets, Ruzsa sets, nilsequences, Gowers `U^4` norms, relative Szemerédi / Green–Tao transference,
any single-round `5`-AP density increment, or any asymptotic bound on `r_5(N)` or `r_k(N)`.
-/

namespace Erdos142.M04NilBohrRuzsaBypassMajorant

/-! ### Part 1: Finite Natural-Number Sums, 1D Cauchy–Schwarz & Subset Averaging (Verified Verbatim) -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

/-- Exact 1D Cauchy–Schwarz inequality over `Nat` (verified verbatim). -/
theorem nat_cs_1d (a b : Nat → Nat) :
    ∀ n, (natFinSum (fun i => a i * b i) n) * (natFinSum (fun i => a i * b i) n) <=
         (natFinSum (fun i => a i * a i) n) * (natFinSum (fun i => b i * b i) n)
  | 0 => by simp [natFinSum]
  | n + 1 => by
    have ih := nat_cs_1d a b n
    simp only [natFinSum]
    let S := natFinSum (fun i => a i * b i) n
    let A := natFinSum (fun i => a i * a i) n
    let B := natFinSum (fun i => b i * b i) n
    let x := a n
    let y := b n
    have hih : S * S <= A * B := ih
    have hcross : 2 * S * x * y <= A * (y * y) + B * (x * x) := by
      have hsq :
          (2 * S * x * y) * (2 * S * x * y) <=
          (A * (y * y) + B * (x * x)) * (A * (y * y) + B * (x * x)) := by
        have h1 : (2 * S * x * y) * (2 * S * x * y) = 4 * (S * S) * (x * x) * (y * y) := by grind
        have h2 := Nat.mul_le_mul_right (y * y)
          (Nat.mul_le_mul_right (x * x) (Nat.mul_le_mul_left 4 hih))
        have h3 : 4 * (A * B) * (x * x) * (y * y) <=
                  (A * (y * y) + B * (x * x)) * (A * (y * y) + B * (x * x)) := by
          let u := A * (y * y)
          let v := B * (x * x)
          have huv : 4 * (A * B) * (x * x) * (y * y) = 4 * u * v := by
            dsimp only [u, v]
            grind
          change 4 * (A * B) * (x * x) * (y * y) <= (u + v) * (u + v)
          rw [huv]
          match Nat.le_total u v with
          | Or.inl hle =>
            let d := v - u
            have hv : v = u + d := by omega
            have hid : (u + v) * (u + v) = 4 * u * v + d * d := by
              rw [hv]
              grind
            omega
          | Or.inr hle =>
            let d := u - v
            have hu : u = v + d := by omega
            have hid : (u + v) * (u + v) = 4 * u * v + d * d := by
              rw [hu]
              grind
            omega
        rw [h1]
        exact Nat.le_trans h2 h3
      by_cases hle : 2 * S * x * y <= A * (y * y) + B * (x * x)
      · exact hle
      · exfalso
        have hgt : A * (y * y) + B * (x * x) < 2 * S * x * y := by omega
        have hlt := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
    have hL : (S + x * y) * (S + x * y) = S * S + 2 * S * x * y + (x * x) * (y * y) := by grind
    have hR : (A + x * x) * (B + y * y) = A * B + (A * (y * y) + B * (x * x)) + (x * x) * (y * y) := by
      grind
    change (S + x * y) * (S + x * y) <= (A + x * x) * (B + y * y)
    rw [hL, hR]
    omega

/-- **ORIGINAL THEOREM 1 (Finite Subset Averaging / Maximum Principle — Verified Verbatim):**
    For any nonempty predicate `D : Nat → Bool` on `{0, ..., N - 1}` and any `T_step : Nat → Nat`,
    if `C0 ≤ ∑_{d < N, D d} T_step d`, then `∃ d0 < N, D d0 = true ∧ C0 ≤ |D| * T_step d0`.
    Note: this is the elementary discrete averaging principle over any nonempty finite subset `D`;
    it does not formalize Nil-Bohr sets or a Ruzsa `k = 5` bypass. -/
theorem m04_structured_step_averaging_bypass (N C0 : Nat) (D : Nat → Bool) (T_step : Nat → Nat)
    (hnonempty : 0 < natFinSum (fun d => if D d then 1 else 0) N)
    (hsum : C0 <= natFinSum (fun d => if D d then T_step d else 0) N) :
    ∃ d0, d0 < N ∧ D d0 = true ∧ C0 <= natFinSum (fun d => if D d then 1 else 0) N * T_step d0 := by
  have hmax : ∀ K, 0 < natFinSum (fun d => if D d then 1 else 0) K →
      ∃ d0, d0 < K ∧ D d0 = true ∧
        natFinSum (fun d => if D d then T_step d else 0) K <=
        natFinSum (fun d => if D d then 1 else 0) K * T_step d0 := by
    intro K
    induction K with
    | zero =>
      intro h
      simp [natFinSum] at h
    | succ q ih =>
      intro hpos
      simp only [natFinSum] at hpos ⊢
      cases hDq : D q
      · simp only [hDq, Bool.false_eq_true, ite_false, Nat.add_zero] at hpos ⊢
        match ih hpos with
        | ⟨d0, hd0, hD0, hle0⟩ => exact ⟨d0, by omega, hD0, hle0⟩
      · simp only [hDq, ite_true] at hpos ⊢
        by_cases hprev0 : natFinSum (fun d => if D d then 1 else 0) q = 0
        · have hz_all : ∀ d, d < q → D d = false := by
            intro d hd
            by_cases ht : D d = true
            · exfalso
              have hterm : ∀ n j, j < n →
                  (if D j then 1 else 0) <= natFinSum (fun i => if D i then 1 else 0) n := by
                intro n
                induction n with
                | zero =>
                  intro _ hj
                  omega
                | succ r ihr =>
                  intro j hj
                  simp only [natFinSum]
                  by_cases he : j = r
                  · subst he
                    omega
                  · have hprev := ihr j (by omega)
                    omega
              have h1 := hterm q d hd
              simp [ht, hprev0] at h1
            · cases hd' : D d
              · rfl
              · exact absurd hd' ht
          have hTz : natFinSum (fun d => if D d then T_step d else 0) q = 0 := by
            calc natFinSum (fun d => if D d then T_step d else 0) q
                = natFinSum (fun _ => 0) q :=
                  natFinSum_congr q (fun d hd => by simp [hz_all d hd])
              _ = 0 := natFinSum_zero q
          refine ⟨q, Nat.lt_succ_self q, hDq, ?_⟩
          rw [hTz, hprev0]
          simp
        · match ih (by omega) with
          | ⟨d0, hd0, hD0, hle0⟩ =>
            by_cases hcmp : T_step d0 <= T_step q
            · refine ⟨q, Nat.lt_succ_self q, hDq, ?_⟩
              have h1 := Nat.mul_le_mul_left (natFinSum (fun d => if D d then 1 else 0) q) hcmp
              rw [Nat.add_mul, Nat.one_mul]
              omega
            · refine ⟨d0, by omega, hD0, ?_⟩
              rw [Nat.add_mul, Nat.one_mul]
              omega
  match hmax N hnonempty with
  | ⟨d0, hd0, hD0, hle0⟩ => exact ⟨d0, hd0, hD0, Nat.le_trans hsum hle0⟩

/-! ### Part 2: Finite `Z/NZ` 5-AP Weighted Count & Majorant `L^2`-Transfer Inequality (Verified Verbatim) -/

def dual5 (N : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  natFinSum
    (fun d => f ((x + d) % N) * f ((x + 2 * d) % N) * f ((x + 3 * d) % N) * f ((x + 4 * d) % N)) N

def T5_weighted (N : Nat) (f : Nat → Nat) : Nat :=
  natFinSum (fun x => f x * dual5 N f x) N

/-- **ORIGINAL THEOREM 2 (Finite `Z/NZ` 5-AP Weighted Majorant `L^2`-Transfer Inequality — Verified Verbatim):**
    For every `N : Nat` and `f, ν : Nat → Nat` satisfying `∀ x < N, f x ≤ ν x`,
      `(T5_weighted N f)^2 ≤ (∑_{x < N} ν(x)^2) * (∑_{x < N} (dual5 N f x)^2)`.
    Unconditional consequence of 1D Cauchy–Schwarz and pointwise monotonicity `f ≤ ν`. -/
theorem m04_sparse_majorant_5ap_L2_transfer (N : Nat) (f ν : Nat → Nat)
    (hdom : ∀ x, x < N → f x <= ν x) :
    (T5_weighted N f) * (T5_weighted N f) <=
    natFinSum (fun x => ν x * ν x) N * natFinSum (fun x => dual5 N f x * dual5 N f x) N := by
  have hcs := nat_cs_1d f (dual5 N f) N
  have hL2 : natFinSum (fun x => f x * f x) N <= natFinSum (fun x => ν x * ν x) N :=
    natFinSum_mono N (fun x hx => Nat.mul_le_mul (hdom x hx) (hdom x hx))
  exact Nat.le_trans hcs (Nat.mul_le_mul_right _ hL2)

/-- Indicator specialization of `m04_sparse_majorant_5ap_L2_transfer` (`f = ν = 1_A`), giving
    `(T5_weighted N 1_A)^2 ≤ |A| * ∑_{x < N} (dual5 N 1_A x)^2`. -/
theorem m04_sparse_majorant_5ap_L2_transfer_indicator_exact (N : Nat) (A : Nat → Bool) :
    let indA : Nat → Nat := fun x => if A x then 1 else 0
    (T5_weighted N indA) * (T5_weighted N indA) ≤
      natFinSum indA N * natFinSum (fun x => dual5 N indA x * dual5 N indA x) N := by
  intro indA
  have h := m04_sparse_majorant_5ap_L2_transfer N indA indA (fun _ _ => Nat.le_refl _)
  have hsq : natFinSum (fun x => indA x * indA x) N = natFinSum indA N := by
    apply natFinSum_congr N
    intro x _
    dsimp only [indA]
    cases A x <;> decide
  rw [hsq] at h
  exact h

/-! ### Part 3: Original `NilBohrFactor` Halting Statement (Preserved Verbatim) & Formal Defect Refutations -/

structure NilBohrFactor where
  num    : Nat
  den    : Nat
  err    : Nat
  hpos   : 0 < den
  hle    : num <= den
  herr   : err <= den

/-- Single-round multiplicative volume survival relation `st.den ≤ st'.den * K`. -/
def nilBohrFactorVolStep (K : Nat) (st st' : NilBohrFactor) : Prop :=
  st.den ≤ st'.den * K

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def nilBohrFactorMultStep (p q : Nat) (st st' : NilBohrFactor) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def nilBohrFactorAddStep (p q : Nat) (st st' : NilBohrFactor) : Prop :=
  (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den

/-- Original unguarded universal multiplicative step oracle from raw Part 3.
    **DEFECT:** Impossible for every `0 < p` (see `defect_nilBohrFactorOracle_refuted`). -/
def nilBohrFactorOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrFactor, V_min ≤ st.den →
    ∃ st' : NilBohrFactor, nilBohrFactorVolStep K st st' ∧ nilBohrFactorMultStep p q st st'

/-- Additive counterpart of raw Part 3's unguarded universal step oracle.
    **DEFECT:** Impossible for every `0 < p` (see `defect_nilBohrFactorAddOracle_refuted`). -/
def nilBohrFactorAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrFactor, V_min ≤ st.den →
    ∃ st' : NilBohrFactor, nilBohrFactorVolStep K st st' ∧ nilBohrFactorAddStep p q st st'

/-- Multiplicative volume survival across `t` rounds: `vol s ≤ vol (s + 1) * K` implies
    `vol 0 ≤ vol t * K ^ t`. -/
theorem nilBohrFactor_vol_survival (vol : Nat → Nat) (K : Nat) :
    ∀ t, (∀ s, s < t → vol s ≤ vol (s + 1) * K) → vol 0 ≤ vol t * K ^ t
  | 0, _ => by simp
  | t + 1, hstep => by
    have ih := nilBohrFactor_vol_survival vol K t (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have h1 := Nat.mul_le_mul_right (K ^ t) hst
    have hp : vol (t + 1) * K * K ^ t = vol (t + 1) * K ^ (t + 1) := by
      rw [Nat.pow_succ]
      grind
    rw [hp] at h1
    exact Nat.le_trans ih h1

/-- Rational-free multiplicative density progress across `t` rounds. -/
theorem nilBohrFactor_mult_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s ≤ t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) ≤ q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t ≤ q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := nilBohrFactor_mult_progress num den p q t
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
              q ^ t * ((q + p) * num t * den (t + 1) * den 0) := by
      grind
    have hR : q ^ t * (q * num (t + 1) * den t * den 0) =
              (q ^ (t + 1) * num (t + 1) * den 0) * den t := by
      rw [Nat.pow_succ]
      grind
    rw [hL, hM] at h1
    rw [hR] at h2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hdt

/-- Rational-free additive density progress across `t` rounds. -/
theorem nilBohrFactor_add_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s ≤ t → 0 < den s) →
      (∀ s, s < t → (q * num s + p * den s) * den (s + 1) ≤ q * num (s + 1) * den s) →
      (q * num 0 + t * p * den 0) * den t ≤ q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := nilBohrFactor_add_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t ≤
                 (q * num (t + 1) * den 0) * den t := by
      have hm1 : ((q * num 0 + (t + 1) * p * den 0) * den (t + 1)) * den t =
                 ((q * num 0 + t * p * den 0) * den t) * den (t + 1) +
                 (p * den t * den (t + 1)) * den 0 := by grind
      have hm2 : (q * num t * den 0) * den (t + 1) + (p * den t * den (t + 1)) * den 0 =
                 ((q * num t + p * den t) * den (t + 1)) * den 0 := by grind
      have hm3 : (q * num (t + 1) * den t) * den 0 =
                 (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-- **ORIGINAL THEOREM 3 (Preserved Verbatim from Raw Part 3):**
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`, AND `err` FIELD UNUSED):**
    The universal `oracle` premise quantifies over every `st : NilBohrFactor` with `V_min ≤ st.den`,
    including the full-density state `⟨V_min + 1, V_min + 1, 0, _, _, _⟩`, which forces `p = 0`
    (`defect_raw_oracle_refuted`, `defect_nilBohrFactorOracle_iff_p_eq_zero`). Consequently this
    implication is vacuously true for every positive increment `0 < p` and collapses at `p = 0` to
    the trivial consequence `q ^ T * init.num ≤ q ^ T * init.den` of `init.hle`
    (`defect_p_eq_zero_conclusion_trivial`). Moreover, `err` and `herr` are never used anywhere in
    `oracle`, `hvol`, the proof, or the conclusion (`defect_err_field_decoupled_from_raw_step`).
    See Part 4 for the non-vacuous corrected and error-coupled theorems. -/
theorem m04_killers_abc_simultaneous_neutralization (K V_min p q T : Nat) (hK : 1 <= K)
    (init : NilBohrFactor) (hvol : V_min * K ^ T <= init.den)
    (oracle : ∀ st : NilBohrFactor, V_min <= st.den →
      ∃ st' : NilBohrFactor, st.den <= st'.den * K ∧ (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  have hbuild : ∀ t, V_min * K ^ t <= init.den →
      ∃ seq : Nat → NilBohrFactor, seq 0 = init ∧
        (∀ s, s < t → (seq s).den <= (seq (s + 1)).den * K) ∧
        (∀ s, s < t → (q + p) * (seq s).num * (seq (s + 1)).den <= q * (seq (s + 1)).num * (seq s).den) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => init, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      have hmono : K ^ r <= K ^ (r + 1) := by
        rw [Nat.pow_succ]
        have hmul := Nat.mul_le_mul_left (K ^ r) hK
        simp only [Nat.mul_one] at hmul
        exact hmul
      have hprev : V_min * K ^ r <= init.den :=
        Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hr
      match ih hprev with
      | ⟨seq, h0, hret, hinc⟩ =>
        have hs := nilBohrFactor_vol_survival (fun s => (seq s).den) K r hret
        rw [h0] at hs
        have hroom : V_min <= (seq r).den :=
          Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hs) (Nat.pow_pos (by omega))
        match oracle (seq r) hroom with
        | ⟨st', hnv, hni⟩ =>
          let seq' : Nat → NilBohrFactor := fun s => if s <= r then seq s else st'
          refine ⟨seq', by simp [seq', h0], ?_, ?_⟩
          · intro s hs'
            by_cases hlt : s < r
            · have e1 : s <= r := by omega
              have e2 : s + 1 <= r := by omega
              simp [seq', e1, e2]
              exact hret s hlt
            · have he : s = r := by omega
              subst he
              simp [seq', Nat.not_succ_le_self]
              exact hnv
          · intro s hs'
            by_cases hlt : s < r
            · have e1 : s <= r := by omega
              have e2 : s + 1 <= r := by omega
              simp [seq', e1, e2]
              exact hinc s hlt
            · have he : s = r := by omega
              subst he
              simp [seq', Nat.not_succ_le_self]
              exact hni
  match hbuild T hvol with
  | ⟨seq, h0, _, hinc⟩ =>
    have hprog := nilBohrFactor_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc
    have htop : q ^ T * (seq T).num * (seq 0).den <= (q ^ T * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
      have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [h0] at hres
    exact hres

/-! #### Formal Defect Refutations for Raw Part 3 -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative step `st → st'` between `NilBohrFactor`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state whose density strictly exceeds
    `q / (q + p)` (in particular, no full-density state when `0 < p`) admits a multiplicative
    successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : NilBohrFactor)
    (hstep : nilBohrFactorMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Multiplicative Step Forces `p = 0`):** -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : NilBohrFactor)
    (hfull : st.num = st.den) (hstep : nilBohrFactorMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Unconditional Universal Oracle Collapse):**
    Even without assuming `1 ≤ K`, the raw universal oracle `nilBohrFactorOracle K V_min p q`
    forces `p = 0` via the full-density state `⟨V_min + 1, V_min + 1, 0, _, _, _⟩`. -/
theorem defect_nilBohrFactorOracle_forces_p_zero (K V_min p q : Nat)
    (horacle : nilBohrFactorOracle K V_min p q) :
    p = 0 := by
  let stFull : NilBohrFactor :=
    ⟨V_min + 1, V_min + 1, 0, Nat.succ_pos V_min, Nat.le_refl _, Nat.zero_le _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
  exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult

/-- **DEFECT CHARACTERIZATION 1 (Exact `OracleCases.factor_99` Equivalence):**
    For all `K V_min p q : Nat` with `1 ≤ K`, the universal multiplicative oracle of raw M099
    holds if and only if `p = 0` (zero density increment). -/
theorem defect_nilBohrFactorOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    nilBohrFactorOracle K V_min p q ↔ p = 0 := by
  constructor
  · exact defect_nilBohrFactorOracle_forces_p_zero K V_min p q
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    exact ⟨st, hvol, by simp [nilBohrFactorMultStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 1 (Universal Multiplicative Oracle Refuted for Every `0 < p`):** -/
theorem defect_nilBohrFactorOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ nilBohrFactorOracle K V_min p q := by
  intro horacle
  have h0 : p = 0 := defect_nilBohrFactorOracle_forces_p_zero K V_min p q horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Exact Literal `oracle` Premise of Raw Theorem 3 Refuted):**
    For every `K V_min p q : Nat` with `0 < p`, the literal `oracle` hypothesis of raw
    `m04_killers_abc_simultaneous_neutralization` is unconditionally false. -/
theorem defect_raw_oracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : NilBohrFactor, V_min <= st.den →
      ∃ st' : NilBohrFactor,
        st.den <= st'.den * K ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :=
  defect_nilBohrFactorOracle_refuted K V_min p q hp

/-- **DEFECT COMPLETENESS (Unique Satisfiable Case `p = 0` Is Trivial):**
    At `p = 0`, the conclusion of raw `m04_killers_abc_simultaneous_neutralization` degenerates to
    an unconditional consequence of `init.hle` requiring neither `oracle` nor `hvol`. -/
theorem defect_p_eq_zero_conclusion_trivial (q T : Nat) (init : NilBohrFactor) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den := by
  simpa using Nat.mul_le_mul_left (q ^ T) init.hle

/-- **DEFECT OBSTRUCTION 4 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `NilBohrFactor`s forces
    `q * st.num + p * st.den ≤ q * st.den`. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : NilBohrFactor)
    (hstep : nilBohrFactorAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 5 (Full-Density Additive Step Forces `p = 0`):** -/
theorem defect_full_density_add_forces_p_zero (p q : Nat) (st st' : NilBohrFactor)
    (hfull : st.num = st.den) (hstep : nilBohrFactorAddStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_add_step p q st st' hstep
  rw [hfull] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT CHARACTERIZATION 2 (Universal Additive Oracle Equivalence):**
    For `1 ≤ K`, the universal additive oracle `nilBohrFactorAddOracle` holds iff `p = 0`. -/
theorem defect_nilBohrFactorAddOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    nilBohrFactorAddOracle K V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : NilBohrFactor :=
      ⟨V_min + 1, V_min + 1, 0, Nat.succ_pos V_min, Nat.le_refl _, Nat.zero_le _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
    exact defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    exact ⟨st, hvol, by simp [nilBohrFactorAddStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 3 (Universal Additive Oracle Refuted for Every `0 < p`):** -/
theorem defect_nilBohrFactorAddOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ nilBohrFactorAddOracle K V_min p q := by
  intro horacle
  let stFull : NilBohrFactor :=
    ⟨V_min + 1, V_min + 1, 0, Nat.succ_pos V_min, Nat.le_refl _, Nat.zero_le _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
  have h0 : p = 0 := defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  omega

/-- **FORMAL DEFECT REFUTATION 4 (Simultaneous Refutation of Both Universal Oracles):** -/
theorem defect_no_universal_add_or_mult_oracle (K V_min p q : Nat) (hp : 0 < p) :
    ¬ nilBohrFactorAddOracle K V_min p q ∧ ¬ nilBohrFactorOracle K V_min p q :=
  ⟨defect_nilBohrFactorAddOracle_refuted K V_min p q hp,
   defect_nilBohrFactorOracle_refuted K V_min p q hp⟩

/-- **DEFECT CHARACTERIZATION 3 ("Killer C" Disconnect — `err` Field Unused in Raw Step Predicates):**
    Replacing `st.err` and `st'.err` by arbitrary values `e1 ≤ st.den` and `e2 ≤ st'.den`
    (including maximal error `e1 = st.den`, `e2 = st'.den`) leaves both raw step predicates
    `nilBohrFactorVolStep` and `nilBohrFactorMultStep` completely unchanged. -/
theorem defect_err_field_decoupled_from_raw_step (K p q : Nat) (st st' : NilBohrFactor)
    (e1 : Nat) (he1 : e1 ≤ st.den) (e2 : Nat) (he2 : e2 ≤ st'.den) :
    (nilBohrFactorVolStep K st st' ↔
      nilBohrFactorVolStep K ⟨st.num, st.den, e1, st.hpos, st.hle, he1⟩
        ⟨st'.num, st'.den, e2, st'.hpos, st'.hle, he2⟩) ∧
    (nilBohrFactorMultStep p q st st' ↔
      nilBohrFactorMultStep p q ⟨st.num, st.den, e1, st.hpos, st.hle, he1⟩
        ⟨st'.num, st'.den, e2, st'.hpos, st'.hle, he2⟩) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ### Part 4: Honestly Repaired Multi-Round Theorems (Finite-Path, Error-Coupled, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Multi-Round Theorems (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Pure Finite-Path Multiplicative Density Halting):**
    Any explicit `T`-step multiplicative density-increment path `seq : Nat → NilBohrFactor` obeys
    `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`, with zero universal oracle premise. -/
theorem nilBohrFactor_multiplicative_path_corrected (p q T : Nat) (seq : Nat → NilBohrFactor)
    (hmult : ∀ s, s < T → nilBohrFactorMultStep p q (seq s) (seq (s + 1))) :
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  have hprog := nilBohrFactor_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult
  have htop : q ^ T * (seq T).num * (seq 0).den ≤ (q ^ T * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
    have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos

/-- **CORRECTED THEOREM A2 (Pure Finite-Path Additive Density Halting):**
    Any explicit `T`-step additive density-increment path `seq : Nat → NilBohrFactor` obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and `T * p ≤ q`. -/
theorem nilBohrFactor_additive_path_corrected (p q T : Nat) (seq : Nat → NilBohrFactor)
    (hadd : ∀ s, s < T → nilBohrFactorAddStep p q (seq s) (seq (s + 1))) :
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hprog := nilBohrFactor_add_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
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

/-- **CORRECTED THEOREM A3 (Coupled Finite-Path Volume-Survival & Multiplicative Halting):**
    For any explicit `T`-step trajectory satisfying per-round volume survival `nilBohrFactorVolStep K`
    and multiplicative increment `nilBohrFactorMultStep p q`, every round `s ≤ T` satisfies
    `(seq 0).den ≤ (seq s).den * K ^ s` AND `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`. -/
theorem m04_finite_path_halting_corrected (K p q T : Nat) (seq : Nat → NilBohrFactor)
    (hvol : ∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → nilBohrFactorMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    exact nilBohrFactor_vol_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))
  · exact nilBohrFactor_multiplicative_path_corrected p q T seq hmult

/-- **CORRECTED THEOREM A4 (Finite-Path Volume-Floor Preservation):**
    Along any explicit `T`-step trajectory satisfying `nilBohrFactorVolStep K` with `1 ≤ K` and
    initial budget `V_min * K ^ T ≤ (seq 0).den`, every round `s ≤ T` obeys `V_min ≤ (seq s).den`. -/
theorem m04_finite_path_volume_floor_corrected (K V_min T : Nat) (hK : 1 ≤ K)
    (seq : Nat → NilBohrFactor)
    (hbudget : V_min * K ^ T ≤ (seq 0).den)
    (hvol : ∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1))) :
    ∀ s, s ≤ T → V_min ≤ (seq s).den := by
  intro s hs
  have hsurv := nilBohrFactor_vol_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))
  have hpow_le : K ^ s ≤ K ^ T := Nat.pow_le_pow_right (by omega) hs
  have hprev : V_min * K ^ s ≤ (seq 0).den :=
    Nat.le_trans (Nat.mul_le_mul_left V_min hpow_le) hbudget
  have hpos : 0 < K ^ s := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos

/-! #### Repair B: Genuine Error-Coupled Finite-Path Halting (Coupling `NilBohrFactor.err`) -/

/-- Gross multiplicative density step perturbed by the successor's counting defect `st'.err`:
    `(q + p_gross) * st.num * st'.den ≤ q * (st'.num + st'.err) * st.den`. -/
def nilBohrFactorGrossErrStep (p_gross q : Nat) (st st' : NilBohrFactor) : Prop :=
  (q + p_gross) * st.num * st'.den ≤ q * (st'.num + st'.err) * st.den

/-- **CORRECTED THEOREM B1 (Single-Round Counting-Defect Absorption):**
    If a step achieves gross multiplicative increment `(q + p_gross) / q` up to counting defect
    `st'.err` (`nilBohrFactorGrossErrStep p_gross q st st'`) AND the relative defect satisfies
    `E * st'.err ≤ st'.num` with `q ≤ E * p_gross`, then the true (error-free) density achieves
    a net multiplicative increment `nilBohrFactorMultStep (E * p_gross - q) (q * (E + 1)) st st'`,
    which is strictly positive whenever `q < E * p_gross`. -/
theorem nilBohrFactor_err_step_to_net_mult (p_gross q E : Nat) (hnet : q ≤ E * p_gross)
    (st st' : NilBohrFactor)
    (hgross : nilBohrFactorGrossErrStep p_gross q st st')
    (herr : E * st'.err ≤ st'.num) :
    nilBohrFactorMultStep (E * p_gross - q) (q * (E + 1)) st st' := by
  unfold nilBohrFactorMultStep
  have hqnet : q * (E + 1) + (E * p_gross - q) = E * (q + p_gross) := by
    have hmul : q * (E + 1) = E * q + q := by grind
    have hmul2 : E * (q + p_gross) = E * q + E * p_gross := by grind
    omega
  rw [hqnet]
  have h1 := Nat.mul_le_mul_left E hgross
  have hL : E * ((q + p_gross) * st.num * st'.den) = E * (q + p_gross) * st.num * st'.den := by
    grind
  have hR1 : E * (q * (st'.num + st'.err) * st.den) =
             q * (E * st'.num + E * st'.err) * st.den := by
    grind
  have h2 : E * st'.num + E * st'.err ≤ (E + 1) * st'.num := by
    have hmul : (E + 1) * st'.num = E * st'.num + st'.num := by grind
    omega
  have h3 := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q h2)
  have hR2 : q * ((E + 1) * st'.num) * st.den = q * (E + 1) * st'.num * st.den := by grind
  rw [hL, hR1] at h1
  rw [hR2] at h3
  exact Nat.le_trans h1 h3

/-- **CORRECTED THEOREM B2 (Error-Coupled Finite-Path Multi-Round Halting):**
    Along any explicit `T`-step trajectory satisfying volume survival `nilBohrFactorVolStep K`,
    gross defect-perturbed increment `nilBohrFactorGrossErrStep p_gross q`, and relative counting
    defect control `E * (seq (s + 1)).err ≤ (seq (s + 1)).num` with `q ≤ E * p_gross`, every round
    `s ≤ T` satisfies `(seq 0).den ≤ (seq s).den * K ^ s` AND the initial density obeys the exact
    error-adjusted halting bound `(E * (q + p_gross)) ^ T * (seq 0).num ≤ (q * (E + 1)) ^ T * (seq 0).den`. -/
theorem m04_finite_path_error_coupled_corrected (K p_gross q E T : Nat) (hnet : q ≤ E * p_gross)
    (seq : Nat → NilBohrFactor)
    (hvol : ∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1)))
    (hgross : ∀ s, s < T → nilBohrFactorGrossErrStep p_gross q (seq s) (seq (s + 1)))
    (herr : ∀ s, s < T → E * (seq (s + 1)).err ≤ (seq (s + 1)).num) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    (E * (q + p_gross)) ^ T * (seq 0).num ≤ (q * (E + 1)) ^ T * (seq 0).den := by
  have hmult : ∀ s, s < T →
      nilBohrFactorMultStep (E * p_gross - q) (q * (E + 1)) (seq s) (seq (s + 1)) :=
    fun s hs => nilBohrFactor_err_step_to_net_mult p_gross q E hnet (seq s) (seq (s + 1))
      (hgross s hs) (herr s hs)
  have hmain := m04_finite_path_halting_corrected K (E * p_gross - q) (q * (E + 1)) T seq hvol hmult
  have hqnet : q * (E + 1) + (E * p_gross - q) = E * (q + p_gross) := by
    have hmul : q * (E + 1) = E * q + q := by grind
    have hmul2 : E * (q + p_gross) = E * q + E * p_gross := by grind
    omega
  rw [hqnet] at hmain
  exact hmain

/-! #### Repair C: Bounded-Density Universal Step Oracles & Ceiling-Hit Dichotomy -/

/-- Bounded-density multiplicative step oracle: requires a density jump by factor `(q + p) / q`
    only on states with volume `V_min ≤ st.den` AND below the exact achievable ceiling
    `(q + p) * st.num ≤ q * st.den`. Satisfiable for every `1 ≤ K` and `0 < q` (see
    `nonvacuity_nilBohrFactorBoundedMultOracle`). -/
def nilBohrFactorBoundedMultOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrFactor,
    V_min ≤ st.den →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : NilBohrFactor, nilBohrFactorVolStep K st st' ∧ nilBohrFactorMultStep p q st st'

/-- Bounded-density additive step oracle: requires an additive density jump `+ p / q` only on
    states with volume `V_min ≤ st.den` AND below the exact achievable ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `1 ≤ K` and `0 < q` (see
    `nonvacuity_nilBohrFactorBoundedAddOracle`). -/
def nilBohrFactorBoundedAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : NilBohrFactor,
    V_min ≤ st.den →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : NilBohrFactor, nilBohrFactorVolStep K st st' ∧ nilBohrFactorAddStep p q st st'

/-- **CORRECTED THEOREM C1 (Bounded-Density Multiplicative Trajectory Dichotomy):**
    Given `1 ≤ K`, `init : NilBohrFactor`, a `nilBohrFactorBoundedMultOracle`, and initial budget
    `V_min * K ^ T ≤ init.den`, EITHER:
    (1) a full `T`-step trajectory exists (hence `(q + p) ^ T * init.num ≤ q ^ T * init.den`), OR
    (2) at some round `t < T`, a `t`-step trajectory reaches a state `seq t` still satisfying
        `V_min ≤ (seq t).den` whose density strictly exceeds the multiplicative ceiling `q / (q + p)`
        (`q * (seq t).den < (q + p) * (seq t).num`). -/
theorem m04_build_trajectory_bounded_mult_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : NilBohrFactor) (oracle : nilBohrFactorBoundedMultOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → NilBohrFactor,
        seq 0 = init ∧
        (∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → nilBohrFactorMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → NilBohrFactor,
        seq 0 = init ∧
        (∀ s, s < t → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → nilBohrFactorMultStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hmult⟩ | ⟨t, ht, seq, hseq0, hret, hmult, hroom, hhi⟩
    · have hsurv := nilBohrFactor_vol_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_mult⟩
        let seq' : Nat → NilBohrFactor := fun s => if s ≤ T then seq s else st_next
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

/-- **CORRECTED THEOREM C2 (Bounded-Density Multiplicative Ceiling Exit):**
    If `init` satisfies `q ^ T * init.den < (q + p) ^ T * init.num` and `V_min * K ^ T ≤ init.den`
    with `1 ≤ K`, then any `nilBohrFactorBoundedMultOracle` MUST produce a state `seq t` at some
    round `t < T` with `V_min ≤ (seq t).den` and density strictly exceeding `q / (q + p)`. -/
theorem m04_killers_abc_bounded_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : NilBohrFactor) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : nilBohrFactorBoundedMultOracle K V_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → NilBohrFactor,
      seq 0 = init ∧
      (∀ s, s < t → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → nilBohrFactorMultStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hmult⟩ | hhit
  · exfalso
    have hhalt := nilBohrFactor_multiplicative_path_corrected p q T seq hmult
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-- **CORRECTED THEOREM C3 (Bounded-Density Additive Trajectory Dichotomy):** -/
theorem m04_build_trajectory_bounded_add_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : NilBohrFactor) (oracle : nilBohrFactorBoundedAddOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → NilBohrFactor,
        seq 0 = init ∧
        (∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → nilBohrFactorAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → NilBohrFactor,
        seq 0 = init ∧
        (∀ s, s < t → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → nilBohrFactorAddStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hadd⟩ | ⟨t, ht, seq, hseq0, hret, hadd, hroom, hhi⟩
    · have hsurv := nilBohrFactor_vol_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_add⟩
        let seq' : Nat → NilBohrFactor := fun s => if s ≤ T then seq s else st_next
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

/-- **CORRECTED THEOREM C4 (Bounded-Density Additive Ceiling Exit):** -/
theorem m04_killers_abc_bounded_add_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : NilBohrFactor) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : nilBohrFactorBoundedAddOracle K V_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → NilBohrFactor,
      seq 0 = init ∧
      (∀ s, s < t → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → nilBohrFactorAddStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (nilBohrFactor_additive_path_corrected p q T seq hadd).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair D: Invariant-Guarded (`P : NilBohrFactor → Prop`) Multi-Round Halting Engine -/

/-- **CORRECTED THEOREM D1 (Invariant-Guarded Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : NilBohrFactor → Prop`
    eliminates the full-density contradiction while building a `P`-preserving `T`-step trajectory
    whenever `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem m04_build_trajectory_invariant_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (P : NilBohrFactor → Prop) (init : NilBohrFactor) (hinitP : P init)
    (stepOracleP : ∀ st : NilBohrFactor,
      P st →
      V_min ≤ st.den →
      ∃ st' : NilBohrFactor,
        P st' ∧ nilBohrFactorVolStep K st st' ∧ nilBohrFactorMultStep p q st st') :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      ∃ seq : Nat → NilBohrFactor,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → nilBohrFactorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → nilBohrFactorMultStep p q (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases m04_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
      stepOracleP T hprev with ⟨seq, hseq0, hP, hret, hmult⟩
    have hsurv := nilBohrFactor_vol_survival (fun s => (seq s).den) K T hret
    rw [hseq0] at hsurv
    have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
    have hroom : V_min ≤ (seq T).den :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_vol, hnext_mult⟩
    let seq' : Nat → NilBohrFactor := fun s => if s ≤ T then seq s else st_next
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
        exact hmult s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_mult

/-- **CORRECTED THEOREM D2 (Invariant-Guarded Multi-Round Halting Theorem):**
    Drop-in non-vacuous replacement for raw `m04_killers_abc_simultaneous_neutralization`:
    for any invariant `P` satisfied by `init` and preserved by `stepOracleP`, whenever `1 ≤ K`
    and `V_min * K ^ T ≤ init.den`, we have `(q + p) ^ T * init.num ≤ q ^ T * init.den`. -/
theorem m04_killers_abc_invariant_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (P : NilBohrFactor → Prop) (init : NilBohrFactor) (hinitP : P init)
    (hvol : V_min * K ^ T ≤ init.den)
    (stepOracleP : ∀ st : NilBohrFactor,
      P st →
      V_min ≤ st.den →
      ∃ st' : NilBohrFactor,
        P st' ∧ nilBohrFactorVolStep K st st' ∧ nilBohrFactorMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases m04_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
    stepOracleP T hvol with ⟨seq, hseq0, _, _, hmult⟩
  have hhalt := nilBohrFactor_multiplicative_path_corrected p q T seq hmult
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Concrete Non-Vacuity & Sharpness Witnesses (Parts 1, 2 & 4) -/

/-- Concrete witness for `m04_structured_step_averaging_bypass` on `N = 5`, `D = {1, 3, 4}` (`|D| = 3`)
    with non-`D` entries `0, 2` holding large ignored weights (`100`), plus an exact-equality case
    where `T_step` is constant `5` on `D` (`15 = 3 * 5`). -/
theorem nonvacuity_m04_structured_step_averaging_bypass :
    let D : Nat → Bool := fun d => d == 1 || d == 3 || d == 4
    let T_step : Nat → Nat := fun d =>
      if d = 1 then 2 else if d = 3 then 5 else if d = 4 then 8 else 100
    natFinSum (fun d => if D d then 1 else 0) 5 = 3 ∧
    natFinSum (fun d => if D d then T_step d else 0) 5 = 15 ∧
    (∃ d0, d0 < 5 ∧ D d0 = true ∧
      15 ≤ natFinSum (fun d => if D d then 1 else 0) 5 * T_step d0) ∧
    (∀ d0, d0 < 5 → D d0 = true →
      natFinSum (fun d => if D d then 5 else 0) 5 =
        natFinSum (fun d => if D d then 1 else 0) 5 * 5) := by
  refine ⟨by decide, by decide, ⟨4, by decide, by decide, by decide⟩, ?_⟩
  intro _ _ _
  decide

/-- Concrete `Z/7Z` and `Z/5Z` witnesses for `m04_sparse_majorant_5ap_L2_transfer`:
    (1) on `Z/7Z`, non-constant strict majorant `ν(x) = x + 1` dominating `f = 1_{0,1,2,3,4}`
        (which contains both trivial and nontrivial 5-APs `(0,1,2,3,4)` and `(4,3,2,1,0)`), with
        exact counts `T5_weighted 7 f = 7`, `∑ ν^2 = 140`, `∑ (dual5 7 f)^2 = 19`, `49 ≤ 2660`;
    (2) exact equality on the constant function `f = ν = 1` over `Z/5Z`:
        `(T5_weighted 5 1)^2 = 625 = 5 * 125`. -/
theorem nonvacuity_m04_sparse_majorant_5ap_L2_transfer_Z7_and_Z5 :
    let f : Nat → Nat := fun x =>
      if x == 0 || x == 1 || x == 2 || x == 3 || x == 4 then 1 else 0
    let ν : Nat → Nat := fun x => x + 1
    (∀ x, x < 7 → f x ≤ ν x) ∧
    T5_weighted 7 f = 7 ∧
    natFinSum (fun x => ν x * ν x) 7 = 140 ∧
    natFinSum (fun x => dual5 7 f x * dual5 7 f x) 7 = 19 ∧
    T5_weighted 5 (fun _ => 1) * T5_weighted 5 (fun _ => 1) =
      natFinSum (fun _ => (1 : Nat) * 1) 5 *
        natFinSum (fun x => dual5 5 (fun _ => 1) x * dual5 5 (fun _ => 1) x) 5 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro x hx
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Concrete 2-step positive-increment finite-path witness (`4/16 → 4/8 → 4/4`, `K = 2, V_min = 4,
    p = 1, q = 1, T = 2`) attaining exact equality in both volume survival (`16 = 4 * 2^2`) and
    multiplicative halting (`(1 + 1)^2 * 4 = 1^2 * 16`). -/
theorem nonvacuity_nilBohrFactor_finite_path_corrected :
    ∃ seq : Nat → NilBohrFactor,
      (seq 0).num = 4 ∧ (seq 0).den = 16 ∧
      4 * 2 ^ 2 ≤ (seq 0).den ∧
      (∀ s, s < 2 → nilBohrFactorVolStep 2 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → nilBohrFactorMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (1 + 1) ^ 2 * (seq 0).num = 1 ^ 2 * (seq 0).den := by
  let s0 : NilBohrFactor := ⟨4, 16, 0, by decide, by decide, by decide⟩
  let s1 : NilBohrFactor := ⟨4, 8, 0, by decide, by decide, by decide⟩
  let s2 : NilBohrFactor := ⟨4, 4, 0, by decide, by decide, by decide⟩
  let seq : Nat → NilBohrFactor := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, by decide, ?_, ?_, by decide⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrFactorVolStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrFactorMultStep]

/-- Concrete 2-step witness simultaneously attaining positive additive (`+1/4`) and multiplicative
    (`2x`) density increments (`1/4 → 2/4 → 4/4`). -/
theorem nonvacuity_nilBohrFactor_attainable_add_and_mult_steps :
    ∃ seq : Nat → NilBohrFactor,
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      (∀ s, s < 2 → nilBohrFactorAddStep 1 4 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → nilBohrFactorMultStep 1 1 (seq s) (seq (s + 1))) := by
  let s0 : NilBohrFactor := ⟨1, 4, 0, by decide, by decide, by decide⟩
  let s1 : NilBohrFactor := ⟨2, 4, 0, by decide, by decide, by decide⟩
  let s2 : NilBohrFactor := ⟨4, 4, 0, by decide, by decide, by decide⟩
  let seq : Nat → NilBohrFactor := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, ?_, ?_⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrFactorAddStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, nilBohrFactorMultStep]

/-- Concrete 3-step nonzero-error witness for `m04_finite_path_error_coupled_corrected`
    (`K = 2, p_gross = 2, q = 1, E = 2, T = 3`): the chain
    `⟨2, 16, 1⟩ → ⟨2, 8, 1⟩ → ⟨2, 4, 1⟩ → ⟨2, 2, 1⟩` has strictly positive defect `err = 1` at
    every round, satisfies tight gross steps and tight relative error control `2 * err = num`,
    and attains exact equality in the error-adjusted halting bound `6^3 * 2 = 432 = 3^3 * 16`. -/
theorem nonvacuity_m04_error_coupled_finite_path_corrected :
    ∃ seq : Nat → NilBohrFactor,
      (∀ s, s ≤ 3 → 0 < (seq s).err) ∧
      (∀ s, s < 3 → nilBohrFactorVolStep 2 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 3 → nilBohrFactorGrossErrStep 2 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 3 → 2 * (seq (s + 1)).err ≤ (seq (s + 1)).num) ∧
      (2 * (1 + 2)) ^ 3 * (seq 0).num = (1 * (2 + 1)) ^ 3 * (seq 0).den := by
  let s0 : NilBohrFactor := ⟨2, 16, 1, by decide, by decide, by decide⟩
  let s1 : NilBohrFactor := ⟨2, 8, 1, by decide, by decide, by decide⟩
  let s2 : NilBohrFactor := ⟨2, 4, 1, by decide, by decide, by decide⟩
  let s3 : NilBohrFactor := ⟨2, 2, 1, by decide, by decide, by decide⟩
  let seq : Nat → NilBohrFactor :=
    fun s => if s = 0 then s0 else if s = 1 then s1 else if s = 2 then s2 else s3
  refine ⟨seq, ?_, ?_, ?_, ?_, by decide⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [seq, s0, s1, s2, s3, nilBohrFactorVolStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [seq, s0, s1, s2, s3, nilBohrFactorGrossErrStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

/-- Universal non-vacuity of `nilBohrFactorBoundedMultOracle`: satisfiable for ALL `1 ≤ K`,
    `0 < q`, `V_min`, and arbitrarily large positive increments `p > 0` (in sharp contrast to raw
    `nilBohrFactorOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_nilBohrFactorBoundedMultOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    nilBohrFactorBoundedMultOracle K V_min p q := by
  intro st _ hcap
  let st' : NilBohrFactor :=
    ⟨(q + p) * st.num, q * st.den, 0, Nat.mul_pos hq st.hpos, hcap, Nat.zero_le _⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', nilBohrFactorVolStep]
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega : 0 < K)
    have h2 : st.den ≤ st.den * (q * K) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = q * st.den * K := by grind
    rw [h3] at h2
    exact h2
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Universal non-vacuity of `nilBohrFactorBoundedAddOracle`: satisfiable for ALL `1 ≤ K`,
    `0 < q`, `V_min`, and `p`. -/
theorem nonvacuity_nilBohrFactorBoundedAddOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    nilBohrFactorBoundedAddOracle K V_min p q := by
  intro st _ hcap
  let st' : NilBohrFactor :=
    ⟨q * st.num + p * st.den, q * st.den, 0, Nat.mul_pos hq st.hpos, hcap, Nat.zero_le _⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', nilBohrFactorVolStep]
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega : 0 < K)
    have h2 : st.den ≤ st.den * (q * K) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = q * st.den * K := by grind
    rw [h3] at h2
    exact h2
  · change (q * st.num + p * st.den) * (q * st.den) ≤ q * (q * st.num + p * st.den) * st.den
    have heq :
        (q * st.num + p * st.den) * (q * st.den) = q * (q * st.num + p * st.den) * st.den := by
      grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for `m04_killers_abc_bounded_hits_ceiling_corrected` with
    `K = 2, V_min = 4, p = 1, q = 1, T = 2` and initial density `12/16 = 3/4 > (1/2)^2`. -/
theorem nonvacuity_m04_bounded_hits_ceiling :
    ∃ init : NilBohrFactor,
      4 * 2 ^ 2 ≤ init.den ∧
      nilBohrFactorBoundedMultOracle 2 4 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num := by
  let init : NilBohrFactor := ⟨12, 16, 0, by decide, by decide, by decide⟩
  exact ⟨init, by decide,
    nonvacuity_nilBohrFactorBoundedMultOracle 2 4 1 1 (by decide) (by decide),
    by simp [init]⟩

/-- Concrete non-vacuity witness for `m04_killers_abc_invariant_corrected` with positive
    multiplicative increment `p = 1 > 0` (`K = 2, V_min = 4, q = 1, T = 2`):
    the 4-state chain `2/16 → 2/8 → 2/4 → 2/2` falls below `V_min = 4` at the full-density
    endpoint (`den = 2 < 4`), making the positive-step `P`-oracle jointly satisfiable with
    `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem nonvacuity_m04_invariant_corrected :
    ∃ (P : NilBohrFactor → Prop) (init : NilBohrFactor),
      P init ∧
      4 * 2 ^ 2 ≤ init.den ∧
      (∀ st : NilBohrFactor, P st → 4 ≤ st.den →
        ∃ st' : NilBohrFactor,
          P st' ∧ nilBohrFactorVolStep 2 st st' ∧ nilBohrFactorMultStep 1 1 st st') := by
  let s0 : NilBohrFactor := ⟨2, 16, 0, by decide, by decide, by decide⟩
  let s1 : NilBohrFactor := ⟨2, 8, 0, by decide, by decide, by decide⟩
  let s2 : NilBohrFactor := ⟨2, 4, 0, by decide, by decide, by decide⟩
  let s3 : NilBohrFactor := ⟨2, 2, 0, by decide, by decide, by decide⟩
  let P : NilBohrFactor → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, by decide, ?_⟩
  intro st hP hroom
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, nilBohrFactorVolStep], by simp [s0, s1, nilBohrFactorMultStep]⟩
  · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, nilBohrFactorVolStep], by simp [s1, s2, nilBohrFactorMultStep]⟩
  · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, nilBohrFactorVolStep], by simp [s2, s3, nilBohrFactorMultStep]⟩
  · exfalso
    simp [s3] at hroom

end Erdos142.M04NilBohrRuzsaBypassMajorant
