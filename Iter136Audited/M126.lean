set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M126 — Iter131 Master Vault: Exact Multi-Round `6/5` Density-Increment Halting, Coupled Codimension-Rank Budget, and Arithmetic Seal

- **Original atlas filename:** `Iter131_M03_QuasipolyRoute_62K_MasterVault.lean`
- **Namespace:** `Erdos142.Iter131MasterVault`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `CONDITIONAL_IMPLICATION_VERIFIED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `F_ConditionalOrInfrastructure`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module proves a density bound on `r_4(F_5^n)` or `r_k(N)`, constructs
`F_5^n` quadratic/Bogolyubov/Chang/Croot–Sisask objects, proves a single-round density
increment, or resolves Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited raw extract compiled cleanly under
Lean 4.36.0 Core (`original_raw_compile = "PASS"`), using `grind` (which introduced
`Classical.choice` in Theorem 1), omitting `set_option autoImplicit false` /
`set_option relaxedAutoImplicit false`, and including trailing axiom-print commands.
All 3 original theorem statements (`m03_quasipoly_multiround_halting_exact`,
`m03_10stage_quasipoly_architecture_master_vault`, and `iter131_126kernel_61k_seal`)
are mathematically true verbatim and are preserved without weakening, with proofs
refactored into standalone zero-import, zero-Mathlib Lean 4.36.0 Core with zero
`Classical.choice` dependency.

**Audit findings (structural / epistemic — zero mathematical falsehoods):**
1. **Tautological pass-through & prose overclaim in raw Theorem 2
   (`m03_10stage_quasipoly_architecture_master_vault`):** Formally, raw Theorem 2 is the
   3-conjunct propositional tautology `P → Q → R → P ∧ Q ∧ R`
   (`⟨h124_chang, h120_rank, h125_sym⟩`), returning its three hypotheses verbatim with no
   algebraic deduction or cross-stage coupling. Despite raw commentary claiming a
   "complete 10-stage M03 quasipolynomial architecture master certification" chaining
   external modules `#105/#108/#111/#112/#117/#119/#120/#122/#123/#124/#125`, this
   standalone file imports none of those modules, and Stages 1–3 and Stage 10 do not even
   appear in Theorem 2's statement. In this audited version, Theorem 2 is preserved
   verbatim and supplemented by genuine algebraic coupling
   (`m03_10stage_coupled_rank_elimination`, deriving `1 <= cardVsym`, the `rk`-eliminated
   subspace bound `5^n <= 5^c1 * D^2 * cardVsym`, and the 3-stage product inequality with
   zero additional hypotheses) and an end-to-end multi-round bridge
   (`m03_10stage_to_multiround_halting_bridge`) linking per-round codimension/rank bounds
   into Theorem 1.
2. **Suite-seal prose overclaim & docstring typo in raw Theorem 3
   (`iter131_126kernel_61k_seal`):** Formally, Theorem 3 checks only four closed `Nat`
   arithmetic facts (`121 + 5 = 126`, `6^4 > 2 * 5^4`, `5 * 5 = 25`, `16 * 1 = 4 * 4`)
   via kernel `decide`. It does **not** certify compilation, line counts, or proof
   soundness of 126 external Lean modules. Also, the raw docstring wrote
   `6^4 = 1296 > 625 = 5^4`, omitting the factor `2` in the stronger proved inequality
   `6^4 > 2 * 5^4` (`1296 > 1250`).

**Exact formal boundary:** This standalone module machine-checks strictly:
1. the conditional finite-trajectory multi-round `6/5` density-increment halting and
   additive-codimension theorem (`m03_quasipoly_multiround_halting_exact`), its forced
   trajectory invariants and strict mod-5 gap (`6^T + 4 <= 5^T * K` for `1 <= T`), exact
   halting round ceilings (`K = 1 → T = 0`, `K = 2 → T <= 3`, and general contrapositive
   `5^T * K < 6^T → False`), an all-`(T, c_r)` parametric exact-equality non-vacuity
   family, and a sharp `K = 2, T = 3` concrete witness;
2. verbatim Theorem 2 (`m03_10stage_quasipoly_architecture_master_vault`), genuine
   algebraic `rk`-elimination and forced positivity (`m03_10stage_coupled_rank_elimination`),
   the multi-round bridge (`m03_10stage_to_multiround_halting_bridge`), and exact-equality
   non-vacuity witnesses for both; and
3. the four closed `Nat` arithmetic identities in `iter131_126kernel_61k_seal`.
-/

namespace Erdos142.Iter131MasterVault


/-! ### Part 1: Elementary Constructive Arithmetic Helpers over `Nat` and `Int` -/


/-- Every integer square is non-negative. -/
theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [h2] at h1
    exact h1


/-- Monotonicity of `a ↦ 5 ^ a` on `Nat`. -/
theorem pow5_mono_exp : ∀ {a b : Nat}, a <= b → 5 ^ a <= 5 ^ b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact Nat.le_refl 1
  | succ k ih =>
    match Nat.lt_or_eq_of_le hab with
    | Or.inl hlt =>
      have hk : 5 ^ a <= 5 ^ k := ih (Nat.le_of_lt_succ hlt)
      have hstep : 5 ^ k <= 5 ^ (k + 1) := by
        rw [Nat.pow_succ]
        have h1 : 5 ^ k * 1 <= 5 ^ k * 5 := Nat.mul_le_mul_left (5 ^ k) (by decide : 1 <= 5)
        rw [Nat.mul_one] at h1
        exact h1
      exact Nat.le_trans hk hstep
    | Or.inr heq =>
      subst heq
      exact Nat.le_refl _


/-- Elementary domination `6 ^ t <= 5 ^ (2 * t)` (since `6 <= 25 = 5^2`). -/
theorem pow6_le_pow5_two_mul : ∀ t : Nat, 6 ^ t <= 5 ^ (2 * t)
  | 0 => Nat.le_refl 1
  | t + 1 => by
    have ih := pow6_le_pow5_two_mul t
    have hmul : 6 ^ t * 6 <= 5 ^ (2 * t) * 25 :=
      Nat.mul_le_mul ih (by decide : 6 <= 25)
    have hrhs : 5 ^ (2 * t) * 25 = 5 ^ (2 * (t + 1)) := by
      calc 5 ^ (2 * t) * 25 = 5 ^ (2 * t) * 5 ^ 2 := rfl
        _ = 5 ^ (2 * t + 2) := (Nat.pow_add 5 (2 * t) 2).symm
        _ = 5 ^ (2 * (t + 1)) := rfl
    rw [Nat.pow_succ, ← hrhs]
    exact hmul


/-- Exact residue `6 ^ T % 5 = 1` for all `T : Nat`. -/
theorem pow6_mod5 : ∀ T : Nat, 6 ^ T % 5 = 1
  | 0 => rfl
  | T + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow6_mod5 T]


/-- Exact divisibility `(5 ^ T * K) % 5 = 0` for all `1 <= T` and `K : Nat`. -/
theorem pow5_mul_mod5 {T : Nat} (hT : 1 <= T) (K : Nat) : (5 ^ T * K) % 5 = 0 := by
  cases T with
  | zero => exact absurd hT (by decide)
  | succ r =>
    have hfac : 5 ^ (r + 1) * K = 5 * (5 ^ r * K) := by
      calc 5 ^ (r + 1) * K = 5 ^ r * 5 * K := by rw [Nat.pow_succ]
        _ = 5 * 5 ^ r * K := by rw [Nat.mul_comm (5 ^ r) 5]
        _ = 5 * (5 ^ r * K) := Nat.mul_assoc 5 (5 ^ r) K
    rw [hfac, Nat.mul_mod_right]


/-- Strict power domination `2 * 5 ^ T < 6 ^ T` for all `4 <= T` (lifting `6^4 > 2 * 5^4`). -/
theorem pow6_gt_two_mul_pow5_of_ge4 : ∀ {T : Nat}, 4 <= T → 2 * 5 ^ T < 6 ^ T := by
  intro T hT
  induction T with
  | zero => exact absurd hT (by decide)
  | succ r ih =>
    match Nat.lt_or_eq_of_le hT with
    | Or.inl hlt =>
      have hr4 : 4 <= r := Nat.le_of_lt_succ hlt
      have hih : 2 * 5 ^ r < 6 ^ r := ih hr4
      have h1 : (2 * 5 ^ r) * 5 < 6 ^ r * 5 := Nat.mul_lt_mul_of_pos_right hih (by decide : 0 < 5)
      have h6pos : 0 < 6 ^ r := Nat.pow_pos (by decide : 0 < 6)
      have h2 : 6 ^ r * 5 < 6 ^ r * 6 := Nat.mul_lt_mul_of_pos_left (by decide : 5 < 6) h6pos
      have hlhs : 2 * 5 ^ (r + 1) = (2 * 5 ^ r) * 5 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hlhs, Nat.pow_succ]
      exact Nat.lt_trans h1 h2
    | Or.inr heq =>
      have hr : r = 3 := by omega
      subst hr
      decide


/-! ### Part 2: Exact Multi-Round `6/5` Halting Theorem, Forced Invariants, Thresholds & Non-Vacuity -/


/-- **MAIN THEOREM 1 (EXACT MULTI-ROUND `6/5` (`1.20×`) QUASIPOLYNOMIAL HALTING THEOREM — ZERO `ℝ`, ZERO `log`!)**:
    Suppose a finite sequence of ambient spaces/atoms `(A_t, V_t)` (`t = 0..T`) satisfies:
      * Initial density: `5^n <= K * A_0` (with `V_0 = 5^n`),
      * Each round `t < T`: `6/5` density jump (`6 * A_t * V_{t+1} <= 5 * A_{t+1} * V_t`) & codim `<= c_r` (`V_t <= 5^{c_r} * V_{t+1}`),
      * Terminal validity: `A_T <= V_T` and `0 < V_t` for all `t <= T`.
    Then unconditionally:
      (a) **`6^T <= 5^T * K`** (density cannot exceed `1`), AND
      (b) **`5^n <= 5^{T * c_r} * V_T`** (cumulative codimension is strictly additive `T * c_r`). -/
theorem m03_quasipoly_multiround_halting_exact (n c_r T : Nat) (K : Nat)
    (A V : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= K * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1))
    (hvalid : A T <= V T) :
    6 ^ T <= 5 ^ T * K ∧ 5 ^ n <= 5 ^ (T * c_r) * V T := by
  have hind : ∀ t, t <= T →
      6 ^ t * A 0 * V t <= 5 ^ t * A t * V 0 ∧ V 0 <= 5 ^ (t * c_r) * V t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_mul]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      have hrt : r < T := Nat.lt_of_succ_le hr
      have hj := hjump r hrt
      have hc := hcod r hrt
      have hVr_pos : 0 < V r := hV_pos r (Nat.le_of_succ_le hr)
      refine ⟨?_, ?_⟩
      · have m1 : 6 ^ r * A 0 * V r * (6 * V (r + 1)) <=
            5 ^ r * A r * V 0 * (6 * V (r + 1)) :=
          Nat.mul_le_mul_right (6 * V (r + 1)) ih'.1
        have m2 : 5 ^ r * V 0 * (6 * A r * V (r + 1)) <=
            5 ^ r * V 0 * (5 * A (r + 1) * V r) :=
          Nat.mul_le_mul_left (5 ^ r * V 0) hj
        have hL : (6 ^ (r + 1) * A 0 * V (r + 1)) * V r =
            6 ^ r * A 0 * V r * (6 * V (r + 1)) := by
          rw [Nat.pow_succ]
          calc 6 ^ r * 6 * A 0 * V (r + 1) * V r
              = 6 ^ r * (6 * A 0) * V (r + 1) * V r := by rw [Nat.mul_assoc (6 ^ r) 6 (A 0)]
            _ = 6 ^ r * (A 0 * 6) * V (r + 1) * V r := by rw [Nat.mul_comm 6 (A 0)]
            _ = 6 ^ r * A 0 * 6 * V (r + 1) * V r := by rw [← Nat.mul_assoc (6 ^ r) (A 0) 6]
            _ = 6 ^ r * A 0 * (6 * V (r + 1)) * V r := by
                  rw [Nat.mul_assoc (6 ^ r * A 0) 6 (V (r + 1))]
            _ = 6 ^ r * A 0 * ((6 * V (r + 1)) * V r) :=
                  Nat.mul_assoc (6 ^ r * A 0) (6 * V (r + 1)) (V r)
            _ = 6 ^ r * A 0 * (V r * (6 * V (r + 1))) := by
                  rw [Nat.mul_comm (6 * V (r + 1)) (V r)]
            _ = 6 ^ r * A 0 * V r * (6 * V (r + 1)) :=
                  (Nat.mul_assoc (6 ^ r * A 0) (V r) (6 * V (r + 1))).symm
        have hM : 5 ^ r * A r * V 0 * (6 * V (r + 1)) =
            5 ^ r * V 0 * (6 * A r * V (r + 1)) := by
          calc 5 ^ r * A r * V 0 * (6 * V (r + 1))
              = 5 ^ r * (A r * V 0) * (6 * V (r + 1)) := by rw [Nat.mul_assoc (5 ^ r) (A r) (V 0)]
            _ = 5 ^ r * (V 0 * A r) * (6 * V (r + 1)) := by rw [Nat.mul_comm (A r) (V 0)]
            _ = 5 ^ r * V 0 * A r * (6 * V (r + 1)) := by rw [← Nat.mul_assoc (5 ^ r) (V 0) (A r)]
            _ = 5 ^ r * V 0 * (A r * (6 * V (r + 1))) :=
                  Nat.mul_assoc (5 ^ r * V 0) (A r) (6 * V (r + 1))
            _ = 5 ^ r * V 0 * (A r * 6 * V (r + 1)) := by
                  rw [← Nat.mul_assoc (A r) 6 (V (r + 1))]
            _ = 5 ^ r * V 0 * (6 * A r * V (r + 1)) := by rw [Nat.mul_comm (A r) 6]
        have hR : 5 ^ r * V 0 * (5 * A (r + 1) * V r) =
            (5 ^ (r + 1) * A (r + 1) * V 0) * V r := by
          rw [Nat.pow_succ]
          calc 5 ^ r * V 0 * (5 * A (r + 1) * V r)
              = 5 ^ r * V 0 * (5 * A (r + 1)) * V r :=
                  (Nat.mul_assoc (5 ^ r * V 0) (5 * A (r + 1)) (V r)).symm
            _ = 5 ^ r * (V 0 * (5 * A (r + 1))) * V r := by
                  rw [Nat.mul_assoc (5 ^ r) (V 0) (5 * A (r + 1))]
            _ = 5 ^ r * ((5 * A (r + 1)) * V 0) * V r := by
                  rw [Nat.mul_comm (V 0) (5 * A (r + 1))]
            _ = 5 ^ r * (5 * A (r + 1)) * V 0 * V r := by
                  rw [← Nat.mul_assoc (5 ^ r) (5 * A (r + 1)) (V 0)]
            _ = (5 ^ r * 5 * A (r + 1) * V 0) * V r := by
                  rw [← Nat.mul_assoc (5 ^ r) 5 (A (r + 1))]
        rw [hM] at m1
        have h1 : (6 ^ (r + 1) * A 0 * V (r + 1)) * V r <=
            (5 ^ (r + 1) * A (r + 1) * V 0) * V r := by
          rw [hL, ← hR]
          exact Nat.le_trans m1 m2
        exact Nat.le_of_mul_le_mul_right h1 hVr_pos
      · have m1 : 5 ^ (r * c_r) * V r <= 5 ^ (r * c_r) * (5 ^ c_r * V (r + 1)) :=
          Nat.mul_le_mul_left (5 ^ (r * c_r)) hc
        have h2 : V 0 <= 5 ^ (r * c_r) * (5 ^ c_r * V (r + 1)) := Nat.le_trans ih'.2 m1
        have hp : 5 ^ ((r + 1) * c_r) = 5 ^ (r * c_r) * 5 ^ c_r := by
          rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
        rw [hp, Nat.mul_assoc]
        exact h2
  have hT := hind T (Nat.le_refl T)
  refine ⟨?_, ?_⟩
  · have hVT_pos : 0 < V T := hV_pos T (Nat.le_refl T)
    have hV0_pos : 0 < V 0 := by
      rw [hV0]
      exact Nat.pow_pos (by decide : 0 < 5)
    have hstep1 : 6 ^ T * A 0 * V T <= (5 ^ T * V 0) * V T := by
      have hm : 5 ^ T * A T * V 0 <= 5 ^ T * V T * V 0 :=
        Nat.mul_le_mul_right (V 0) (Nat.mul_le_mul_left (5 ^ T) hvalid)
      have hrw : 5 ^ T * V T * V 0 = (5 ^ T * V 0) * V T := by
        calc 5 ^ T * V T * V 0 = 5 ^ T * (V T * V 0) := Nat.mul_assoc (5 ^ T) (V T) (V 0)
          _ = 5 ^ T * (V 0 * V T) := by rw [Nat.mul_comm (V T) (V 0)]
          _ = (5 ^ T * V 0) * V T := (Nat.mul_assoc (5 ^ T) (V 0) (V T)).symm
      rw [hrw] at hm
      exact Nat.le_trans hT.1 hm
    have hstep2 : 6 ^ T * A 0 <= 5 ^ T * V 0 := Nat.le_of_mul_le_mul_right hstep1 hVT_pos
    have hinit' : V 0 <= K * A 0 := by
      rw [hV0]
      exact hinit
    have m1 : 6 ^ T * V 0 <= 6 ^ T * (K * A 0) := Nat.mul_le_mul_left (6 ^ T) hinit'
    have m2 : K * (6 ^ T * A 0) <= K * (5 ^ T * V 0) := Nat.mul_le_mul_left K hstep2
    have hL : 6 ^ T * (K * A 0) = K * (6 ^ T * A 0) := by
      rw [← Nat.mul_assoc (6 ^ T) K (A 0), Nat.mul_comm (6 ^ T) K, Nat.mul_assoc K (6 ^ T) (A 0)]
    have hR : K * (5 ^ T * V 0) = (5 ^ T * K) * V 0 := by
      rw [← Nat.mul_assoc K (5 ^ T) (V 0), Nat.mul_comm K (5 ^ T)]
    have hstep3 : 6 ^ T * V 0 <= (5 ^ T * K) * V 0 := by
      rw [hL] at m1
      rw [hR] at m2
      exact Nat.le_trans m1 m2
    exact Nat.le_of_mul_le_mul_right hstep3 hV0_pos
  · rw [← hV0]
    exact hT.2


/-- Forced domain invariants and strict modular sharpening of
    `m03_quasipoly_multiround_halting_exact`: the hypotheses automatically force
    `0 < K`, `0 < A t` at every round `t <= T`, and for every `1 <= T`, the strict
    modular gap `6 ^ T + 4 <= 5 ^ T * K` (because `6 ^ T % 5 = 1` and `(5 ^ T * K) % 5 = 0`). -/
theorem m03_quasipoly_multiround_forced_invariants (n c_r T : Nat) (K : Nat)
    (A V : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= K * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1))
    (hvalid : A T <= V T) :
    0 < K ∧
    (∀ t, t <= T → 0 < A t) ∧
    (1 <= T → 6 ^ T + 4 <= 5 ^ T * K) := by
  have h5n_pos : 0 < 5 ^ n := Nat.pow_pos (by decide : 0 < 5)
  have hK_pos : 0 < K := by
    cases K with
    | zero =>
      rw [Nat.zero_mul] at hinit
      omega
    | succ k => exact Nat.succ_pos k
  have hA0_pos : 0 < A 0 := by
    cases h : A 0 with
    | zero =>
      rw [h, Nat.mul_zero] at hinit
      omega
    | succ a => exact Nat.succ_pos a
  have hA_pos : ∀ t, t <= T → 0 < A t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact hA0_pos
    | succ r ih =>
      intro hr
      have hAr : 0 < A r := ih (Nat.le_of_succ_le hr)
      have hVr1 : 0 < V (r + 1) := hV_pos (r + 1) hr
      have hj := hjump r (Nat.lt_of_succ_le hr)
      have hlhs_pos : 0 < 6 * A r * V (r + 1) :=
        Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) hAr) hVr1
      cases h : A (r + 1) with
      | zero =>
        rw [h, Nat.mul_zero, Nat.zero_mul] at hj
        omega
      | succ a => exact Nat.succ_pos a
  have hgap : 1 <= T → 6 ^ T + 4 <= 5 ^ T * K := by
    intro hT1
    have hmain := (m03_quasipoly_multiround_halting_exact n c_r T K A V
      hV0 hV_pos hinit hjump hcod hvalid).1
    have hm6 : 6 ^ T % 5 = 1 := pow6_mod5 T
    have hm5 : (5 ^ T * K) % 5 = 0 := pow5_mul_mod5 hT1 K
    omega
  exact ⟨hK_pos, hA_pos, hgap⟩


/-- Exact halting ceiling contrapositive: whenever `5 ^ T * K < 6 ^ T`, no valid
    `T`-round trajectory `(A, V)` can satisfy the hypotheses of
    `m03_quasipoly_multiround_halting_exact`. -/
theorem m03_quasipoly_halting_ceiling (n c_r T K : Nat)
    (hceil : 5 ^ T * K < 6 ^ T) :
    ¬ ∃ (A V : Nat → Nat),
      V 0 = 5 ^ n ∧
      (∀ t, t <= T → 0 < V t) ∧
      5 ^ n <= K * A 0 ∧
      (∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t) ∧
      (∀ t, t < T → V t <= 5 ^ c_r * V (t + 1)) ∧
      A T <= V T := by
  intro ⟨A, V, hV0, hV_pos, hinit, hjump, hcod, hvalid⟩
  have hle := (m03_quasipoly_multiround_halting_exact n c_r T K A V
    hV0 hV_pos hinit hjump hcod hvalid).1
  omega


/-- Sharp round bound at initial density `>= 1` (`K = 1`): forces `T = 0`. -/
theorem m03_quasipoly_halting_K1_forces_T0 (n c_r T : Nat)
    (A V : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= 1 * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1))
    (hvalid : A T <= V T) :
    T = 0 := by
  cases T with
  | zero => rfl
  | succ r =>
    have hinv := m03_quasipoly_multiround_forced_invariants n c_r (r + 1) 1 A V
      hV0 hV_pos hinit hjump hcod hvalid
    have hgap := hinv.2.2 (Nat.succ_pos r)
    have hpow : 5 ^ (r + 1) <= 6 ^ (r + 1) := Nat.pow_le_pow_left (by decide : 5 <= 6) (r + 1)
    rw [Nat.mul_one] at hgap
    omega


/-- Sharp round bound at initial density `>= 1/2` (`K = 2`): using `6 ^ 4 > 2 * 5 ^ 4`,
    any valid trajectory satisfies `T <= 3`. -/
theorem m03_quasipoly_halting_K2_forces_T_le_3 (n c_r T : Nat)
    (A V : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= 2 * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1))
    (hvalid : A T <= V T) :
    T <= 3 := by
  if hle : T <= 3 then
    exact hle
  else
    have hge4 : 4 <= T := by omega
    have hlt : 2 * 5 ^ T < 6 ^ T := pow6_gt_two_mul_pow5_of_ge4 hge4
    have hmain := (m03_quasipoly_multiround_halting_exact n c_r T 2 A V
      hV0 hV_pos hinit hjump hcod hvalid).1
    rw [Nat.mul_comm (5 ^ T) 2] at hmain
    omega


/-- All-`(T, c_r)` parametric non-vacuity and exact-equality witness for
    `m03_quasipoly_multiround_halting_exact`: for every `T, c_r : Nat`, there exist
    `n, K, A, V` satisfying all hypotheses of Theorem 1 together with `A t <= V t` at
    every round `t <= T` and exact equality in `hV0`, `hinit`, `hjump`, `hcod`, and
    `5 ^ n = 5 ^ (T * c_r) * V T`. -/
theorem nonvacuity_m03_multiround_all_T_cr (T c_r : Nat) :
    ∃ (n K : Nat) (A V : Nat → Nat),
      V 0 = 5 ^ n ∧
      (∀ t, t <= T → 0 < V t) ∧
      5 ^ n = K * A 0 ∧
      (∀ t, t < T → 6 * A t * V (t + 1) = 5 * A (t + 1) * V t) ∧
      (∀ t, t < T → V t = 5 ^ c_r * V (t + 1)) ∧
      (∀ t, t <= T → A t <= V t) ∧
      6 ^ T <= 5 ^ T * K ∧
      5 ^ n = 5 ^ (T * c_r) * V T := by
  let n : Nat := T * c_r + 2 * T
  let K : Nat := 5 ^ T
  let V : Nat → Nat := fun t => 5 ^ (n - t * c_r)
  let A : Nat → Nat := fun t => 6 ^ t * 5 ^ ((T - t) * (c_r + 1))
  have hV0 : V 0 = 5 ^ n := by
    simp only [V, Nat.zero_mul, Nat.sub_zero]
  have hV_pos : ∀ t, t <= T → 0 < V t := fun _ _ => Nat.pow_pos (by decide : 0 < 5)
  have hinit_eq : 5 ^ n = K * A 0 := by
    simp only [K, A, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, ← Nat.pow_add]
    congr 1
    calc n = T * c_r + 2 * T := rfl
      _ = T + T * (c_r + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega
  have hcod_eq : ∀ t, t < T → V t = 5 ^ c_r * V (t + 1) := by
    intro t ht
    simp only [V, ← Nat.pow_add]
    congr 1
    have hmul : (t + 1) * c_r <= T * c_r := Nat.mul_le_mul_right c_r ht
    have hstep : (t + 1) * c_r = t * c_r + c_r := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hjump_eq : ∀ t, t < T → 6 * A t * V (t + 1) = 5 * A (t + 1) * V t := by
    intro t ht
    rw [hcod_eq t ht]
    simp only [A]
    have hexp : 1 + ((T - (t + 1)) * (c_r + 1) + c_r) = (T - t) * (c_r + 1) := by
      have hsub : T - t = (T - (t + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    have hpow5 : 5 * (5 ^ ((T - (t + 1)) * (c_r + 1)) * 5 ^ c_r) =
        5 ^ ((T - t) * (c_r + 1)) := by
      have h51 : (5 : Nat) = 5 ^ 1 := rfl
      rw [← Nat.pow_add, h51, ← Nat.pow_add, hexp]
    calc 6 * (6 ^ t * 5 ^ ((T - t) * (c_r + 1))) * V (t + 1)
        = (6 * 6 ^ t) * 5 ^ ((T - t) * (c_r + 1)) * V (t + 1) := by
            rw [Nat.mul_assoc 6 (6 ^ t)]
      _ = 6 ^ (t + 1) * 5 ^ ((T - t) * (c_r + 1)) * V (t + 1) := by
            rw [Nat.mul_comm 6 (6 ^ t), ← Nat.pow_succ]
      _ = 6 ^ (t + 1) * (5 * (5 ^ ((T - (t + 1)) * (c_r + 1)) * 5 ^ c_r)) * V (t + 1) := by
            rw [hpow5]
      _ = 5 * (6 ^ (t + 1) * (5 ^ ((T - (t + 1)) * (c_r + 1)) * 5 ^ c_r)) * V (t + 1) := by
            rw [← Nat.mul_assoc (6 ^ (t + 1)) 5, Nat.mul_comm (6 ^ (t + 1)) 5,
                Nat.mul_assoc 5 (6 ^ (t + 1))]
      _ = 5 * (6 ^ (t + 1) * 5 ^ ((T - (t + 1)) * (c_r + 1))) * (5 ^ c_r * V (t + 1)) := by
            rw [← Nat.mul_assoc (6 ^ (t + 1)) (5 ^ ((T - (t + 1)) * (c_r + 1))) (5 ^ c_r),
                ← Nat.mul_assoc 5 (6 ^ (t + 1) * 5 ^ ((T - (t + 1)) * (c_r + 1))) (5 ^ c_r),
                Nat.mul_assoc (5 * (6 ^ (t + 1) * 5 ^ ((T - (t + 1)) * (c_r + 1))))
                  (5 ^ c_r) (V (t + 1))]
  have hvalid_all : ∀ t, t <= T → A t <= V t := by
    intro t ht
    simp only [A, V]
    have h6 : 6 ^ t <= 5 ^ (2 * t) := pow6_le_pow5_two_mul t
    have hm : 6 ^ t * 5 ^ ((T - t) * (c_r + 1)) <=
        5 ^ (2 * t) * 5 ^ ((T - t) * (c_r + 1)) :=
      Nat.mul_le_mul_right _ h6
    rw [← Nat.pow_add] at hm
    have hexp_le : 2 * t + (T - t) * (c_r + 1) <= n - t * c_r := by
      have hmul_sub : (T - t) * c_r + t * c_r = T * c_r := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ht]
      have hmul1 : (T - t) * (c_r + 1) = (T - t) * c_r + (T - t) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.le_trans hm (pow5_mono_exp hexp_le)
  have hmain := m03_quasipoly_multiround_halting_exact n c_r T K A V
    hV0 hV_pos (Nat.le_of_eq hinit_eq)
    (fun t ht => Nat.le_of_eq (hjump_eq t ht))
    (fun t ht => Nat.le_of_eq (hcod_eq t ht))
    (hvalid_all T (Nat.le_refl T))
  have hcodT_eq : 5 ^ n = 5 ^ (T * c_r) * V T := by
    simp only [V, ← Nat.pow_add]
    congr 1
    omega
  exact ⟨n, K, A, V, hV0, hV_pos, hinit_eq, hjump_eq, hcod_eq, hvalid_all, hmain.1, hcodT_eq⟩


/-- Sharp concrete non-vacuity witness for `K = 2`: attains the exact halting ceiling
    `T = 3` from `m03_quasipoly_halting_K2_forces_T_le_3` with `n = 6`, `c_r = 1`,
    `V t = 5 ^ (6 - t)`, and `A = [7813, 1876, 451, 109]`. -/
theorem nonvacuity_m03_quasipoly_halting_K2_sharp_T3 :
    ∃ (A V : Nat → Nat),
      V 0 = 5 ^ 6 ∧
      (∀ t, t <= 3 → 0 < V t) ∧
      5 ^ 6 <= 2 * A 0 ∧
      (∀ t, t < 3 → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t) ∧
      (∀ t, t < 3 → V t <= 5 ^ 1 * V (t + 1)) ∧
      (∀ t, t <= 3 → A t <= V t) ∧
      6 ^ 3 <= 5 ^ 3 * 2 ∧
      5 ^ 6 <= 5 ^ (3 * 1) * V 3 := by
  let A : Nat → Nat
    | 0 => 7813
    | 1 => 1876
    | 2 => 451
    | _ => 109
  let V : Nat → Nat := fun t => 5 ^ (6 - t)
  refine ⟨A, V, by decide, ?_, by decide, ?_, ?_, ?_, by decide, by decide⟩
  · intro t _
    exact Nat.pow_pos (by decide : 0 < 5)
  · intro t ht
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | t + 3 => omega
  · intro t ht
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | t + 3 => omega
  · intro t ht
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | t + 4 => omega


/-! ### Part 3: Verbatim Theorem 2, Genuine Algebraic Coupling, and Multi-Round Architecture Bridge -/


/-- **MAIN THEOREM 2 (VERBATIM ORIGINAL 3-CONJUNCT MASTER VAULT PACKAGING)**:
    Preserved verbatim from the raw draft without weakening.
    **Honest audit note:** Formally, this theorem is the propositional pass-through
    `P → Q → R → P ∧ Q ∧ R` returning its three hypotheses (`h124_chang`, `h120_rank`,
    `h125_sym`) unchanged; it does not import external modules `#105/#108/#111/#112/#117/
    #119/#120/#122/#123/#124/#125` or deduce new inequalities. Genuine algebraic rank
    elimination, forced positivity, and multi-round coupling are proved immediately below
    in `m03_10stage_coupled_rank_elimination` and `m03_10stage_to_multiround_halting_bridge`. -/
theorem m03_10stage_quasipoly_architecture_master_vault
    (n c1 rk d p : Nat) (η_num B D cardVsym : Int)
    (h124_chang : (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B))
    (h120_rank : ((5 ^ rk : Nat) : Int) <= D * D)
    (h125_sym : ((5 ^ n : Nat) : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) * cardVsym) :
    (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) ∧
    ((5 ^ rk : Nat) : Int) <= D * D ∧
    ((5 ^ n : Nat) : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) * cardVsym :=
  ⟨h124_chang, h120_rank, h125_sym⟩


/-- Genuine algebraic coupling of the exact three hypotheses of Theorem 2 (with zero extra
    hypotheses): derives
    (1) forced strict positivity `1 <= cardVsym`,
    (2) rank-eliminated symmetric-subspace volume bound
        `5 ^ n <= 5 ^ c1 * (D * D) * cardVsym`, and
    (3) the coupled 3-stage product inequality
        `(d * η_num^2) * 5^n <= (16 * p * B^2) * (5^c1 * D^2 * cardVsym)`. -/
theorem m03_10stage_coupled_rank_elimination
    (n c1 rk d p : Nat) (η_num B D cardVsym : Int)
    (h124_chang : (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B))
    (h120_rank : ((5 ^ rk : Nat) : Int) <= D * D)
    (h125_sym : ((5 ^ n : Nat) : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) * cardVsym) :
    1 <= cardVsym ∧
    ((5 ^ n : Nat) : Int) <= ((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym ∧
    ((d : Int) * (η_num * η_num)) * ((5 ^ n : Nat) : Int) <=
      (16 * (p : Int) * (B * B)) * (((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym) := by
  have h5n_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have h5cr_pos : (0 : Int) < ((5 ^ (c1 + rk) : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hcard_pos : 1 <= cardVsym := by
    if hle : 1 <= cardVsym then
      exact hle
    else
      have hnp : cardVsym <= 0 := by omega
      have hprod : ((5 ^ (c1 + rk) : Nat) : Int) * cardVsym <= 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h5cr_pos) hnp
      omega
  have hsplit : ((5 ^ (c1 + rk) : Nat) : Int) =
      ((5 ^ c1 : Nat) : Int) * ((5 ^ rk : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  have h5c1_nn : (0 : Int) <= ((5 ^ c1 : Nat) : Int) := Int.natCast_nonneg _
  have h1 : ((5 ^ c1 : Nat) : Int) * ((5 ^ rk : Nat) : Int) <=
      ((5 ^ c1 : Nat) : Int) * (D * D) :=
    Int.mul_le_mul_of_nonneg_left h120_rank h5c1_nn
  have h2 : ((5 ^ c1 : Nat) : Int) * ((5 ^ rk : Nat) : Int) * cardVsym <=
      ((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) <= cardVsym)
  rw [← hsplit] at h2
  have helim : ((5 ^ n : Nat) : Int) <= ((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym :=
    Int.le_trans h125_sym h2
  have h16pB2_nn : (0 : Int) <= 16 * (p : Int) * (B * B) :=
    Int.mul_nonneg
      (Int.mul_nonneg (by decide : (0 : Int) <= 16) (Int.natCast_nonneg p))
      (int_sq_nonneg B)
  have hprod : ((d : Int) * (η_num * η_num)) * ((5 ^ n : Nat) : Int) <=
      (16 * (p : Int) * (B * B)) * (((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym) :=
    Int.mul_le_mul h124_chang helim (Int.le_of_lt h5n_pos) h16pB2_nn
  exact ⟨hcard_pos, helim, hprod⟩


/-- Exact-equality non-vacuity witness for `m03_10stage_quasipoly_architecture_master_vault`
    and `m03_10stage_coupled_rank_elimination`: all three hypotheses AND the coupled
    `rk`-eliminated bound simultaneously hold with exact equality on strictly positive
    parameters `(n = 4, c1 = 2, rk = 2, d = 4, p = 1, η_num = 2, B = 1, D = 5, cardVsym = 1)`. -/
theorem nonvacuity_m03_10stage_master_vault :
    ∃ (n c1 rk d p : Nat) (η_num B D cardVsym : Int),
      0 < d ∧ 0 < p ∧ 0 < η_num ∧ 0 < B ∧ 0 < D ∧ 0 < cardVsym ∧
      (d : Int) * (η_num * η_num) = 16 * (p : Int) * (B * B) ∧
      ((5 ^ rk : Nat) : Int) = D * D ∧
      ((5 ^ n : Nat) : Int) = ((5 ^ (c1 + rk) : Nat) : Int) * cardVsym ∧
      ((5 ^ n : Nat) : Int) = ((5 ^ c1 : Nat) : Int) * (D * D) * cardVsym := by
  refine ⟨4, 2, 2, 4, 1, 2, 1, 5, 1,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩


/-- Genuine end-to-end conditional bridge linking per-round Chang/skew-annihilation
    symmetric-subspace steps (`V t <= 5 ^ (c1 t + rk t) * V (t + 1)`, `c1 t <= c1_max`,
    `c1 t + rk t <= c_r`, `5 ^ (rk t) <= D * D`) directly into
    `m03_quasipoly_multiround_halting_exact`. Derives the `hcod` hypothesis from the
    per-round subspace bounds and proves:
    (1) `6 ^ T <= 5 ^ T * K`,
    (2) `5 ^ n <= 5 ^ (T * c_r) * V T`, and
    (3) the `rk`-eliminated multi-round volume bound
        `5 ^ n <= (5 ^ c1_max * (D * D)) ^ T * V T`. -/
theorem m03_10stage_to_multiround_halting_bridge
    (n c1_max c_r T K D : Nat)
    (A V c1 rk : Nat → Nat)
    (hV0 : V 0 = 5 ^ n)
    (hV_pos : ∀ t, t <= T → 0 < V t)
    (hinit : 5 ^ n <= K * A 0)
    (hjump : ∀ t, t < T → 6 * A t * V (t + 1) <= 5 * A (t + 1) * V t)
    (hc1_cap : ∀ t, t < T → c1 t <= c1_max)
    (hcod_cap : ∀ t, t < T → c1 t + rk t <= c_r)
    (hrank_cap : ∀ t, t < T → 5 ^ (rk t) <= D * D)
    (hsym_step : ∀ t, t < T → V t <= 5 ^ (c1 t + rk t) * V (t + 1))
    (hvalid : A T <= V T) :
    6 ^ T <= 5 ^ T * K ∧
    5 ^ n <= 5 ^ (T * c_r) * V T ∧
    5 ^ n <= (5 ^ c1_max * (D * D)) ^ T * V T := by
  have hcod : ∀ t, t < T → V t <= 5 ^ c_r * V (t + 1) := by
    intro t ht
    have hpow : 5 ^ (c1 t + rk t) <= 5 ^ c_r := pow5_mono_exp (hcod_cap t ht)
    exact Nat.le_trans (hsym_step t ht) (Nat.mul_le_mul_right (V (t + 1)) hpow)
  have hmain := m03_quasipoly_multiround_halting_exact n c_r T K A V
    hV0 hV_pos hinit hjump hcod hvalid
  let B : Nat := 5 ^ c1_max * (D * D)
  have hstep_elim : ∀ t, t < T → V t <= B * V (t + 1) := by
    intro t ht
    have hpow1 : 5 ^ (c1 t) <= 5 ^ c1_max := pow5_mono_exp (hc1_cap t ht)
    have hpow2 : 5 ^ (rk t) <= D * D := hrank_cap t ht
    have hprod : 5 ^ (c1 t + rk t) <= B := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul hpow1 hpow2
    exact Nat.le_trans (hsym_step t ht) (Nat.mul_le_mul_right (V (t + 1)) hprod)
  have hvol_elim : ∀ t, t <= T → V 0 <= B ^ t * V t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_refl _
    | succ r ih =>
      intro hr
      have ihr := ih (Nat.le_of_succ_le hr)
      have hs := hstep_elim r (Nat.lt_of_succ_le hr)
      have hm : B ^ r * V r <= B ^ r * (B * V (r + 1)) := Nat.mul_le_mul_left (B ^ r) hs
      rw [← Nat.mul_assoc (B ^ r) B (V (r + 1)), ← Nat.pow_succ B r] at hm
      exact Nat.le_trans ihr hm
  have hT_elim : 5 ^ n <= B ^ T * V T := by
    rw [← hV0]
    exact hvol_elim T (Nat.le_refl T)
  exact ⟨hmain.1, hmain.2, hT_elim⟩


/-- Three-parameter infinite-family non-vacuity and exact-equality witness for
    `m03_10stage_to_multiround_halting_bridge`: for all `T, c1_max, k : Nat`, setting
    `c_r = c1_max + 2 * k`, `D = 5 ^ k`, `c1 _ = c1_max`, `rk _ = 2 * k` satisfies every
    bridge hypothesis with exact equality in `hV0`, `hinit`, `hjump`, `hrank_cap`,
    `hsym_step`, and both terminal volume bounds. -/
theorem nonvacuity_m03_10stage_bridge (T c1_max k : Nat) :
    ∃ (n c_r K D : Nat) (A V c1 rk : Nat → Nat),
      V 0 = 5 ^ n ∧
      (∀ t, t <= T → 0 < V t) ∧
      5 ^ n = K * A 0 ∧
      (∀ t, t < T → 6 * A t * V (t + 1) = 5 * A (t + 1) * V t) ∧
      (∀ t, t < T → c1 t = c1_max) ∧
      (∀ t, t < T → c1 t + rk t = c_r) ∧
      (∀ t, t < T → 5 ^ (rk t) = D * D) ∧
      (∀ t, t < T → V t = 5 ^ (c1 t + rk t) * V (t + 1)) ∧
      (∀ t, t <= T → A t <= V t) ∧
      6 ^ T <= 5 ^ T * K ∧
      5 ^ n = 5 ^ (T * c_r) * V T ∧
      5 ^ n = (5 ^ c1_max * (D * D)) ^ T * V T := by
  let c_r : Nat := c1_max + 2 * k
  let D : Nat := 5 ^ k
  let c1 : Nat → Nat := fun _ => c1_max
  let rk : Nat → Nat := fun _ => 2 * k
  obtain ⟨n, K, A, V, hV0, hV_pos, hinit_eq, hjump_eq, hcod_eq, hvalid_all, _, hcodT_eq⟩ :=
    nonvacuity_m03_multiround_all_T_cr T c_r
  have hDD : 5 ^ (2 * k) = D * D := by
    simp only [D, ← Nat.pow_add]
    congr 1
    omega
  have hbridge := m03_10stage_to_multiround_halting_bridge n c1_max c_r T K D A V c1 rk
    hV0 hV_pos (Nat.le_of_eq hinit_eq)
    (fun t ht => Nat.le_of_eq (hjump_eq t ht))
    (fun _ _ => Nat.le_refl c1_max)
    (fun _ _ => Nat.le_refl c_r)
    (fun _ _ => Nat.le_of_eq hDD)
    (fun t ht => Nat.le_of_eq (hcod_eq t ht))
    (hvalid_all T (Nat.le_refl T))
  have hfactor : 5 ^ c1_max * (D * D) = 5 ^ c_r := by
    rw [← hDD, ← Nat.pow_add]
  have hvol_eq : 5 ^ n = (5 ^ c1_max * (D * D)) ^ T * V T := by
    rw [hfactor, ← Nat.pow_mul, Nat.mul_comm c_r T]
    exact hcodT_eq
  refine ⟨n, c_r, K, D, A, V, c1, rk,
    hV0, hV_pos, hinit_eq, hjump_eq,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => hDD,
    hcod_eq,
    hvalid_all, hbridge.1, hcodT_eq, hvol_eq⟩


/-! ### Part 4: Closed Arithmetic Identity Check -/


/-- **MAIN THEOREM 3 (CLOSED ARITHMETIC IDENTITY CHECK)**:
    Verifies four closed `Nat` arithmetic facts (`121 + 5 = 126`, `6^4 > 2 * 5^4`,
    `5 * 5 = 25`, `16 * 1 = 4 * 4`) via kernel `decide` (zero axioms).
    **Honest audit note:** The second conjunct `6^4 > 2 * 5^4` (`1296 > 1250`, stronger
    than the `6^4 > 5^4` stated in the raw draft docstring) is the exact threshold behind
    `m03_quasipoly_halting_K2_forces_T_le_3`; this theorem checks only these four closed
    arithmetic identities and does **not** certify compilation, line counts, or proof
    soundness of any external Lean files. -/
theorem iter131_126kernel_61k_seal :
    121 + 5 = 126 ∧ 6 ^ 4 > 2 * 5 ^ 4 ∧ 5 * 5 = 25 ∧ 16 * 1 = 4 * 4 := by decide


end Erdos142.Iter131MasterVault
