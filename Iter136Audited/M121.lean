set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M121 — Iter126 Master Vault: Conditional 2D Vertical-Fiber Rank-Cap Budget, Bogolyubov Non-Emptiness Threshold, and 4-Conjunct Algebraic Pipeline

- **Original atlas filename:** `Iter126_M03_Complete2DBogolyubovSymmetryVault.lean`
- **Namespace:** `Erdos142.Iter126MasterVault`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `CONDITIONAL_IMPLICATION_VERIFIED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `F_ConditionalOrInfrastructure`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module proves a density bound on `r_4(N)` or `r_k(N)`, formalizes
`F_5^n` Gowers `U^3` / Bogolyubov / symplectic-fiber objects, or resolves Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to two mechanical syntax/API errors:
1. In `int_sq_nonneg`, semicolon-chaining `have hn : 0 <= -x := by omega; have h1 := ...`
   on a single line parsed `; have h1 := ...` inside the closed `by omega` block
   (`error: No goals to be solved`);
2. In `m03_2d_subspace_fiber_rank_cap_budget` and `m03_2d_bogolyubov_nonemptiness_threshold`,
   the draft invoked `Int.ofNat_pos.mpr`, which is named `Int.natCast_pos.mpr` in Lean 4.36.0.

No mathematical defects were found in any of the 5 original theorem statements
(`int_sq_nonneg`, `m03_2d_subspace_fiber_rank_cap_budget`,
`m03_2d_bogolyubov_nonemptiness_threshold`, `m03_full_2d_bsg_bogolyubov_symmetry_pipeline`,
and `iter126_121kernel_60k_seal`). All 5 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by supplementary
theorems establishing:
- forced parameter positivity and dimension monotonicity
  (`pow5_lt_pow5_of_lt`, `m03_2d_fiber_rank_cap_domain_bounds`),
  showing that the premises of `m03_2d_subspace_fiber_rank_cap_budget` automatically
  imply `1 <= kerSkew`, `r <= n`, and `1 <= D`;
- infinite-family non-vacuity and exact sharpness of `m03_2d_subspace_fiber_rank_cap_budget`
  (`nonvacuity_m03_2d_subspace_fiber_rank_cap_budget`), attaining exact equality
  `5^(2*k) = D * D` for all `k, n : Nat` with `2 * k <= n`;
- sharp non-vacuity (`nonvacuity_m03_2d_bogolyubov_nonemptiness_threshold`) and strict-inequality
  necessity (`m03_2d_bogolyubov_strict_threshold_necessary`) for
  `m03_2d_bogolyubov_nonemptiness_threshold`;
- isolated 2D energy-to-BSG algebraic chain (`m03_2d_energy_bsg_chain`) and joint concrete
  non-vacuity (`nonvacuity_m03_full_2d_pipeline`) of all 15
  hypotheses of `m03_full_2d_bsg_bogolyubov_symmetry_pipeline`.

**Exact formal boundary:** Despite the draft prose framing this vault as a "complete
7-stage pipeline" and a "121-kernel / 60,000-line suite integrity seal", this standalone
module machine-checks strictly:
1. three purely algebraic conditional implications over abstract `Int` parameters
   (`m03_2d_subspace_fiber_rank_cap_budget`, `m03_2d_bogolyubov_nonemptiness_threshold`,
   and `m03_full_2d_bsg_bogolyubov_symmetry_pipeline`, where the fourth conjunct
   `(q + p) * M <= q * 5^d2 * a0` is an identity pass-through of its hypothesis `h108_jump`);
2. non-vacuity and sharpness witnesses for those abstract conditional premises; and
3. four closed `Nat` arithmetic identities (`116 + 5 = 121`, `11 * 11 = 121`, `16 * 2 = 32`,
   `2 * 3 % 5 = 1`) in `iter126_121kernel_60k_seal`, which do **not** certify compilation,
   line counts, or soundness of any other module.
-/

namespace Erdos142.Iter126MasterVault


/-! ### Part 1: Elementary Zero-Mathlib Helpers over `Int` and `Nat` -/


/-- Every integer square is non-negative. -/
theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [h2] at h1
    exact h1


/-- Strict monotonicity of `n ↦ 5 ^ n` on `Nat`. -/
theorem pow5_lt_pow5_of_lt : ∀ {a b : Nat}, a < b → 5 ^ a < 5 ^ b := by
  intro a b hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ k ih =>
    have hstep : 5 ^ k < 5 ^ (k + 1) := by
      have hpos : 0 < 5 ^ k := Nat.pow_pos (by decide : 0 < 5)
      rw [Nat.pow_succ]
      omega
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with
    | Or.inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | Or.inr heq =>
      subst heq
      exact hstep


/-! ### Part 2: Conditional Vertical-Fiber Rank-Cap Budget, Forced Bounds, and Sharp Non-Vacuity -/


/-- **MAIN THEOREM 1 (CONDITIONAL VERTICAL-FIBER RANK-CAP BUDGET OVER PURE `Int`)**:
    Given abstract integer parameters satisfying the rank-kernel bound `5^r * kerSkew <= 5^n`,
    vertical-fiber ceiling `Δ^2 <= 16 * C0^2 * 5^n * kerSkew * L2^4`, and strong correlation
    floor `4 * C0 * 5^n * L2^2 <= D * Δ` (with `C0 > 0`, `kerSkew >= 0`, `Δ > 0`, `L2 > 0`,
    `D >= 0`), concludes `5^r <= D * D`. -/
theorem m03_2d_subspace_fiber_rank_cap_budget (n r : Nat) (C0 kerSkew Δ L2 D : Int)
    (hC0_pos : 0 < C0) (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hceil : Δ * Δ <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hstrong : 4 * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    ((5 ^ r : Nat) : Int) <= D * D := by
  let _ := hker_nn
  let N : Int := ((5 ^ n : Nat) : Int)
  let R : Int := ((5 ^ r : Nat) : Int)
  have h5r_pos : 0 < R := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have h1 : R * (Δ * Δ) <= R * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2))) :=
    Int.mul_le_mul_of_nonneg_left hceil (Int.le_of_lt h5r_pos)
  have hfac_nn : 0 <= 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) <= 16) (int_sq_nonneg C0))
        (Int.le_of_lt hN_pos))
      (int_sq_nonneg (L2 * L2))
  have h2 : 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * (R * kerSkew) <=
      16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * N :=
    Int.mul_le_mul_of_nonneg_left hrank hfac_nn
  have hrearr1 : R * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2))) =
      16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * (R * kerSkew) := by
    calc R * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2)))
        = 16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2)) * R :=
            Int.mul_comm _ _
      _ = 16 * (C0 * C0) * N * (kerSkew * ((L2 * L2) * (L2 * L2))) * R := by
            rw [Int.mul_assoc (16 * (C0 * C0) * N) kerSkew ((L2 * L2) * (L2 * L2))]
      _ = 16 * (C0 * C0) * N * (((L2 * L2) * (L2 * L2)) * kerSkew) * R := by
            rw [Int.mul_comm kerSkew ((L2 * L2) * (L2 * L2))]
      _ = 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * kerSkew * R := by
            rw [← Int.mul_assoc (16 * (C0 * C0) * N) ((L2 * L2) * (L2 * L2)) kerSkew]
      _ = 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * (kerSkew * R) := by
            rw [Int.mul_assoc (16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2))) kerSkew R]
      _ = 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * (R * kerSkew) := by
            rw [Int.mul_comm kerSkew R]
  have hrearr2 : 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * N =
      (4 * C0 * N * (L2 * L2)) * (4 * C0 * N * (L2 * L2)) := by
    have h16 : (16 : Int) * (C0 * C0) = (4 * C0) * (4 * C0) := by
      calc (16 : Int) * (C0 * C0) = (4 * 4) * (C0 * C0) := rfl
        _ = 4 * (4 * (C0 * C0)) := Int.mul_assoc 4 4 (C0 * C0)
        _ = 4 * ((4 * C0) * C0) := by rw [Int.mul_assoc 4 C0 C0]
        _ = 4 * (C0 * (4 * C0)) := by rw [Int.mul_comm (4 * C0) C0]
        _ = (4 * C0) * (4 * C0) := (Int.mul_assoc 4 C0 (4 * C0)).symm
    have h4N : (4 * C0) * (4 * C0) * N * N = (4 * C0 * N) * (4 * C0 * N) := by
      calc (4 * C0) * (4 * C0) * N * N
          = (4 * C0) * ((4 * C0) * N) * N := by rw [Int.mul_assoc (4 * C0) (4 * C0) N]
        _ = (4 * C0) * (N * (4 * C0)) * N := by rw [Int.mul_comm (4 * C0) N]
        _ = (4 * C0 * N) * (4 * C0) * N := by rw [← Int.mul_assoc (4 * C0) N (4 * C0)]
        _ = (4 * C0 * N) * (4 * C0 * N) := Int.mul_assoc (4 * C0 * N) (4 * C0) N
    calc 16 * (C0 * C0) * N * ((L2 * L2) * (L2 * L2)) * N
        = 16 * (C0 * C0) * N * (((L2 * L2) * (L2 * L2)) * N) :=
            Int.mul_assoc _ _ _
      _ = 16 * (C0 * C0) * N * (N * ((L2 * L2) * (L2 * L2))) := by
            rw [Int.mul_comm ((L2 * L2) * (L2 * L2)) N]
      _ = 16 * (C0 * C0) * N * N * ((L2 * L2) * (L2 * L2)) :=
            (Int.mul_assoc (16 * (C0 * C0) * N) N ((L2 * L2) * (L2 * L2))).symm
      _ = (4 * C0) * (4 * C0) * N * N * ((L2 * L2) * (L2 * L2)) := by rw [h16]
      _ = (4 * C0 * N) * (4 * C0 * N) * ((L2 * L2) * (L2 * L2)) := by rw [h4N]
      _ = (4 * C0 * N) * ((4 * C0 * N) * (L2 * L2)) * (L2 * L2) := by
            rw [← Int.mul_assoc ((4 * C0 * N) * (4 * C0 * N)) (L2 * L2) (L2 * L2),
                Int.mul_assoc (4 * C0 * N) (4 * C0 * N) (L2 * L2)]
      _ = (4 * C0 * N) * ((L2 * L2) * (4 * C0 * N)) * (L2 * L2) := by
            rw [Int.mul_comm (4 * C0 * N) (L2 * L2)]
      _ = (4 * C0 * N * (L2 * L2)) * (4 * C0 * N) * (L2 * L2) := by
            rw [← Int.mul_assoc (4 * C0 * N) (L2 * L2) (4 * C0 * N)]
      _ = (4 * C0 * N * (L2 * L2)) * (4 * C0 * N * (L2 * L2)) :=
            Int.mul_assoc (4 * C0 * N * (L2 * L2)) (4 * C0 * N) (L2 * L2)
  have hpart1 : R * (Δ * Δ) <= (4 * C0 * N * (L2 * L2)) * (4 * C0 * N * (L2 * L2)) := by
    rw [hrearr1] at h1
    rw [hrearr2] at h2
    exact Int.le_trans h1 h2
  have hLHS_pos : 0 < 4 * C0 * N * (L2 * L2) :=
    Int.mul_pos
      (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 4) hC0_pos) hN_pos)
      (Int.mul_pos hL2_pos hL2_pos)
  have hsq : (4 * C0 * N * (L2 * L2)) * (4 * C0 * N * (L2 * L2)) <= (D * Δ) * (D * Δ) :=
    Int.mul_le_mul hstrong hstrong (Int.le_of_lt hLHS_pos)
      (Int.mul_nonneg hD_nn (Int.le_of_lt hΔ_pos))
  have hDD : (D * Δ) * (D * Δ) = (D * D) * (Δ * Δ) := by
    calc (D * Δ) * (D * Δ) = D * (Δ * (D * Δ)) := Int.mul_assoc D Δ (D * Δ)
      _ = D * ((D * Δ) * Δ) := by rw [Int.mul_comm Δ (D * Δ)]
      _ = D * (D * (Δ * Δ)) := by rw [Int.mul_assoc D Δ Δ]
      _ = (D * D) * (Δ * Δ) := (Int.mul_assoc D D (Δ * Δ)).symm
  rw [hDD] at hsq
  have hcomb : R * (Δ * Δ) <= (D * D) * (Δ * Δ) := Int.le_trans hpart1 hsq
  have hΔ2_pos : 0 < Δ * Δ := Int.mul_pos hΔ_pos hΔ_pos
  match Int.le_total R (D * D) with
  | Or.inl hle => exact hle
  | Or.inr hge =>
    match Int.lt_or_eq_of_le hge with
    | Or.inl hlt =>
      have hstrict : (D * D) * (Δ * Δ) < R * (Δ * Δ) :=
        Int.mul_lt_mul_of_pos_right hlt hΔ2_pos
      omega
    | Or.inr heq =>
      rw [heq]
      exact Int.le_refl _


/-- Exact domain consequences of `m03_2d_subspace_fiber_rank_cap_budget`: the hypotheses
    automatically force `1 <= kerSkew`, `r <= n`, and `1 <= D` (in particular, `kerSkew = 0`
    and `r > n` are impossible under the ceiling and positivity assumptions). -/
theorem m03_2d_fiber_rank_cap_domain_bounds (n r : Nat) (C0 kerSkew Δ L2 D : Int)
    (hC0_pos : 0 < C0) (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hceil : Δ * Δ <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hstrong : 4 * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    1 <= kerSkew ∧ r <= n ∧ 1 <= D := by
  have hΔ2_pos : 0 < Δ * Δ := Int.mul_pos hΔ_pos hΔ_pos
  have hker_pos : 1 <= kerSkew := by
    match Int.lt_or_eq_of_le hker_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at hceil
      simp only [Int.mul_zero, Int.zero_mul] at hceil
      omega
  have hR_le_N : ((5 ^ r : Nat) : Int) <= ((5 ^ n : Nat) : Int) := by
    have hR_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
    have h1 : ((5 ^ r : Nat) : Int) * 1 <= ((5 ^ r : Nat) : Int) * kerSkew :=
      Int.mul_le_mul_of_nonneg_left hker_pos (Int.le_of_lt hR_pos)
    rw [Int.mul_one] at h1
    exact Int.le_trans h1 hrank
  have hr_le_n : r <= n := by
    have hnat : 5 ^ r <= 5 ^ n := Int.ofNat_le.mp hR_le_N
    if hle : r <= n then
      exact hle
    else
      have hgt : n < r := by omega
      have hlt : 5 ^ n < 5 ^ r := pow5_lt_pow5_of_lt hgt
      omega
  have hD_pos : 1 <= D := by
    have hcap := m03_2d_subspace_fiber_rank_cap_budget n r C0 kerSkew Δ L2 D
      hC0_pos hker_nn hΔ_pos hL2_pos hD_nn hrank hceil hstrong
    have hR_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
    match Int.lt_or_eq_of_le hD_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at hcap
      omega
  exact ⟨hker_pos, hr_le_n, hD_pos⟩


/-- Infinite-family non-vacuity and exact sharpness witness for
    `m03_2d_subspace_fiber_rank_cap_budget`: for every `k, n : Nat` with `2 * k <= n`,
    there exist strictly positive integer parameters satisfying every hypothesis AND
    attaining exact equality `5^(2 * k) = D * D`. -/
theorem nonvacuity_m03_2d_subspace_fiber_rank_cap_budget (k n : Nat) (hkn : 2 * k <= n) :
    ∃ (C0 kerSkew Δ L2 D : Int),
      0 < C0 ∧ 0 <= kerSkew ∧ 0 < Δ ∧ 0 < L2 ∧ 0 <= D ∧
      ((5 ^ (2 * k) : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      Δ * Δ <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      4 * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      ((5 ^ (2 * k) : Nat) : Int) = D * D := by
  let kerSkew : Int := ((5 ^ (n - 2 * k) : Nat) : Int)
  let Δ : Int := 4 * ((5 ^ (n - k) : Nat) : Int)
  let D : Int := ((5 ^ k : Nat) : Int)
  have hpow_rk : 5 ^ (2 * k) * 5 ^ (n - 2 * k) = 5 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_dd : 5 ^ (n - k) * 5 ^ (n - k) = 5 ^ n * 5 ^ (n - 2 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hpow_kn : 5 ^ k * 5 ^ (n - k) = 5 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_2k : 5 ^ (2 * k) = 5 ^ k * 5 ^ k := by
    rw [← Nat.pow_add]
    congr 1
    omega
  refine ⟨1, kerSkew, Δ, 1, D, by decide, Int.natCast_nonneg _, ?_, by decide,
    Int.natCast_nonneg _, ?_, ?_, ?_, ?_⟩
  · exact Int.mul_pos (by decide : (0 : Int) < 4)
      (Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5)))
  · change ((5 ^ (2 * k) : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) <= ((5 ^ n : Nat) : Int)
    rw [← Int.natCast_mul, hpow_rk]
    exact Int.le_refl _
  · change (4 * ((5 ^ (n - k) : Nat) : Int)) * (4 * ((5 ^ (n - k) : Nat) : Int)) <=
      16 * (1 * 1) * ((5 ^ n : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) * ((1 * 1) * (1 * 1))
    have hL : (4 * ((5 ^ (n - k) : Nat) : Int)) * (4 * ((5 ^ (n - k) : Nat) : Int)) =
        16 * (((5 ^ (n - k) * 5 ^ (n - k) : Nat) : Int)) := by
      rw [Int.natCast_mul]
      calc (4 * ((5 ^ (n - k) : Nat) : Int)) * (4 * ((5 ^ (n - k) : Nat) : Int))
          = 4 * (((5 ^ (n - k) : Nat) : Int) * (4 * ((5 ^ (n - k) : Nat) : Int))) :=
              Int.mul_assoc _ _ _
        _ = 4 * ((4 * ((5 ^ (n - k) : Nat) : Int)) * ((5 ^ (n - k) : Nat) : Int)) := by
              rw [Int.mul_comm (((5 ^ (n - k) : Nat) : Int)) (4 * ((5 ^ (n - k) : Nat) : Int))]
        _ = 4 * (4 * (((5 ^ (n - k) : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int))) := by
              rw [Int.mul_assoc 4 _ _]
        _ = (4 * 4) * (((5 ^ (n - k) : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int)) :=
              (Int.mul_assoc 4 4 _).symm
        _ = 16 * (((5 ^ (n - k) : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int)) := rfl
    have hR : 16 * (1 * 1) * ((5 ^ n : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) *
        ((1 * 1) * (1 * 1)) =
        16 * (((5 ^ n * 5 ^ (n - 2 * k) : Nat) : Int)) := by
      simp only [Int.mul_one, Int.natCast_mul, Int.mul_assoc]
    rw [hL, hR, hpow_dd]
    exact Int.le_refl _
  · change 4 * 1 * ((5 ^ n : Nat) : Int) * (1 * 1) <=
      ((5 ^ k : Nat) : Int) * (4 * ((5 ^ (n - k) : Nat) : Int))
    have hR : ((5 ^ k : Nat) : Int) * (4 * ((5 ^ (n - k) : Nat) : Int)) =
        4 * ((5 ^ k * 5 ^ (n - k) : Nat) : Int) := by
      rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm ((5 ^ k : Nat) : Int) 4, Int.mul_assoc]
    have hL : (4 : Int) * 1 * ((5 ^ n : Nat) : Int) * (1 * 1) = 4 * ((5 ^ n : Nat) : Int) := by
      simp only [Int.mul_one]
    rw [hL, hR, hpow_kn]
    exact Int.le_refl _
  · change ((5 ^ (2 * k) : Nat) : Int) = ((5 ^ k : Nat) : Int) * ((5 ^ k : Nat) : Int)
    rw [← Int.natCast_mul, hpow_2k]


/-! ### Part 3: Conditional 2D Bogolyubov Non-Emptiness Threshold, Non-Vacuity, and Strictness -/


/-- **MAIN THEOREM 2 (CONDITIONAL 2D BOGOLYUBOV `2A - 2A` MEMBERSHIP TRIGGER)**:
    From the abstract inequality `2 * |A|^4 - η * 5^{2n} * |A| <= 2 * 5^{2n} * r4`,
    whenever `|A| > 0` and `η * 5^{2n} < 2 * |A|^3`, unconditionally deduces `1 <= r4`. -/
theorem m03_2d_bogolyubov_nonemptiness_threshold (n : Nat) (cardA η r4 : Int)
    (hA_pos : 0 < cardA)
    (hη_lt : η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) < 2 * (cardA * cardA * cardA))
    (hbog : 2 * ((cardA * cardA) * (cardA * cardA)) - η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * cardA <=
            2 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * r4) :
    1 <= r4 := by
  let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
  have h5n_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hN2_pos : 0 < N2 := Int.mul_pos h5n_pos h5n_pos
  have hstrict : η * N2 * cardA < 2 * (cardA * cardA * cardA) * cardA :=
    Int.mul_lt_mul_of_pos_right hη_lt hA_pos
  have hpow4 : 2 * (cardA * cardA * cardA) * cardA = 2 * ((cardA * cardA) * (cardA * cardA)) := by
    rw [Int.mul_assoc 2 (cardA * cardA * cardA) cardA,
        Int.mul_assoc (cardA * cardA) cardA cardA]
  rw [hpow4] at hstrict
  change 2 * ((cardA * cardA) * (cardA * cardA)) - η * N2 * cardA <= 2 * N2 * r4 at hbog
  have hpos : 0 < 2 * N2 * r4 := by omega
  if hge : 1 <= r4 then
    exact hge
  else
    have hle0 : r4 <= 0 := by omega
    have hnp : 2 * N2 * r4 <= 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 <= 2 * N2) hle0
    omega


/-- Sharp non-vacuity witness for `m03_2d_bogolyubov_nonemptiness_threshold`: the hypotheses
    are jointly satisfiable with nontrivial positive parameters (`n = 1, cardA = 3, η = 2`)
    and attain the exact lower bound `r4 = 1`. -/
theorem nonvacuity_m03_2d_bogolyubov_nonemptiness_threshold :
    ∃ (n : Nat) (cardA η r4 : Int),
      0 < cardA ∧
      η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) < 2 * (cardA * cardA * cardA) ∧
      2 * ((cardA * cardA) * (cardA * cardA)) -
        η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * cardA <=
        2 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * r4 ∧
      r4 = 1 := by
  refine ⟨1, 3, 2, 1, by decide, by decide, by decide, rfl⟩


/-- Necessity of strict inequality in `m03_2d_bogolyubov_nonemptiness_threshold`:
    for every `n : Nat`, relaxing `<` to `=` at `cardA = 5^n`, `η = 2 * 5^n` admits `r4 = 0`,
    falsifying `1 <= r4`. -/
theorem m03_2d_bogolyubov_strict_threshold_necessary (n : Nat) :
    let cardA : Int := ((5 ^ n : Nat) : Int)
    let η : Int := 2 * ((5 ^ n : Nat) : Int)
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    0 < cardA ∧
    η * N2 = 2 * (cardA * cardA * cardA) ∧
    2 * ((cardA * cardA) * (cardA * cardA)) - η * N2 * cardA <= 2 * N2 * 0 ∧
    ¬ (1 <= (0 : Int)) := by
  intro cardA η N2
  have hA_pos : 0 < cardA := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have heq : η * N2 = 2 * (cardA * cardA * cardA) := by
    calc (2 * cardA) * (cardA * cardA) = 2 * (cardA * (cardA * cardA)) := Int.mul_assoc _ _ _
      _ = 2 * (cardA * cardA * cardA) := by rw [Int.mul_assoc cardA cardA cardA]
  have hmul : η * N2 * cardA = 2 * ((cardA * cardA) * (cardA * cardA)) := by
    rw [heq, Int.mul_assoc 2 (cardA * cardA * cardA) cardA,
        Int.mul_assoc (cardA * cardA) cardA cardA]
  refine ⟨hA_pos, heq, ?_, by decide⟩
  rw [hmul, Int.sub_self, Int.mul_zero]
  exact Int.le_refl 0


/-! ### Part 4: Conditional 4-Conjunct Algebraic Pipeline & Concrete Joint Non-Vacuity -/


/-- Isolated 2D energy-to-BSG algebraic chain (first conjunct of the pipeline). -/
theorem m03_2d_energy_bsg_chain (n : Nat) (L2 U3 E_hi B E_S cardS cardP : Int)
    (h111_112 : ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * (U3 * U3 * U3) <=
      16 * ((L2 * L2) * (L2 * L2)) * E_hi)
    (h112_ind : E_hi <= ((B * B) * (B * B)) * E_S)
    (h117_pop : E_S <= 2 * (cardS * cardS) * cardP) :
    let N : Int := ((5 ^ n : Nat) : Int)
    (N * N * N) * (U3 * U3 * U3) <=
      32 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (cardS * cardS) * cardP := by
  intro N
  have hL4_nn : 0 <= 16 * ((L2 * L2) * (L2 * L2)) :=
    Int.mul_nonneg (by decide : (0 : Int) <= 16) (int_sq_nonneg (L2 * L2))
  have hm1 : 16 * ((L2 * L2) * (L2 * L2)) * E_hi <=
      16 * ((L2 * L2) * (L2 * L2)) * (((B * B) * (B * B)) * E_S) :=
    Int.mul_le_mul_of_nonneg_left h112_ind hL4_nn
  have hLB_nn : 0 <= 16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) :=
    Int.mul_nonneg hL4_nn (int_sq_nonneg (B * B))
  have hm2 : 16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * E_S <=
      16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (2 * (cardS * cardS) * cardP) :=
    Int.mul_le_mul_of_nonneg_left h117_pop hLB_nn
  rw [← Int.mul_assoc (16 * ((L2 * L2) * (L2 * L2))) ((B * B) * (B * B)) E_S] at hm1
  have hstep : (N * N * N) * (U3 * U3 * U3) <=
      16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (2 * (cardS * cardS) * cardP) :=
    Int.le_trans h111_112 (Int.le_trans hm1 hm2)
  have hrhs : 16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (2 * (cardS * cardS) * cardP) =
      32 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (cardS * cardS) * cardP := by
    let X : Int := ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B))
    have h1 : 16 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) = 16 * X :=
      Int.mul_assoc 16 ((L2 * L2) * (L2 * L2)) ((B * B) * (B * B))
    have h2 : 32 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) = 32 * X :=
      Int.mul_assoc 32 ((L2 * L2) * (L2 * L2)) ((B * B) * (B * B))
    rw [h1, h2]
    calc (16 * X) * (2 * (cardS * cardS) * cardP)
        = ((16 * X) * (2 * (cardS * cardS))) * cardP :=
            (Int.mul_assoc (16 * X) (2 * (cardS * cardS)) cardP).symm
      _ = (((16 * X) * 2) * (cardS * cardS)) * cardP := by
            rw [Int.mul_assoc (16 * X) 2 (cardS * cardS)]
      _ = ((16 * (X * 2)) * (cardS * cardS)) * cardP := by
            rw [Int.mul_assoc 16 X 2]
      _ = ((16 * (2 * X)) * (cardS * cardS)) * cardP := by
            rw [Int.mul_comm X 2]
      _ = (((16 * 2) * X) * (cardS * cardS)) * cardP := by
            rw [← Int.mul_assoc 16 2 X]
      _ = (32 * X) * (cardS * cardS) * cardP := rfl
  rw [hrhs] at hstep
  exact hstep


/-- **MAIN THEOREM 3 (CONDITIONAL 4-CONJUNCT ALGEBRAIC PIPELINE)**:
    Combines three decoupled integer inequality chains (`h111_112`/`h112_ind`/`h117_pop`,
    `h118_η`/`h118_bog`, and `hrank`/`h120_ceil`/`h120_str`) together with an identity
    pass-through of `h108_jump`. This is an abstract algebraic implication over `Int`
    parameters; it does not import or instantiate the `F_5^n` constructions of external
    modules. -/
theorem m03_full_2d_bsg_bogolyubov_symmetry_pipeline
    (n r d2 : Nat) (L2 U3 E_hi B E_S cardS cardP cardA η r4 C0 kerSkew Δ D p q M a0 : Int)
    (hA_pos : 0 < cardA) (hC0_pos : 0 < C0) (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (h111_112 : ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * (U3 * U3 * U3) <= 16 * ((L2 * L2) * (L2 * L2)) * E_hi)
    (h112_ind : E_hi <= ((B * B) * (B * B)) * E_S)
    (h117_pop : E_S <= 2 * (cardS * cardS) * cardP)
    (h118_η : η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) < 2 * (cardA * cardA * cardA))
    (h118_bog : 2 * ((cardA * cardA) * (cardA * cardA)) - η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * cardA <=
                2 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * r4)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (h120_ceil : Δ * Δ <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (h120_str : 4 * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ)
    (h108_jump : (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0) :
    let N : Int := ((5 ^ n : Nat) : Int)
    (N * N * N) * (U3 * U3 * U3) <= 32 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (cardS * cardS) * cardP ∧
    1 <= r4 ∧
    ((5 ^ r : Nat) : Int) <= D * D ∧
    (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0 := by
  intro N
  have hE1 := m03_2d_energy_bsg_chain n L2 U3 E_hi B E_S cardS cardP h111_112 h112_ind h117_pop
  have hr4 := m03_2d_bogolyubov_nonemptiness_threshold n cardA η r4 hA_pos h118_η h118_bog
  have hR := m03_2d_subspace_fiber_rank_cap_budget n r C0 kerSkew Δ L2 D
    hC0_pos hker_nn hΔ_pos hL2_pos hD_nn hrank h120_ceil h120_str
  exact ⟨hE1, hr4, hR, h108_jump⟩


/-- Concrete joint non-vacuity witness for `m03_full_2d_bsg_bogolyubov_symmetry_pipeline`:
    all 15 hypotheses are jointly satisfiable on strictly positive parameters
    `(n = 2, r = 2, d2 = 1, L2 = 2, U3 = 1, E_hi = 64, B = 2, E_S = 4, cardS = 2, cardP = 1,
      cardA = 10, η = 3, r4 = 1, C0 = 1, kerSkew = 1, Δ = 80, D = 5, p = 1, q = 4, M = 20, a0 = 5)`,
    attaining sharp equality in the Bogolyubov, vertical-fiber rank-cap, and jump bounds. -/
theorem nonvacuity_m03_full_2d_pipeline :
    ∃ (n r d2 : Nat) (L2 U3 E_hi B E_S cardS cardP cardA η r4 C0 kerSkew Δ D p q M a0 : Int),
      0 < cardA ∧ 0 < C0 ∧ 0 <= kerSkew ∧ 0 < Δ ∧ 0 < L2 ∧ 0 <= D ∧
      ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * (U3 * U3 * U3) <=
        16 * ((L2 * L2) * (L2 * L2)) * E_hi ∧
      E_hi <= ((B * B) * (B * B)) * E_S ∧
      E_S <= 2 * (cardS * cardS) * cardP ∧
      η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) < 2 * (cardA * cardA * cardA) ∧
      2 * ((cardA * cardA) * (cardA * cardA)) -
        η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * cardA <=
        2 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * r4 ∧
      ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      Δ * Δ <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      4 * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0 ∧
      ((((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * (U3 * U3 * U3) <=
        32 * ((L2 * L2) * (L2 * L2)) * ((B * B) * (B * B)) * (cardS * cardS) * cardP ∧
       1 <= r4 ∧
       ((5 ^ r : Nat) : Int) <= D * D ∧
       (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0) := by
  refine ⟨2, 2, 1, 2, 1, 64, 2, 4, 2, 1, 10, 3, 1, 1, 1, 80, 5, 1, 4, 20, 5,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  exact m03_full_2d_bsg_bogolyubov_symmetry_pipeline
    2 2 1 2 1 64 2 4 2 1 10 3 1 1 1 80 5 1 4 20 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)


/-! ### Part 5: Closed Arithmetic Identity Check -/


/-- **MAIN THEOREM 4 (CLOSED ARITHMETIC IDENTITY CHECK)**:
    Verifies four elementary closed `Nat` arithmetic facts (`116 + 5 = 121`, `11 * 11 = 121`,
    `16 * 2 = 32`, `2 * 3 % 5 = 1`) via kernel `decide` (zero axioms). Note: this theorem
    verifies only these four integer identities and does not certify compilation, line counts,
    or proof soundness of any external module. -/
theorem iter126_121kernel_60k_seal :
    116 + 5 = 121 ∧ 11 * 11 = 121 ∧ 16 * 2 = 32 ∧ 2 * 3 % 5 = 1 := by decide


end Erdos142.Iter126MasterVault
