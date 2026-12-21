set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M131 — Iter136 Master Vault: Conditional `M04` Power-7 Rank-Cap Budget and `M03` Coset-Mass-to-Rank-Cap Bridge

- **Original atlas filename:** `Iter136_M03CosetPipeline_M04Zeta7Annih_MasterVault.lean`
- **Namespace:** `Erdos142.Iter136MasterVault`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `CONDITIONAL_IMPLICATION_VERIFIED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `F_ConditionalOrInfrastructure`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module proves a density bound on `r_4(N)`, `r_5(N)`, or `r_k(N)`,
formalizes `F_5^n` / `F_7^n` / `Z[ζ_7]` skew-symmetry annihilation objects, or resolves
Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to two mechanical syntax/API errors:
1. In `int_sq_nonneg`, semicolon-chaining `have hn : 0 <= -x := by omega; have h1 := ...`
   on a single line parsed `; have h1 := ...` inside the closed `by omega` block
   (`error: No goals to be solved`);
2. In `m04_f7n_rank_cap_power7_budget_exact` and `m03_coset_mass_to_rank_cap_bridge`,
   the draft invoked `Int.ofNat_pos.mpr`, which is named `Int.natCast_pos.mpr` in Lean 4.36.0.

No mathematical defects were found in any of the 4 original theorem statements
(`int_sq_nonneg`, `m04_f7n_rank_cap_power7_budget_exact`,
`m03_coset_mass_to_rank_cap_bridge`, and `iter136_dual_front_m03_m04_master_seal`).
All 4 original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by supplementary theorems establishing:
- strict monotonicity of integer powers `n ↦ b ^ n` for `b >= 2` (`pow_lt_pow_of_lt`)
  and the unified base-independent rank-cap algebraic core (`rank_cap_budget_general`);
- forced domain invariants (`m04_f7n_rank_cap_forced_bounds` and
  `m03_coset_mass_bridge_forced_bounds`), showing that the hypotheses automatically force
  `1 <= kerSkew7`, `r <= n`, `1 <= D` in the `M04` cap and `1 <= S_coset`, `1 <= kerSkew`,
  `r <= n`, `1 <= D` in the `M03` coset-mass bridge;
- infinite-family non-vacuity and simultaneous exact sharpness witnesses
  (`nonvacuity_m04_f7n_rank_cap_power7_budget_exact`,
  `nonvacuity_m03_coset_mass_to_rank_cap_bridge`) attaining exact equality `7^(2*k) = D * D`
  and `5^(2*k) = D * D` for all `2 * k <= n` and all positive scaling parameters, together
  with concrete nontrivial ground witnesses (`nonvacuity_m04_f7n_rank_cap_concrete`,
  `nonvacuity_m03_coset_mass_bridge_concrete`).

**Exact formal boundary:** Despite the draft prose describing this vault as an
"end-to-end `#127 -> #128` bridge", a "`#130` `Z[ζ_7]` annihilation rank cap", and a
"131-kernel dual-front integrity seal", this standalone module machine-checks strictly:
1. two purely algebraic conditional implications over abstract `Int` parameters
   (`m04_f7n_rank_cap_power7_budget_exact` and `m03_coset_mass_to_rank_cap_bridge`),
   together with their unified algebraic core, forced parameter bounds, and sharp
   non-vacuity witnesses; and
2. four closed `Nat` arithmetic identities (`126 + 5 = 131`, `6 * 6 = 36`,
   `2 * 4 % 7 = 1`, `2 * 3 % 5 = 1`) in `iter136_dual_front_m03_m04_master_seal`,
   which do **not** import external Modules `#127`, `#128`, or `#130` and do **not**
   certify compilation, module count, or soundness of any other module.
-/

namespace Erdos142.Iter136MasterVault


/-! ### Part 1: Elementary Zero-Mathlib Helpers & Unified Rank-Cap Core -/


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


private theorem int_mul_sq (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  calc (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
    _ = a * ((a * b) * b) := by rw [Int.mul_comm b (a * b)]
    _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
    _ = (a * a) * (b * b) := (Int.mul_assoc a a (b * b)).symm


/-- Strict monotonicity of `n ↦ b ^ n` on `Nat` for every base `b >= 2`. -/
theorem pow_lt_pow_of_lt {b : Nat} (hb : 2 <= b) : ∀ {a c : Nat}, a < c → b ^ a < b ^ c := by
  intro a c hac
  induction c with
  | zero => exact absurd hac (Nat.not_lt_zero a)
  | succ k ih =>
    have hstep : b ^ k < b ^ (k + 1) := by
      have hpos : 0 < b ^ k := Nat.pow_pos (by omega : 0 < b)
      rw [Nat.pow_succ]
      have h2 : b ^ k * 2 <= b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
      omega
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hac) with
    | Or.inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | Or.inr heq =>
      subst heq
      exact hstep


/-- Unified rational-free rank-cap algebraic core over `Int`:
    if `R * K <= N`, `Δ^2 <= c^2 * N * K * L^2`, and `c * N * L <= D * Δ`
    (with `R > 0`, `N > 0`, `c >= 0`, `L >= 0`, `Δ > 0`, `D >= 0`), then `R <= D * D`. -/
theorem rank_cap_budget_general (R N K c L Δ D : Int)
    (hR_pos : 0 < R) (hN_pos : 0 < N) (hc_nn : 0 <= c) (hL_nn : 0 <= L)
    (hΔ_pos : 0 < Δ) (hD_nn : 0 <= D)
    (hrank : R * K <= N)
    (hannih : Δ * Δ <= (c * c) * N * K * (L * L))
    (hstrong : c * N * L <= D * Δ) :
    R <= D * D := by
  have h1 : R * (Δ * Δ) <= R * ((c * c) * N * K * (L * L)) :=
    Int.mul_le_mul_of_nonneg_left hannih (Int.le_of_lt hR_pos)
  have hfac_nn : 0 <= (c * c) * N * (L * L) :=
    Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg c) (Int.le_of_lt hN_pos)) (int_sq_nonneg L)
  have h2 : (c * c) * N * (L * L) * (R * K) <= (c * c) * N * (L * L) * N :=
    Int.mul_le_mul_of_nonneg_left hrank hfac_nn
  have hrearr1 : R * ((c * c) * N * K * (L * L)) = (c * c) * N * (L * L) * (R * K) := by
    calc R * ((c * c) * N * K * (L * L))
        = (c * c) * N * K * (L * L) * R := Int.mul_comm _ _
      _ = (c * c) * N * (K * (L * L)) * R := by rw [Int.mul_assoc ((c * c) * N) K (L * L)]
      _ = (c * c) * N * ((L * L) * K) * R := by rw [Int.mul_comm K (L * L)]
      _ = (c * c) * N * (L * L) * K * R := by rw [← Int.mul_assoc ((c * c) * N) (L * L) K]
      _ = (c * c) * N * (L * L) * (K * R) := Int.mul_assoc _ K R
      _ = (c * c) * N * (L * L) * (R * K) := by rw [Int.mul_comm K R]
  have hrearr2 : (c * c) * N * (L * L) * N = (c * N * L) * (c * N * L) := by
    calc (c * c) * N * (L * L) * N
        = (c * c) * N * ((L * L) * N) := Int.mul_assoc _ _ _
      _ = (c * c) * N * (N * (L * L)) := by rw [Int.mul_comm (L * L) N]
      _ = (c * c) * N * N * (L * L) := (Int.mul_assoc ((c * c) * N) N (L * L)).symm
      _ = (c * c) * (N * N) * (L * L) := by rw [Int.mul_assoc (c * c) N N]
      _ = ((c * N) * (c * N)) * (L * L) := by rw [← int_mul_sq c N]
      _ = (c * N * L) * (c * N * L) := (int_mul_sq (c * N) L).symm
  have hpart1 : R * (Δ * Δ) <= (c * N * L) * (c * N * L) := by
    rw [hrearr1] at h1
    rw [hrearr2] at h2
    exact Int.le_trans h1 h2
  have hLHS_nn : 0 <= c * N * L :=
    Int.mul_nonneg (Int.mul_nonneg hc_nn (Int.le_of_lt hN_pos)) hL_nn
  have hsq : (c * N * L) * (c * N * L) <= (D * Δ) * (D * Δ) :=
    Int.mul_le_mul hstrong hstrong hLHS_nn (Int.mul_nonneg hD_nn (Int.le_of_lt hΔ_pos))
  rw [int_mul_sq D Δ] at hsq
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


/-! ### Part 2: Conditional `M04` Power-7 Rank-Cap Budget, Forced Bounds, and Sharp Non-Vacuity -/


/-- **MAIN THEOREM 1 (CONDITIONAL `M04` POWER-7 RANK-CAP BUDGET OVER PURE `Int`)**:
    Given abstract integer parameters satisfying `7^r * kerSkew7 <= 7^n`,
    `Δ^2 <= 36 * 7^n * kerSkew7 * L2^4`, and `6 * 7^n * L2^2 <= D * Δ`
    (with `kerSkew7 >= 0`, `Δ > 0`, `L2 > 0`, `D >= 0`), concludes `7^r <= D * D`. -/
theorem m04_f7n_rank_cap_power7_budget_exact (n r : Nat) (kerSkew7 Δ L2 D : Int)
    (hker_nn : 0 <= kerSkew7) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (hrank : ((7 ^ r : Nat) : Int) * kerSkew7 <= ((7 ^ n : Nat) : Int))
    (hannih : Δ * Δ <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 * ((L2 * L2) * (L2 * L2)))
    (hstrong : 6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    ((7 ^ r : Nat) : Int) <= D * D := by
  let _ := hker_nn
  have h7r_pos : (0 : Int) < ((7 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 7))
  have hN_pos : (0 : Int) < ((7 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 7))
  have hL2sq_nn : 0 <= L2 * L2 := Int.le_of_lt (Int.mul_pos hL2_pos hL2_pos)
  exact rank_cap_budget_general
    ((7 ^ r : Nat) : Int) ((7 ^ n : Nat) : Int) kerSkew7 6 (L2 * L2) Δ D
    h7r_pos hN_pos (by decide : (0 : Int) <= 6) hL2sq_nn hΔ_pos hD_nn
    hrank hannih hstrong


/-- Forced domain invariants of `m04_f7n_rank_cap_power7_budget_exact`:
    the hypotheses automatically force `1 <= kerSkew7`, `r <= n`, and `1 <= D`. -/
theorem m04_f7n_rank_cap_forced_bounds (n r : Nat) (kerSkew7 Δ L2 D : Int)
    (hker_nn : 0 <= kerSkew7) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (hrank : ((7 ^ r : Nat) : Int) * kerSkew7 <= ((7 ^ n : Nat) : Int))
    (hannih : Δ * Δ <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 * ((L2 * L2) * (L2 * L2)))
    (hstrong : 6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    1 <= kerSkew7 ∧ r <= n ∧ 1 <= D := by
  have hΔ2_pos : 0 < Δ * Δ := Int.mul_pos hΔ_pos hΔ_pos
  have hker_pos : 1 <= kerSkew7 := by
    match Int.lt_or_eq_of_le hker_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at hannih
      simp only [Int.mul_zero, Int.zero_mul] at hannih
      omega
  have hR_pos : (0 : Int) < ((7 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 7))
  have hR_le_N : ((7 ^ r : Nat) : Int) <= ((7 ^ n : Nat) : Int) := by
    have h1 : ((7 ^ r : Nat) : Int) * 1 <= ((7 ^ r : Nat) : Int) * kerSkew7 :=
      Int.mul_le_mul_of_nonneg_left hker_pos (Int.le_of_lt hR_pos)
    rw [Int.mul_one] at h1
    exact Int.le_trans h1 hrank
  have hr_le_n : r <= n := by
    have hnat : 7 ^ r <= 7 ^ n := Int.ofNat_le.mp hR_le_N
    if hle : r <= n then
      exact hle
    else
      have hlt : 7 ^ n < 7 ^ r := pow_lt_pow_of_lt (by decide : 2 <= 7) (by omega : n < r)
      omega
  have hD_pos : 1 <= D := by
    have hcap := m04_f7n_rank_cap_power7_budget_exact n r kerSkew7 Δ L2 D
      hker_nn hΔ_pos hL2_pos hD_nn hrank hannih hstrong
    match Int.lt_or_eq_of_le hD_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at hcap
      omega
  exact ⟨hker_pos, hr_le_n, hD_pos⟩


/-- Infinite-family non-vacuity and simultaneous exact sharpness witness for
    `m04_f7n_rank_cap_power7_budget_exact`: for every `k, n : Nat` with `2 * k <= n`
    and every `L2 > 0`, there exist strictly positive `kerSkew7, Δ, D` satisfying every
    hypothesis with exact equality and attaining `7^(2 * k) = D * D`. -/
theorem nonvacuity_m04_f7n_rank_cap_power7_budget_exact
    (k n : Nat) (hkn : 2 * k <= n) (L2 : Int) (hL2_pos : 0 < L2) :
    ∃ (kerSkew7 Δ D : Int),
      0 <= kerSkew7 ∧ 0 < Δ ∧ 0 <= D ∧
      ((7 ^ (2 * k) : Nat) : Int) * kerSkew7 <= ((7 ^ n : Nat) : Int) ∧
      Δ * Δ <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 * ((L2 * L2) * (L2 * L2)) ∧
      6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      ((7 ^ (2 * k) : Nat) : Int) = D * D := by
  let kerSkew7 : Int := ((7 ^ (n - 2 * k) : Nat) : Int)
  let Δ : Int := 6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)
  let D : Int := ((7 ^ k : Nat) : Int)
  have hpow_rk : 7 ^ (2 * k) * 7 ^ (n - 2 * k) = 7 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_dd : 7 ^ (n - k) * 7 ^ (n - k) = 7 ^ n * 7 ^ (n - 2 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hpow_kn : 7 ^ k * 7 ^ (n - k) = 7 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_2k : 7 ^ (2 * k) = 7 ^ k * 7 ^ k := by
    rw [← Nat.pow_add]
    congr 1
    omega
  refine ⟨kerSkew7, Δ, D, Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_, ?_, ?_, ?_⟩
  · exact Int.mul_pos
      (Int.mul_pos (by decide : (0 : Int) < 6)
        (Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 7))))
      (Int.mul_pos hL2_pos hL2_pos)
  · change ((7 ^ (2 * k) : Nat) : Int) * ((7 ^ (n - 2 * k) : Nat) : Int) <= ((7 ^ n : Nat) : Int)
    rw [← Int.natCast_mul, hpow_rk]
    exact Int.le_refl _
  · change (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)) *
        (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)) <=
      36 * ((7 ^ n : Nat) : Int) * ((7 ^ (n - 2 * k) : Nat) : Int) * ((L2 * L2) * (L2 * L2))
    have hL : (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)) *
          (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)) =
        36 * ((7 ^ (n - k) * 7 ^ (n - k) : Nat) : Int) * ((L2 * L2) * (L2 * L2)) := by
      rw [int_mul_sq (6 * ((7 ^ (n - k) : Nat) : Int)) (L2 * L2),
          int_mul_sq 6 ((7 ^ (n - k) : Nat) : Int), ← Int.natCast_mul]
      rfl
    have hR : 36 * ((7 ^ n : Nat) : Int) * ((7 ^ (n - 2 * k) : Nat) : Int) *
          ((L2 * L2) * (L2 * L2)) =
        36 * ((7 ^ n * 7 ^ (n - 2 * k) : Nat) : Int) * ((L2 * L2) * (L2 * L2)) := by
      rw [Int.natCast_mul, Int.mul_assoc 36]
    rw [hL, hR, hpow_dd]
    exact Int.le_refl _
  · change 6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <=
      ((7 ^ k : Nat) : Int) * (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2))
    have hR : ((7 ^ k : Nat) : Int) * (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2)) =
        6 * ((7 ^ k * 7 ^ (n - k) : Nat) : Int) * (L2 * L2) := by
      rw [Int.natCast_mul]
      calc ((7 ^ k : Nat) : Int) * (6 * ((7 ^ (n - k) : Nat) : Int) * (L2 * L2))
          = ((7 ^ k : Nat) : Int) * (6 * ((7 ^ (n - k) : Nat) : Int)) * (L2 * L2) :=
              (Int.mul_assoc _ _ _).symm
        _ = (((7 ^ k : Nat) : Int) * 6 * ((7 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [← Int.mul_assoc ((7 ^ k : Nat) : Int) 6 ((7 ^ (n - k) : Nat) : Int)]
        _ = (6 * ((7 ^ k : Nat) : Int) * ((7 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [Int.mul_comm ((7 ^ k : Nat) : Int) 6]
        _ = 6 * (((7 ^ k : Nat) : Int) * ((7 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [Int.mul_assoc 6 ((7 ^ k : Nat) : Int) ((7 ^ (n - k) : Nat) : Int)]
    rw [hR, hpow_kn]
    exact Int.le_refl _
  · change ((7 ^ (2 * k) : Nat) : Int) = ((7 ^ k : Nat) : Int) * ((7 ^ k : Nat) : Int)
    rw [← Int.natCast_mul, hpow_2k]


/-- Concrete nontrivial ground witness for `m04_f7n_rank_cap_power7_budget_exact`
    at `(n = 2, r = 2, kerSkew7 = 1, Δ = 168, L2 = 2, D = 7)`. -/
theorem nonvacuity_m04_f7n_rank_cap_concrete :
    ∃ (n r : Nat) (kerSkew7 Δ L2 D : Int),
      0 < r ∧ 0 <= kerSkew7 ∧ 0 < Δ ∧ 0 < L2 ∧ 0 <= D ∧
      ((7 ^ r : Nat) : Int) * kerSkew7 <= ((7 ^ n : Nat) : Int) ∧
      Δ * Δ <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 * ((L2 * L2) * (L2 * L2)) ∧
      6 * ((7 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      ((7 ^ r : Nat) : Int) <= D * D := by
  refine ⟨2, 2, 1, 168, 2, 7,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  exact m04_f7n_rank_cap_power7_budget_exact 2 2 1 168 2 7
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)


/-! ### Part 3: Conditional `M03` Coset-Mass-to-Rank-Cap Bridge, Forced Bounds, and Sharp Non-Vacuity -/


/-- **MAIN THEOREM 2 (CONDITIONAL `M03` COSET-MASS-TO-SYMMETRY-RANK BRIDGE OVER PURE `Int`)**:
    Chains the abstract inequalities `Δ <= MF * S_coset`,
    `S_coset^2 <= 16 * C0^2 * 5^n * kerSkew * L2^4`, `5^r * kerSkew <= 5^n`,
    and `4 * MF * C0 * 5^n * L2^2 <= D * Δ` (with `MF > 0`, `C0 > 0`, `kerSkew >= 0`,
    `Δ > 0`, `L2 > 0`, `D >= 0`) to deduce `5^r <= D * D`. -/
theorem m03_coset_mass_to_rank_cap_bridge (n r : Nat) (MF S_coset C0 kerSkew Δ L2 D : Int)
    (hMF_pos : 0 < MF) (hC0_pos : 0 < C0) (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (h127_coset : Δ <= MF * S_coset)
    (h128_ceil : S_coset * S_coset <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hstrong : 4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    ((5 ^ r : Nat) : Int) <= D * D := by
  let _ := hker_nn
  let N : Int := ((5 ^ n : Nat) : Int)
  have h5r_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hN_pos : 0 < N :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hc_nn : 0 <= 4 * MF * C0 :=
    Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) <= 4) (Int.le_of_lt hMF_pos))
      (Int.le_of_lt hC0_pos)
  have hL2sq_nn : 0 <= L2 * L2 := Int.le_of_lt (Int.mul_pos hL2_pos hL2_pos)
  have hΔ2_le : Δ * Δ <= (MF * MF) * (S_coset * S_coset) := by
    have hsq : Δ * Δ <= (MF * S_coset) * (MF * S_coset) :=
      Int.mul_le_mul h127_coset h127_coset (Int.le_of_lt hΔ_pos)
        (Int.le_trans (Int.le_of_lt hΔ_pos) h127_coset)
    rw [int_mul_sq MF S_coset] at hsq
    exact hsq
  have hceil2 : Δ * Δ <= (MF * MF) * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2))) :=
    Int.le_trans hΔ2_le (Int.mul_le_mul_of_nonneg_left h128_ceil (int_sq_nonneg MF))
  have hconst_eq : (MF * MF) * (16 * (C0 * C0)) = (4 * MF * C0) * (4 * MF * C0) := by
    rw [int_mul_sq (4 * MF) C0, int_mul_sq 4 MF]
    calc (MF * MF) * (16 * (C0 * C0))
        = (MF * MF) * 16 * (C0 * C0) := (Int.mul_assoc (MF * MF) 16 (C0 * C0)).symm
      _ = 16 * (MF * MF) * (C0 * C0) := by rw [Int.mul_comm (MF * MF) 16]
      _ = (4 * 4) * (MF * MF) * (C0 * C0) := rfl
  have hannih :
      Δ * Δ <= ((4 * MF * C0) * (4 * MF * C0)) * N * kerSkew * ((L2 * L2) * (L2 * L2)) := by
    have hrearr :
        (MF * MF) * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2))) =
        ((4 * MF * C0) * (4 * MF * C0)) * N * kerSkew * ((L2 * L2) * (L2 * L2)) := by
      calc (MF * MF) * (16 * (C0 * C0) * N * kerSkew * ((L2 * L2) * (L2 * L2)))
          = (MF * MF) * (16 * (C0 * C0) * N * kerSkew) * ((L2 * L2) * (L2 * L2)) :=
              (Int.mul_assoc _ _ _).symm
        _ = (MF * MF) * (16 * (C0 * C0) * N) * kerSkew * ((L2 * L2) * (L2 * L2)) := by
              rw [← Int.mul_assoc (MF * MF) (16 * (C0 * C0) * N) kerSkew]
        _ = (MF * MF) * (16 * (C0 * C0)) * N * kerSkew * ((L2 * L2) * (L2 * L2)) := by
              rw [← Int.mul_assoc (MF * MF) (16 * (C0 * C0)) N]
        _ = ((4 * MF * C0) * (4 * MF * C0)) * N * kerSkew * ((L2 * L2) * (L2 * L2)) := by
              rw [hconst_eq]
    rw [hrearr] at hceil2
    exact hceil2
  exact rank_cap_budget_general
    ((5 ^ r : Nat) : Int) N kerSkew (4 * MF * C0) (L2 * L2) Δ D
    h5r_pos hN_pos hc_nn hL2sq_nn hΔ_pos hD_nn
    hrank hannih hstrong


/-- Forced domain invariants of `m03_coset_mass_to_rank_cap_bridge`:
    the hypotheses automatically force `1 <= S_coset`, `1 <= kerSkew`, `r <= n`, and `1 <= D`. -/
theorem m03_coset_mass_bridge_forced_bounds (n r : Nat) (MF S_coset C0 kerSkew Δ L2 D : Int)
    (hMF_pos : 0 < MF) (hC0_pos : 0 < C0) (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (h127_coset : Δ <= MF * S_coset)
    (h128_ceil : S_coset * S_coset <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hstrong : 4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    1 <= S_coset ∧ 1 <= kerSkew ∧ r <= n ∧ 1 <= D := by
  have hS_pos : 1 <= S_coset := by
    match Int.le_total 1 S_coset with
    | Or.inl h => exact h
    | Or.inr hle =>
      match Int.lt_or_eq_of_le hle with
      | Or.inl hlt =>
        have hnp : MF * S_coset <= 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hMF_pos) (by omega : S_coset <= 0)
        omega
      | Or.inr heq => omega
  have hS2_pos : 0 < S_coset * S_coset := Int.mul_pos (by omega) (by omega)
  have hker_pos : 1 <= kerSkew := by
    match Int.lt_or_eq_of_le hker_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at h128_ceil
      simp only [Int.mul_zero, Int.zero_mul] at h128_ceil
      omega
  have hR_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hR_le_N : ((5 ^ r : Nat) : Int) <= ((5 ^ n : Nat) : Int) := by
    have h1 : ((5 ^ r : Nat) : Int) * 1 <= ((5 ^ r : Nat) : Int) * kerSkew :=
      Int.mul_le_mul_of_nonneg_left hker_pos (Int.le_of_lt hR_pos)
    rw [Int.mul_one] at h1
    exact Int.le_trans h1 hrank
  have hr_le_n : r <= n := by
    have hnat : 5 ^ r <= 5 ^ n := Int.ofNat_le.mp hR_le_N
    if hle : r <= n then
      exact hle
    else
      have hlt : 5 ^ n < 5 ^ r := pow_lt_pow_of_lt (by decide : 2 <= 5) (by omega : n < r)
      omega
  have hD_pos : 1 <= D := by
    have hcap := m03_coset_mass_to_rank_cap_bridge n r MF S_coset C0 kerSkew Δ L2 D
      hMF_pos hC0_pos hker_nn hΔ_pos hL2_pos hD_nn h127_coset h128_ceil hrank hstrong
    match Int.lt_or_eq_of_le hD_nn with
    | Or.inl hlt => omega
    | Or.inr heq =>
      rw [← heq] at hcap
      omega
  exact ⟨hS_pos, hker_pos, hr_le_n, hD_pos⟩


/-- Infinite-family non-vacuity and simultaneous exact sharpness witness for
    `m03_coset_mass_to_rank_cap_bridge`: for every `k, n : Nat` with `2 * k <= n`
    and every `MF, C0, L2 > 0`, there exist strictly positive `S_coset, kerSkew, Δ, D`
    satisfying every hypothesis with exact equality and attaining `5^(2 * k) = D * D`. -/
theorem nonvacuity_m03_coset_mass_to_rank_cap_bridge
    (k n : Nat) (hkn : 2 * k <= n) (MF C0 L2 : Int)
    (hMF_pos : 0 < MF) (hC0_pos : 0 < C0) (hL2_pos : 0 < L2) :
    ∃ (S_coset kerSkew Δ D : Int),
      0 <= kerSkew ∧ 0 < Δ ∧ 0 <= D ∧
      Δ <= MF * S_coset ∧
      S_coset * S_coset <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      ((5 ^ (2 * k) : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      ((5 ^ (2 * k) : Nat) : Int) = D * D := by
  let kerSkew : Int := ((5 ^ (n - 2 * k) : Nat) : Int)
  let S_coset : Int := 4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)
  let Δ : Int := MF * S_coset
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
  have hS_pos : 0 < S_coset :=
    Int.mul_pos
      (Int.mul_pos
        (Int.mul_pos (by decide : (0 : Int) < 4) hC0_pos)
        (Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))))
      (Int.mul_pos hL2_pos hL2_pos)
  refine ⟨S_coset, kerSkew, Δ, D,
    Int.natCast_nonneg _, Int.mul_pos hMF_pos hS_pos, Int.natCast_nonneg _,
    Int.le_refl _, ?_, ?_, ?_, ?_⟩
  · change (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)) *
        (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)) <=
      16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) *
        ((L2 * L2) * (L2 * L2))
    have hL : (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)) *
          (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)) =
        16 * (C0 * C0) * ((5 ^ (n - k) * 5 ^ (n - k) : Nat) : Int) * ((L2 * L2) * (L2 * L2)) := by
      rw [int_mul_sq (4 * C0 * ((5 ^ (n - k) : Nat) : Int)) (L2 * L2),
          int_mul_sq (4 * C0) ((5 ^ (n - k) : Nat) : Int),
          int_mul_sq 4 C0, ← Int.natCast_mul]
      rfl
    have hR : 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) *
          ((L2 * L2) * (L2 * L2)) =
        16 * (C0 * C0) * ((5 ^ n * 5 ^ (n - 2 * k) : Nat) : Int) * ((L2 * L2) * (L2 * L2)) := by
      rw [Int.natCast_mul, Int.mul_assoc (16 * (C0 * C0))]
    rw [hL, hR, hpow_dd]
    exact Int.le_refl _
  · change ((5 ^ (2 * k) : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) <= ((5 ^ n : Nat) : Int)
    rw [← Int.natCast_mul, hpow_rk]
    exact Int.le_refl _
  · change 4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <=
      ((5 ^ k : Nat) : Int) * (MF * (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)))
    have hR :
        ((5 ^ k : Nat) : Int) * (MF * (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2))) =
        4 * MF * C0 * ((5 ^ k * 5 ^ (n - k) : Nat) : Int) * (L2 * L2) := by
      rw [Int.natCast_mul]
      calc ((5 ^ k : Nat) : Int) * (MF * (4 * C0 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)))
          = ((5 ^ k : Nat) : Int) * (MF * (4 * C0 * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2)) := by
              rw [← Int.mul_assoc MF (4 * C0 * ((5 ^ (n - k) : Nat) : Int)) (L2 * L2)]
        _ = ((5 ^ k : Nat) : Int) * (MF * (4 * C0 * ((5 ^ (n - k) : Nat) : Int))) * (L2 * L2) :=
              (Int.mul_assoc _ _ _).symm
        _ = ((5 ^ k : Nat) : Int) * (MF * (4 * C0) * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [← Int.mul_assoc MF (4 * C0) ((5 ^ (n - k) : Nat) : Int)]
        _ = ((5 ^ k : Nat) : Int) * ((4 * MF * C0) * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              have h4 : MF * (4 * C0) = 4 * MF * C0 := by
                calc MF * (4 * C0) = MF * 4 * C0 := (Int.mul_assoc MF 4 C0).symm
                  _ = 4 * MF * C0 := by rw [Int.mul_comm MF 4]
              rw [h4]
        _ = (((5 ^ k : Nat) : Int) * (4 * MF * C0) * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [← Int.mul_assoc ((5 ^ k : Nat) : Int) (4 * MF * C0) ((5 ^ (n - k) : Nat) : Int)]
        _ = ((4 * MF * C0) * ((5 ^ k : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [Int.mul_comm ((5 ^ k : Nat) : Int) (4 * MF * C0)]
        _ = 4 * MF * C0 * (((5 ^ k : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by
              rw [Int.mul_assoc (4 * MF * C0) ((5 ^ k : Nat) : Int) ((5 ^ (n - k) : Nat) : Int)]
    rw [hR, hpow_kn]
    exact Int.le_refl _
  · change ((5 ^ (2 * k) : Nat) : Int) = ((5 ^ k : Nat) : Int) * ((5 ^ k : Nat) : Int)
    rw [← Int.natCast_mul, hpow_2k]


/-- Concrete nontrivial ground witness for `m03_coset_mass_to_rank_cap_bridge`
    at `(n = 2, r = 2, MF = 2, S_coset = 240, C0 = 3, kerSkew = 1, Δ = 480, L2 = 2, D = 5)`. -/
theorem nonvacuity_m03_coset_mass_bridge_concrete :
    ∃ (n r : Nat) (MF S_coset C0 kerSkew Δ L2 D : Int),
      0 < r ∧ 0 < MF ∧ 0 < C0 ∧ 0 <= kerSkew ∧ 0 < Δ ∧ 0 < L2 ∧ 0 <= D ∧
      Δ <= MF * S_coset ∧
      S_coset * S_coset <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      4 * MF * C0 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      ((5 ^ r : Nat) : Int) <= D * D := by
  refine ⟨2, 2, 2, 240, 3, 1, 480, 2, 5,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  exact m03_coset_mass_to_rank_cap_bridge 2 2 2 240 3 1 480 2 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


/-! ### Part 4: Closed Arithmetic Identity Check -/


/-- **MAIN THEOREM 3 (CLOSED ARITHMETIC IDENTITY CHECK)**:
    Verifies four elementary closed `Nat` arithmetic facts (`126 + 5 = 131`, `6 * 6 = 36`,
    `2 * 4 % 7 = 1`, `2 * 3 % 5 = 1`) via kernel `decide` (zero axioms). Note: this theorem
    verifies only these four integer identities and does not certify compilation, module count,
    or proof soundness of any external module. -/
theorem iter136_dual_front_m03_m04_master_seal :
    126 + 5 = 131 ∧ 6 * 6 = 36 ∧ 2 * 4 % 7 = 1 ∧ 2 * 3 % 5 = 1 := by decide


end Erdos142.Iter136MasterVault
