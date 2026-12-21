set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M116 — Iter121 Master Vault: Power-of-5 Skew-Rank Ceiling, Conditional 5-Stage M03 Pipeline, S5 Exponential Comparison Ladder, and Ground Arithmetic Witness

- **Original atlas filename:** `Iter121_M03SymplecticSymmetry_S5Crown_MasterVault.lean`
- **Namespace:** `Erdos142.Iter121MasterVault`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `CONDITIONAL_IMPLICATION_VERIFIED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `F_ConditionalOrInfrastructure`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module establishes an asymptotic bound on `r_k(N)`, proves a Gowers `U^3`
inverse theorem or density-increment bound on `F_5^n`, or resolves Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to two mechanical Lean 4.36.0 syntax/API issues:
1. In `int_sq_nonneg`, one-line semicolon chaining `have hn : 0 <= -x := by omega; have h1 := ...`
   parsed the trailing `have` bindings inside `by omega`, raising `No goals to be solved`
   and leaving the `Or.inr` branch unsolved;
2. In `m03_rank_cap_power5_budget_exact`, `Int.ofNat_pos.mpr` is absent in Lean 4.36.0
   Core (replaced by `Int.natCast_pos.mpr`).

No mathematical defects were found in any of the 5 original theorem statements
(`int_sq_nonneg`, `m03_rank_cap_power5_budget_exact`,
`m03_end_to_end_symplectic_to_quad_atom_pipeline`,
`s5_2d_nonconvex_beats_tribehrend_and_1d_product`, and
`iter121_116kernel_consistency_witness`). All 5 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, using only constructive
algebra and arithmetic (`[propext, Quot.sound]` or fewer, zero `Classical.choice`).

Supplementary theorems establish:
- automatic forced invariants of Theorem 1 (`m03_rank_cap_forced_invariants`), showing
  that `hΔ_pos`, `hL2_pos`, `hrank`, `hannih`, and `hstrong` alone force `0 < kerSkew`,
  `0 < D`, `5^r <= 5^n`, and `r <= n`;
- all-dimension parametric simultaneous sharpness (`m03_rank_cap_sharp_family`) and a
  concrete `F_5^2` non-vacuity witness (`nonvacuity_m03_rank_cap_power5_budget_exact`);
- concrete and all-dimension simultaneous-tightness non-vacuity witnesses for Theorem 2
  (`nonvacuity_m03_symplectic_pipeline`, `nonvacuity_m03_pipeline_all_dim_sharp`);
- reusable strict power monotonicity (`nat_pow_strict_mono`) and the exact all-`r`
  `(5/4)^r` scaling identity (`s5_2d_nonconvex_ratio_exact`).

**Exact formal boundary:** Despite the "Master Vault" / "5-Stage Pipeline" / "Suite
Integrity Seal" framing in the draft commentary, this standalone module machine-checks
only:
1. Two conditional algebraic implications over abstract `Nat`/`Int` variables
   (`m03_rank_cap_power5_budget_exact` and
   `m03_end_to_end_symplectic_to_quad_atom_pipeline`), where the external stage bounds
   from Modules `#108` and `#111`–`#114` are supplied as hypotheses rather than derived
   from `F_5^n` definitions—and in Theorem 2 the third conclusion
   `(q + p) * M <= q * 5^{d2} * a0` is passed through verbatim from hypothesis `h108`
   with no algebraic coupling to the first two stages;
2. Elementary `Nat` arithmetic inequalities and exponential comparisons `4^r < 16^r <
   17^r < 20^r` for `1 <= r` (`s5_2d_nonconvex_beats_tribehrend_and_1d_product`),
   without constructing 3-AP-free subsets `W17` or `W20` or proving `r_3(7) = 4`;
3. A closed 5-conjunct ground arithmetic check (`iter121_116kernel_consistency_witness`)
   verified by kernel `decide`, which does NOT mechanically certify the compilation,
   count, or soundness of any external Lean files.
-/

namespace Erdos142.Iter121MasterVault


/-! ### Part 1: Elementary Zero-Mathlib Helper over `Int` -/


/-- Every integer square is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h =>
    exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega


/-! ### Part 2: Main Theorem 1 — Rational-Free `5^r` Skew-Rank Budget Ceiling, Forced Invariants & Sharpness -/


private theorem int_mul_reassoc_rank (R N K Q : Int) :
    R * (16 * N * K * Q) = 16 * N * Q * (R * K) := by
  calc R * (16 * N * K * Q)
      = R * (16 * N * (K * Q)) := by rw [Int.mul_assoc (16 * N) K Q]
    _ = 16 * N * (R * (K * Q)) := by rw [Int.mul_left_comm R (16 * N) (K * Q)]
    _ = 16 * N * ((R * K) * Q) := by rw [← Int.mul_assoc R K Q]
    _ = 16 * N * (Q * (R * K)) := by rw [Int.mul_comm (R * K) Q]
    _ = 16 * N * Q * (R * K) := by rw [← Int.mul_assoc (16 * N) Q (R * K)]


private theorem int_mul_reassoc_Nsq (N Q : Int) :
    16 * N * Q * N = 16 * (N * N) * Q := by
  calc 16 * N * Q * N
      = 16 * N * (Q * N) := by rw [Int.mul_assoc (16 * N) Q N]
    _ = 16 * N * (N * Q) := by rw [Int.mul_comm Q N]
    _ = (16 * N * N) * Q := by rw [← Int.mul_assoc (16 * N) N Q]
    _ = 16 * (N * N) * Q := by rw [Int.mul_assoc 16 N N]


private theorem int_sq_4NL2 (N S : Int) :
    (4 * N * S) * (4 * N * S) = 16 * (N * N) * (S * S) := by
  calc (4 * N * S) * (4 * N * S)
      = (4 * N) * (S * (4 * N * S)) := by rw [Int.mul_assoc (4 * N) S (4 * N * S)]
    _ = (4 * N) * ((4 * N) * (S * S)) := by
          rw [Int.mul_left_comm S (4 * N) S]
    _ = ((4 * N) * (4 * N)) * (S * S) := by rw [← Int.mul_assoc (4 * N) (4 * N) (S * S)]
    _ = (4 * (N * (4 * N))) * (S * S) := by rw [Int.mul_assoc 4 N (4 * N)]
    _ = (4 * (4 * (N * N))) * (S * S) := by rw [Int.mul_left_comm N 4 N]
    _ = ((4 * 4) * (N * N)) * (S * S) := by rw [← Int.mul_assoc 4 4 (N * N)]
    _ = 16 * (N * N) * (S * S) := rfl


private theorem int_sq_pair (a b : Int) :
    (a * b) * (a * b) = (a * a) * (b * b) := by
  calc (a * b) * (a * b)
      = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
    _ = a * (a * (b * b)) := by rw [Int.mul_left_comm b a b]
    _ = (a * a) * (b * b) := (Int.mul_assoc a a (b * b)).symm


/-- **MAIN THEOREM 1 (RATIONAL-FREE `5^{rank(M - MT)}` CEILING — ZERO `log`, ZERO `ℝ`)**:
    Conditional algebraic implication over abstract integers `kerSkew, Δ, L2, D` and
    exponents `n, r : Nat`:
      (a) From `5^r * kerSkew <= 5^n` and `Δ^2 <= 16 * 5^n * kerSkew * L2^4`,
          it follows that `5^r * Δ^2 <= 16 * (5^n)^2 * L2^4`.
      (b) If moreover `4 * 5^n * L2^2 <= D * Δ` (`0 < Δ`, `0 <= D`, `0 < L2`),
          then `5^r <= D * D`. -/
theorem m03_rank_cap_power5_budget_exact (n r : Nat) (kerSkew Δ L2 D : Int)
    (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hannih : Δ * Δ <= 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hstrong : 4 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    let N : Int := ((5 ^ n : Nat) : Int)
    ((5 ^ r : Nat) : Int) * (Δ * Δ) <= 16 * (N * N) * ((L2 * L2) * (L2 * L2)) ∧
    ((5 ^ r : Nat) : Int) <= D * D := by
  have _ := hker_nn
  intro N
  have h5r_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hN_pos : 0 < N :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hpart1 :
      ((5 ^ r : Nat) : Int) * (Δ * Δ) <= 16 * (N * N) * ((L2 * L2) * (L2 * L2)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hannih (Int.le_of_lt h5r_pos)
    have hfac_nn : 0 <= 16 * N * ((L2 * L2) * (L2 * L2)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hN_pos)) (int_sq_nonneg (L2 * L2))
    have h2 := Int.mul_le_mul_of_nonneg_left hrank hfac_nn
    rw [int_mul_reassoc_rank ((5 ^ r : Nat) : Int) N kerSkew ((L2 * L2) * (L2 * L2))] at h1
    rw [int_mul_reassoc_Nsq N ((L2 * L2) * (L2 * L2))] at h2
    exact Int.le_trans h1 h2
  refine ⟨hpart1, ?_⟩
  have h4NL2_pos : 0 < 4 * N * (L2 * L2) :=
    Int.mul_pos (Int.mul_pos (by omega) hN_pos) (Int.mul_pos hL2_pos hL2_pos)
  have hsq :=
    Int.mul_le_mul hstrong hstrong (Int.le_of_lt h4NL2_pos)
      (Int.mul_nonneg hD_nn (Int.le_of_lt hΔ_pos))
  rw [int_sq_4NL2 N (L2 * L2), int_sq_pair D Δ] at hsq
  have hcomb : ((5 ^ r : Nat) : Int) * (Δ * Δ) <= (D * D) * (Δ * Δ) :=
    Int.le_trans hpart1 hsq
  have hΔ2_pos : 0 < Δ * Δ := Int.mul_pos hΔ_pos hΔ_pos
  match Int.le_total ((5 ^ r : Nat) : Int) (D * D) with
  | Or.inl hle =>
    exact hle
  | Or.inr hge =>
    match Int.lt_or_eq_of_le hge with
    | Or.inl hlt =>
      have hmul_lt := Int.mul_lt_mul_of_pos_right hlt hΔ2_pos
      omega
    | Or.inr heq =>
      omega


/-- Strict monotonicity of powers of `5` in the exponent (base-5 order reflection). -/
theorem pow5_le_imp_le (r n : Nat) (h : 5 ^ r <= 5 ^ n) : r <= n := by
  by_cases hle : r <= n
  · exact hle
  · have hstep : ∀ k : Nat, 5 ^ n < 5 ^ (n + 1 + k) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.add_zero, Nat.pow_succ]
        have hp : 0 < 5 ^ n := Nat.pow_pos (by omega)
        omega
      | succ m ih =>
        rw [Nat.add_succ, Nat.pow_succ]
        omega
    have heq : r = n + 1 + (r - (n + 1)) := by omega
    rw [heq] at h
    have hlt := hstep (r - (n + 1))
    omega


/-- Forced invariants of Theorem 1: even without assuming `0 <= kerSkew` or `0 <= D`,
    the positivity hypotheses `0 < Δ`, `0 < L2` together with `hrank`, `hannih`, `hstrong`
    automatically force `0 < kerSkew`, `0 < D`, `5 ^ r <= 5 ^ n`, and `r <= n`. -/
theorem m03_rank_cap_forced_invariants (n r : Nat) (kerSkew Δ L2 D : Int)
    (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (hannih : Δ * Δ <= 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (hstrong : 4 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ) :
    0 < kerSkew ∧ 0 < D ∧ 5 ^ r <= 5 ^ n ∧ r <= n := by
  have hN_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have h5r_pos : (0 : Int) < ((5 ^ r : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hL2sq_pos : 0 < L2 * L2 := Int.mul_pos hL2_pos hL2_pos
  have hL24_pos : 0 < (L2 * L2) * (L2 * L2) := Int.mul_pos hL2sq_pos hL2sq_pos
  have hΔ2_pos : 0 < Δ * Δ := Int.mul_pos hΔ_pos hΔ_pos
  have hker_pos : 0 < kerSkew := by
    by_cases hk : 0 < kerSkew
    · exact hk
    · have hk0 : kerSkew <= 0 := by omega
      have hc_pos : 0 < 16 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2)) :=
        Int.mul_pos (Int.mul_pos (by omega) hN_pos) hL24_pos
      have hre : 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) =
          (16 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2))) * kerSkew := by
        rw [Int.mul_assoc (16 * ((5 ^ n : Nat) : Int)) kerSkew ((L2 * L2) * (L2 * L2)),
            Int.mul_comm kerSkew ((L2 * L2) * (L2 * L2)),
            ← Int.mul_assoc (16 * ((5 ^ n : Nat) : Int)) ((L2 * L2) * (L2 * L2)) kerSkew]
      have hnonpos : (16 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2))) * kerSkew <= 0 := by
        have hmul := Int.mul_le_mul_of_nonneg_left hk0 (Int.le_of_lt hc_pos)
        rw [Int.mul_zero] at hmul
        exact hmul
      rw [hre] at hannih
      omega
  have hD_pos : 0 < D := by
    by_cases hDp : 0 < D
    · exact hDp
    · have hD0 : D <= 0 := by omega
      have h4NL2_pos : 0 < 4 * ((5 ^ n : Nat) : Int) * (L2 * L2) :=
        Int.mul_pos (Int.mul_pos (by omega) hN_pos) hL2sq_pos
      have hprod_le : D * Δ <= 0 := by
        have hmul := Int.mul_le_mul_of_nonneg_right hD0 (Int.le_of_lt hΔ_pos)
        rw [Int.zero_mul] at hmul
        exact hmul
      omega
  have h5r_le_5n_int : ((5 ^ r : Nat) : Int) <= ((5 ^ n : Nat) : Int) := by
    have hk1 : (1 : Int) <= kerSkew := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hk1 (Int.le_of_lt h5r_pos)
    rw [Int.mul_one] at hmul
    exact Int.le_trans hmul hrank
  have h5r_le_5n : 5 ^ r <= 5 ^ n := Int.ofNat_le.mp h5r_le_5n_int
  exact ⟨hker_pos, hD_pos, h5r_le_5n, pow5_le_imp_le r n h5r_le_5n⟩


/-- All-dimension parametric sharpness and non-vacuity family for Theorem 1:
    for EVERY `k, n : Nat` with `2 * k <= n` and EVERY `L2 > 0`, the assignment
    `r = 2 * k`, `kerSkew = 5^(n - 2*k)`, `Δ = 4 * 5^(n - k) * L2^2`, `D = 5^k`
    attains EXACT EQUALITY in all three inequality hypotheses and in both conclusions
    of `m03_rank_cap_power5_budget_exact`. -/
theorem m03_rank_cap_sharp_family (k n : Nat) (hkn : 2 * k <= n) (L2 : Int) (hL2_pos : 0 < L2) :
    let r : Nat := 2 * k
    let N : Int := ((5 ^ n : Nat) : Int)
    let kerSkew : Int := ((5 ^ (n - 2 * k) : Nat) : Int)
    let Δ : Int := 4 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)
    let D : Int := ((5 ^ k : Nat) : Int)
    0 <= kerSkew ∧ 0 < Δ ∧ 0 < L2 ∧ 0 <= D ∧
    ((5 ^ r : Nat) : Int) * kerSkew = N ∧
    Δ * Δ = 16 * N * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
    4 * N * (L2 * L2) = D * Δ ∧
    ((5 ^ r : Nat) : Int) * (Δ * Δ) = 16 * (N * N) * ((L2 * L2) * (L2 * L2)) ∧
    ((5 ^ r : Nat) : Int) = D * D := by
  intro r N kerSkew Δ D
  have hpow_ker : ((5 ^ r : Nat) : Int) * kerSkew = N := by
    change ((5 ^ (2 * k) : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int) = ((5 ^ n : Nat) : Int)
    rw [← Int.natCast_mul, ← Nat.pow_add]
    have he : 2 * k + (n - 2 * k) = n := by omega
    rw [he]
  have hpow_nk_sq :
      ((5 ^ (n - k) : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int) = N * kerSkew := by
    change ((5 ^ (n - k) : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int) =
      ((5 ^ n : Nat) : Int) * ((5 ^ (n - 2 * k) : Nat) : Int)
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
    have he : (n - k) + (n - k) = n + (n - 2 * k) := by omega
    rw [he]
  have hpow_D : D * ((5 ^ (n - k) : Nat) : Int) = N := by
    change ((5 ^ k : Nat) : Int) * ((5 ^ (n - k) : Nat) : Int) = ((5 ^ n : Nat) : Int)
    rw [← Int.natCast_mul, ← Nat.pow_add]
    have he : k + (n - k) = n := by omega
    rw [he]
  have hpow_Dsq : ((5 ^ r : Nat) : Int) = D * D := by
    change ((5 ^ (2 * k) : Nat) : Int) = ((5 ^ k : Nat) : Int) * ((5 ^ k : Nat) : Int)
    rw [← Int.natCast_mul, ← Nat.pow_add]
    have he : 2 * k = k + k := by omega
    rw [he]
  have hker_nn : 0 <= kerSkew := Int.natCast_nonneg _
  have hD_nn : 0 <= D := Int.natCast_nonneg _
  have hΔ_pos : 0 < Δ := by
    have hp : (0 : Int) < ((5 ^ (n - k) : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    exact Int.mul_pos (Int.mul_pos (by omega) hp) (Int.mul_pos hL2_pos hL2_pos)
  have hannih_eq : Δ * Δ = 16 * N * kerSkew * ((L2 * L2) * (L2 * L2)) := by
    dsimp only [Δ]
    rw [int_sq_4NL2 ((5 ^ (n - k) : Nat) : Int) (L2 * L2), hpow_nk_sq, ← Int.mul_assoc 16 N kerSkew]
  have hstrong_eq : 4 * N * (L2 * L2) = D * Δ := by
    dsimp only [Δ]
    calc 4 * N * (L2 * L2)
        = 4 * (D * ((5 ^ (n - k) : Nat) : Int)) * (L2 * L2) := by rw [hpow_D]
      _ = (D * (4 * ((5 ^ (n - k) : Nat) : Int))) * (L2 * L2) := by
            rw [Int.mul_left_comm 4 D ((5 ^ (n - k) : Nat) : Int)]
      _ = D * (4 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)) := by
            rw [Int.mul_assoc D (4 * ((5 ^ (n - k) : Nat) : Int)) (L2 * L2)]
  have hpart1_eq : ((5 ^ r : Nat) : Int) * (Δ * Δ) = 16 * (N * N) * ((L2 * L2) * (L2 * L2)) := by
    rw [hannih_eq, int_mul_reassoc_rank ((5 ^ r : Nat) : Int) N kerSkew ((L2 * L2) * (L2 * L2)),
        hpow_ker, int_mul_reassoc_Nsq N ((L2 * L2) * (L2 * L2))]
  exact ⟨hker_nn, hΔ_pos, hL2_pos, hD_nn, hpow_ker, hannih_eq, hstrong_eq, hpart1_eq, hpow_Dsq⟩


/-- Concrete `F_5^2` non-vacuity witness for `m03_rank_cap_power5_budget_exact`
    (`n = 2, r = 2, kerSkew = 1, Δ = 20, L2 = 1, D = 5`, matching a nondegenerate
    skew-symmetric operator on `F_5^2` with `5^2 = 25 = D^2`). -/
theorem nonvacuity_m03_rank_cap_power5_budget_exact :
    ∃ (n r : Nat) (kerSkew Δ L2 D : Int),
      0 < r ∧ 0 < kerSkew ∧ 0 < Δ ∧ 0 < L2 ∧ 0 < D ∧
      ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      Δ * Δ <= 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      4 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      (((5 ^ r : Nat) : Int) * (Δ * Δ) <=
        16 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * ((L2 * L2) * (L2 * L2)) ∧
       ((5 ^ r : Nat) : Int) <= D * D) := by
  refine ⟨2, 2, 1, 20, 1, 5, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  exact m03_rank_cap_power5_budget_exact 2 2 1 20 1 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


/-! ### Part 3: Main Theorem 2 — Unified Conditional 5-Stage M03 Pipeline & Non-Vacuity -/


/-- **MAIN THEOREM 2 (CONDITIONAL `M03` 5-STAGE ALGEBRAIC PIPELINE)**:
    Pure integer conditional implication combining abstract scalar bounds corresponding to
    Stages 1–4 (`#111`, `#112`, `#113`, `#114`, and `#108`):
      * Stage 1 (`h111`): `N^3 * U3^3 <= L2^4 * E_off`
      * Stage 2 (`h112`): `E_off <= 16 * E_hi`
      * Stage 3 (`hrank`, `h113`, `h114`): `5^r * kerSkew <= N`,
        `4 * N * L2^2 <= D * Δ`, and `Δ^2 <= 16 * N * kerSkew * L2^4`
      * Stage 4 (`h108`): `(q + p) * M <= q * 5^{d2} * a0` (passed through verbatim)
    implies simultaneously:
      (1) `N^3 * U3^3 <= 16 * L2^4 * E_hi`,
      (2) `5^r <= D^2`, and
      (3) `(q + p) * M <= q * 5^{d2} * a0`. -/
theorem m03_end_to_end_symplectic_to_quad_atom_pipeline
    (n r d2 : Nat) (L2 U3 E_off E_hi kerSkew Δ D p q M a0 : Int)
    (hker_nn : 0 <= kerSkew) (hΔ_pos : 0 < Δ) (hL2_pos : 0 < L2) (hD_nn : 0 <= D)
    (h111 : ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_off)
    (h112 : E_off <= 16 * E_hi)
    (hrank : ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int))
    (h114 : Δ * Δ <= 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)))
    (h113 : 4 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ)
    (h108 : (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0) :
    let N : Int := ((5 ^ n : Nat) : Int)
    (N * N * N) * (U3 * U3 * U3) <= 16 * ((L2 * L2) * (L2 * L2)) * E_hi ∧
    ((5 ^ r : Nat) : Int) <= D * D ∧
    (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0 := by
  intro N
  have hE : (N * N * N) * (U3 * U3 * U3) <= 16 * ((L2 * L2) * (L2 * L2)) * E_hi := by
    have hm := Int.mul_le_mul_of_nonneg_left h112 (int_sq_nonneg (L2 * L2))
    have hre : ((L2 * L2) * (L2 * L2)) * (16 * E_hi) = 16 * ((L2 * L2) * (L2 * L2)) * E_hi := by
      rw [← Int.mul_assoc, Int.mul_comm ((L2 * L2) * (L2 * L2)) 16]
    rw [hre] at hm
    exact Int.le_trans h111 hm
  have hR :=
    (m03_rank_cap_power5_budget_exact n r kerSkew Δ L2 D hker_nn hΔ_pos hL2_pos hD_nn
      hrank h114 h113).2
  exact ⟨hE, hR, h108⟩


/-- Concrete strictly-positive tight non-vacuity witness for
    `m03_end_to_end_symplectic_to_quad_atom_pipeline`: all 10 hypotheses hold
    simultaneously (with exact equality in all 6 inequalities) at
    `(n, r, d2) = (2, 2, 1)`, `(L2, U3, E_off, E_hi) = (1, 4, 1000000, 62500)`,
    `(kerSkew, Δ, D) = (1, 20, 5)`, `(p, q, M, a0) = (1, 4, 4, 1)`. -/
theorem nonvacuity_m03_symplectic_pipeline :
    ∃ (n r d2 : Nat) (L2 U3 E_off E_hi kerSkew Δ D p q M a0 : Int),
      0 < r ∧ 0 < d2 ∧ 0 < L2 ∧ 0 < U3 ∧ 0 < E_hi ∧ 0 < kerSkew ∧ 0 < Δ ∧ 0 < D ∧
      0 < p ∧ 0 < q ∧ 0 < M ∧ 0 < a0 ∧
      ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * (U3 * U3 * U3) <=
        ((L2 * L2) * (L2 * L2)) * E_off ∧
      E_off <= 16 * E_hi ∧
      ((5 ^ r : Nat) : Int) * kerSkew <= ((5 ^ n : Nat) : Int) ∧
      Δ * Δ <= 16 * ((5 ^ n : Nat) : Int) * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
      4 * ((5 ^ n : Nat) : Int) * (L2 * L2) <= D * Δ ∧
      (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0 ∧
      ((((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * (U3 * U3 * U3) <=
        16 * ((L2 * L2) * (L2 * L2)) * E_hi ∧
       ((5 ^ r : Nat) : Int) <= D * D ∧
       (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0) := by
  refine ⟨2, 2, 1, 1, 4, 1000000, 62500, 1, 20, 5, 1, 4, 4, 1,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact m03_end_to_end_symplectic_to_quad_atom_pipeline
    2 2 1 1 4 1000000 62500 1 20 5 1 4 4 1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


/-- All-dimension simultaneous-tightness non-vacuity family for Theorem 2:
    for EVERY `k, n, d2 : Nat` with `2 * k <= n` and EVERY `L2 > 0`, there exist strictly
    positive integers `(U3, E_off, E_hi, kerSkew, Δ, D, p, q, M, a0)` satisfying ALL
    hypotheses and achieving exact equality in all 3 conclusions of
    `m03_end_to_end_symplectic_to_quad_atom_pipeline`. -/
theorem nonvacuity_m03_pipeline_all_dim_sharp (k n d2 : Nat) (hkn : 2 * k <= n)
    (L2 : Int) (hL2_pos : 0 < L2) :
    let r : Nat := 2 * k
    let N : Int := ((5 ^ n : Nat) : Int)
    let U3 : Int := 4 * (L2 * L2)
    let E_hi : Int := 4 * (N * N * N) * (L2 * L2)
    let E_off : Int := 16 * E_hi
    let kerSkew : Int := ((5 ^ (n - 2 * k) : Nat) : Int)
    let Δ : Int := 4 * ((5 ^ (n - k) : Nat) : Int) * (L2 * L2)
    let D : Int := ((5 ^ k : Nat) : Int)
    let p : Int := 1
    let q : Int := 1
    let M : Int := ((5 ^ d2 : Nat) : Int)
    let a0 : Int := 2
    (N * N * N) * (U3 * U3 * U3) = ((L2 * L2) * (L2 * L2)) * E_off ∧
    E_off = 16 * E_hi ∧
    ((5 ^ r : Nat) : Int) * kerSkew = N ∧
    Δ * Δ = 16 * N * kerSkew * ((L2 * L2) * (L2 * L2)) ∧
    4 * N * (L2 * L2) = D * Δ ∧
    (q + p) * M = q * ((5 ^ d2 : Nat) : Int) * a0 ∧
    ((N * N * N) * (U3 * U3 * U3) <= 16 * ((L2 * L2) * (L2 * L2)) * E_hi ∧
     ((5 ^ r : Nat) : Int) <= D * D ∧
     (q + p) * M <= q * ((5 ^ d2 : Nat) : Int) * a0) := by
  intro r N U3 E_hi E_off kerSkew Δ D p q M a0
  have hsh := m03_rank_cap_sharp_family k n hkn L2 hL2_pos
  have h111_eq : (N * N * N) * (U3 * U3 * U3) = ((L2 * L2) * (L2 * L2)) * E_off := by
    dsimp only [U3, E_off, E_hi]
    have hc : (4 * (L2 * L2)) * (4 * (L2 * L2)) * (4 * (L2 * L2)) =
        64 * ((L2 * L2) * (L2 * L2)) * (L2 * L2) := by
      have h2 : (4 * (L2 * L2)) * (4 * (L2 * L2)) = 16 * ((L2 * L2) * (L2 * L2)) := by
        rw [int_sq_pair 4 (L2 * L2)]
        rfl
      rw [h2, Int.mul_assoc 16 ((L2 * L2) * (L2 * L2)) (4 * (L2 * L2)),
          Int.mul_left_comm ((L2 * L2) * (L2 * L2)) 4 (L2 * L2),
          ← Int.mul_assoc 16 4 (((L2 * L2) * (L2 * L2)) * (L2 * L2)),
          ← Int.mul_assoc (16 * 4) ((L2 * L2) * (L2 * L2)) (L2 * L2)]
      rfl
    have hrhs : ((L2 * L2) * (L2 * L2)) * (16 * (4 * (N * N * N) * (L2 * L2))) =
        (N * N * N) * (64 * ((L2 * L2) * (L2 * L2)) * (L2 * L2)) := by
      calc ((L2 * L2) * (L2 * L2)) * (16 * (4 * (N * N * N) * (L2 * L2)))
          = ((L2 * L2) * (L2 * L2)) * (16 * (4 * ((N * N * N) * (L2 * L2)))) := by
              rw [Int.mul_assoc 4 (N * N * N) (L2 * L2)]
        _ = ((L2 * L2) * (L2 * L2)) * ((16 * 4) * ((N * N * N) * (L2 * L2))) := by
              rw [← Int.mul_assoc 16 4 ((N * N * N) * (L2 * L2))]
        _ = (16 * 4) * (((L2 * L2) * (L2 * L2)) * ((N * N * N) * (L2 * L2))) := by
              rw [Int.mul_left_comm ((L2 * L2) * (L2 * L2)) (16 * 4)]
        _ = (16 * 4) * ((N * N * N) * (((L2 * L2) * (L2 * L2)) * (L2 * L2))) := by
              rw [Int.mul_left_comm ((L2 * L2) * (L2 * L2)) (N * N * N) (L2 * L2)]
        _ = (N * N * N) * ((16 * 4) * (((L2 * L2) * (L2 * L2)) * (L2 * L2))) := by
              rw [Int.mul_left_comm (16 * 4) (N * N * N)]
        _ = (N * N * N) * (64 * ((L2 * L2) * (L2 * L2)) * (L2 * L2)) := by
              rw [← Int.mul_assoc (16 * 4) ((L2 * L2) * (L2 * L2)) (L2 * L2)]
              rfl
    rw [hc, hrhs]
  have h108_eq : (q + p) * M = q * ((5 ^ d2 : Nat) : Int) * a0 := by
    dsimp only [p, q, M, a0]
    rw [Int.one_mul, Int.mul_comm (((5 ^ d2 : Nat) : Int)) 2]
    rfl
  have hpipe := m03_end_to_end_symplectic_to_quad_atom_pipeline
    n r d2 L2 U3 E_off E_hi kerSkew Δ D p q M a0
    hsh.1 hsh.2.1 hsh.2.2.1 hsh.2.2.2.1
    (Int.le_of_eq h111_eq) (Int.le_refl E_off)
    (Int.le_of_eq hsh.2.2.2.2.1)
    (Int.le_of_eq hsh.2.2.2.2.2.1)
    (Int.le_of_eq hsh.2.2.2.2.2.2.1)
    (Int.le_of_eq h108_eq)
  exact ⟨h111_eq, rfl, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1, hsh.2.2.2.2.2.2.1, h108_eq, hpipe⟩


/-! ### Part 4: Main Theorem 3 — `S5` Numerical Comparison & Exponential Domination Ladder -/


/-- Strict monotonicity of positive-exponent natural-number powers `a < b -> a^r < b^r` (`1 <= r`). -/
theorem nat_pow_strict_mono (a b r : Nat) (hab : a < b) (hr : 1 <= r) : a ^ r < b ^ r := by
  induction r with
  | zero =>
    omega
  | succ m ih =>
    cases m with
    | zero =>
      simpa using hab
    | succ s =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ a, Nat.pow_succ b]
      have h1 : a ^ (s + 1) * a <= a ^ (s + 1) * b :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (s + 1) * b < b ^ (s + 1) * b :=
        Nat.mul_lt_mul_of_pos_right ih' (by omega)
      exact Nat.lt_of_le_of_lt h1 h2


/-- **MAIN THEOREM 3 (`S5` 3-WAY NUMERICAL COMPARISON & EXPONENTIAL LADDER)**:
    Verifies the exact `Nat` inequalities comparing the `{0..6}^2` triangular-Behrend
    pigeonhole floor (`4`, since `13 * 3 < 49 <= 13 * 4`), the 1D product square
    `4 * 4 = 16`, and the sizes `17` and `20` (`5 * 4 = 20`, `4 * 20 = 5 * 16`), together
    with strict exponential domination `4^r < 16^r < 17^r < 20^r` for every `r >= 1`.
    (Does not itself construct 3-AP-free subsets `W17` or `W20` or prove `r_3(7) = 4`.) -/
theorem s5_2d_nonconvex_beats_tribehrend_and_1d_product (r : Nat) (hr : 1 <= r) :
    13 * 3 < 49 ∧ 49 <= 13 * 4 ∧ 5 * 4 = 20 ∧ 4 * 20 = 5 * 16 ∧
    4 ^ r < 16 ^ r ∧ 16 ^ r < 17 ^ r ∧ 17 ^ r < 20 ^ r := by
  exact ⟨by decide, by decide, by decide, by decide,
    nat_pow_strict_mono 4 16 r (by omega) hr,
    nat_pow_strict_mono 16 17 r (by omega) hr,
    nat_pow_strict_mono 17 20 r (by omega) hr⟩


/-- Exact all-`r` scaling identity `4^r * 20^r = 5^r * 16^r` quantifying the `(5/4)^r`
    ratio between `20^r` and `16^r` in exact `Nat` arithmetic. -/
theorem s5_2d_nonconvex_ratio_exact (r : Nat) : 4 ^ r * 20 ^ r = 5 ^ r * 16 ^ r := by
  induction r with
  | zero =>
    rfl
  | succ m ih =>
    rw [Nat.pow_succ 4, Nat.pow_succ 20, Nat.pow_succ 5, Nat.pow_succ 16]
    calc (4 ^ m * 4) * (20 ^ m * 20)
        = (4 ^ m * 20 ^ m) * (4 * 20) := by
            rw [Nat.mul_assoc (4 ^ m) 4 (20 ^ m * 20),
                Nat.mul_left_comm 4 (20 ^ m) 20,
                ← Nat.mul_assoc (4 ^ m) (20 ^ m) (4 * 20)]
      _ = (5 ^ m * 16 ^ m) * (5 * 16) := by
            rw [ih]
      _ = (5 ^ m * 5) * (16 ^ m * 16) := by
            rw [Nat.mul_assoc (5 ^ m) (16 ^ m) (5 * 16),
                Nat.mul_left_comm (16 ^ m) 5 16,
                ← Nat.mul_assoc (5 ^ m) 5 (16 ^ m * 16)]


/-! ### Part 5: Main Theorem 4 — Closed Ground Arithmetic Consistency Witness -/


/-- **MAIN THEOREM 4 (CLOSED GROUND ARITHMETIC CONSISTENCY WITNESS)**:
    Certifies five closed ground natural-number arithmetic identities by pure kernel
    `decide` (`111 + 5 = 116`, `16 * 1 = 4 * 4`, `2 * 3 % 5 = 1`, `13 * 13 = 169`,
    `11 * 11 = 121`). This is a closed arithmetic check only and does not mechanically
    verify the compilation, count, or soundness of any external Lean modules. -/
theorem iter121_116kernel_consistency_witness :
    111 + 5 = 116 ∧ 16 * 1 = 4 * 4 ∧ 2 * 3 % 5 = 1 ∧ 13 * 13 = 169 ∧ 11 * 11 = 121 := by
  decide


end Erdos142.Iter121MasterVault
