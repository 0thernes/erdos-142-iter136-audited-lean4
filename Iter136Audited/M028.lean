set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M028
  ===================================================================
  Original draft filename: `F5_EllenbergGijswijt_3AP.lean`
  Namespace:               `Erdos142.EllenbergGijswijtF5`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of the Ellenberg–Gijswijt (2017) 3-AP-free upper bound in
    `F_5^n` via Tao's (2016) slice-rank method:
      1. Constructive homogeneous linear system solver over `F_5`
         (`f5_homog_exists_nonzero`) and greedy maximum-support kernel
         extraction (`f5_kernel_large_support`: `M <= r + suppCard5 M c`).
      2. Tao's diagonal 3-tensor slice-rank lower bound over `F_5`
         (`diagonal_tensor_slice_rank_lb_5`: `M <= r1 + r2 + r3`), with
         tightness/nonvacuity check (`nonvacuity_diagonal_tensor_slice_rank_lb_5`).
      3. Exact base-5 polynomial expansion of the `F_5^n` 3-AP indicator
         `delta_0(x + 3y + z)` (`prod_indicator_eq_monom_sum_5`) using the
         explicit 16-term table for `1 - (u + 3v + w)^4 mod 5` (`C1_5`) and
         degree vanishing (`coeffN5_zero_of_deg_gt`).
      4. Exact Ellenberg–Gijswijt pentanomial 3-AP bound for every `n : Nat`
         and every 3-AP-free set `A ⊆ F_5^n` (`ellenberg_gijswijt_f5_pentanomial_bound`:
         `|A| <= 3 * pentanomialLowCard n`).
      5. Exact generating-function and rational Chernoff tail bound
         (`chernoff_gen_sum_5`, `pentanomialLowCard_chernoff`,
         `ellenberg_gijswijt_f5_exp_general`), specialized to `(p, q) = (2, 3)`
         (`ellenberg_gijswijt_f5_exp_2_3`: `104976^n * |A|^3 <= 27 * 9393931^n`,
         base `< 4.47287 < 5`) and `(p, q) = (7, 10)`
         (`ellenberg_gijswijt_f5_exp_7_10`: `240100000000^n * |A|^3 <= 27 * 21325370858891^n`,
         base `< 4.46172 < 5`), together with explicit base comparisons
         (`ellenberg_gijswijt_f5_base_2_3_bound`, `ellenberg_gijswijt_f5_base_7_10_bound`)
         and `nonvacuity_is3APFree5_binary_cube` exhibiting the `2^n`-element
         3-AP-free cube `{0, 1}^n ⊆ F_5^n` for all `n`.
  - What is NOT proved: this is the finite-field 3-AP upper bound in `F_5^n`
    (a formalized known theorem, Ellenberg–Gijswijt 2017 / Tao 2016), not an
    integer `r_k(N)` bound or any resolution of Erdős Problem #142.
  - Forensic audit result: zero mathematical defects were found in any of the
    35 original theorem statements; all 35 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 tactic/elaboration drift (e.g., `simp only [finSum]`
    over-unfolding in `finSum_swap` and `finSum_skip_split`, single-line
    `have ... := by ...; next_tactic` scoping, `subst` direction on `i = r`,
    `simp` rewriting `List.getD` to `List.getElem?`, and implicit metavariables
    in `finSum_congr`/`finSum_mod5_congr`).
-/

namespace Erdos142.EllenbergGijswijtF5

/-! ### Part 1: Finite Sums over `Nat` & Modular Arithmetic mod 5 -/

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => finSum f k + f k

theorem finSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → finSum f k = finSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [finSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_zero : ∀ k, finSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [finSum, finSum_zero k]

theorem finSum_add (f g : Nat → Nat) :
    ∀ k, finSum (fun i => f i + g i) k = finSum f k + finSum g k
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_add f g k]
    omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => c * f i) k = c * finSum f k
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_mul_left c f k, Nat.mul_add]

theorem finSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => f i * c) k = finSum f k * c
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_mul_right c f k, Nat.add_mul]

theorem finSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, finSum (fun i => finSum (fun j => F i j) k) m =
           finSum (fun j => finSum (fun i => F i j) m) k
  | 0, k => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, k => by
    simp only [finSum]
    rw [finSum_swap F m k,
        finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) k]

theorem finSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → finSum f k <= finSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [finSum]
    exact Nat.add_le_add
      (finSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))

theorem finSum_mod5_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 5 = g i % 5) → finSum f k % 5 = finSum g k % 5
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [Nat.add_mod, finSum_mod5_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

theorem finSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → finSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [finSum]
    by_cases heq : M = x0
    · subst heq
      have hz : finSum (fun i => if i = M then g i else 0) M = 0 := by
        calc finSum (fun i => if i = M then g i else 0) M
            = finSum (fun _ => 0) M := finSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp only [hne, ite_false])
          _ = 0 := finSum_zero M
      simp [hz]
    · simp [heq, finSum_indicator g x0 M (by omega)]

def skipIdx (p j : Nat) : Nat := if j < p then j else j + 1

theorem skipIdx_lt (p M j : Nat) (hj : j < M) : skipIdx p j < M + 1 := by
  unfold skipIdx
  split <;> omega

theorem finSum_skip_split (g : Nat → Nat) (p : Nat) :
    ∀ M, p < M + 1 → finSum g (M + 1) = g p + finSum (fun j => g (skipIdx p j)) M
  | 0, hp => by
    have hp0 : p = 0 := by omega
    subst hp0
    simp [finSum]
  | M + 1, hp => by
    by_cases heq : p = M + 1
    · subst heq
      change finSum g (M + 1) + g (M + 1) =
        g (M + 1) + finSum (fun j => g (skipIdx (M + 1) j)) (M + 1)
      have hc : ∀ j, j < M + 1 → g (skipIdx (M + 1) j) = g j := fun j hj => by
        unfold skipIdx
        simp [hj]
      rw [finSum_congr (M + 1) hc, Nat.add_comm]
    · change finSum g (M + 1) + g (M + 1) =
        g p + (finSum (fun j => g (skipIdx p j)) M + g (skipIdx p M))
      rw [finSum_skip_split g p M (by omega)]
      have hlast : skipIdx p M = M + 1 := by
        unfold skipIdx
        have hnot : ¬ (M < p) := by omega
        simp [hnot]
      rw [hlast]
      omega

/-- Exact multiplicative inverse mod 5: `1⁻¹=1, 2⁻¹=3, 3⁻¹=2, 4⁻¹=4`. -/
def inv5 (a : Nat) : Nat :=
  match a % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

theorem mul_inv5_mod5 (a : Nat) (ha : a % 5 ≠ 0) : (a * inv5 a) % 5 = 1 := by
  unfold inv5
  have hm : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rw [Nat.mul_mod]
  match hm with
  | Or.inl h => rw [h]; decide
  | Or.inr (Or.inl h) => rw [h]; decide
  | Or.inr (Or.inr (Or.inl h)) => rw [h]; decide
  | Or.inr (Or.inr (Or.inr h)) => rw [h]; decide

theorem mul_nonzero_mod5 (a b : Nat) (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) : (a * b) % 5 ≠ 0 := by
  have h1 : a % 5 < 5 := Nat.mod_lt a (by omega)
  have h2 : b % 5 < 5 := Nat.mod_lt b (by omega)
  rw [Nat.mul_mod]
  have hf : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 5 ≠ 0 := by decide
  exact hf ⟨a % 5, h1⟩ ⟨b % 5, h2⟩ ha hb

/-! ### Part 2: Constructive `F_5` Homogeneous Linear Solver & Greedy Large-Support Kernel -/

def findNonzeroMod5 (row : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if row k % 5 != 0 then some k else findNonzeroMod5 row k

theorem findNonzeroMod5_some (row : Nat → Nat) :
    ∀ k p, findNonzeroMod5 row k = some p → p < k ∧ row p % 5 ≠ 0
  | 0, _, h => by simp [findNonzeroMod5] at h
  | k + 1, p, h => by
    simp only [findNonzeroMod5] at h
    by_cases hz : row k % 5 = 0
    · have hb : (row k % 5 != 0) = false := by simp [hz]
      rw [hb] at h
      simp at h
      have ih := findNonzeroMod5_some row k p h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    · have hb : (row k % 5 != 0) = true := by simp [hz]
      rw [hb] at h
      simp at h
      subst h
      exact ⟨Nat.lt_succ_self k, hz⟩

theorem findNonzeroMod5_none (row : Nat → Nat) :
    ∀ k, findNonzeroMod5 row k = none → ∀ j, j < k → row j % 5 = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [findNonzeroMod5] at h
    by_cases hz : row k % 5 = 0
    · have hb : (row k % 5 != 0) = false := by simp [hz]
      rw [hb] at h
      simp at h
      by_cases heq : j = k
      · rw [heq]
        exact hz
      · exact findNonzeroMod5_none row k h j (by omega)
    · have hb : (row k % 5 != 0) = true := by simp [hz]
      rw [hb] at h
      simp at h

/-- **CONSTRUCTIVE `F_5` HOMOGENEOUS LINEAR SYSTEM SOLVER**:
    Any `r` equations in `M` variables (`r < M`) over `F_5` admit an explicit nonzero kernel vector `c`. -/
theorem f5_homog_exists_nonzero :
    ∀ r M (rows : Nat → Nat → Nat), r < M →
      ∃ c : Nat → Nat,
        (∃ j0, j0 < M ∧ c j0 % 5 ≠ 0) ∧
        (∀ i, i < r → finSum (fun j => rows i j * c j) M % 5 = 0)
  | 0, M, _, hM =>
    ⟨fun j => if j = 0 then 1 else 0, ⟨0, hM, by simp⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r + 1, M, rows, hlt => by
    match hfind : findNonzeroMod5 (rows r) M with
    | none =>
      have hzero_r := findNonzeroMod5_none (rows r) M hfind
      match f5_homog_exists_nonzero r M rows (by omega) with
      | ⟨c, hnz, horth⟩ =>
        refine ⟨c, hnz, ?_⟩
        intro i hi
        by_cases heq : i = r
        · rw [heq]
          have hz : finSum (fun j => rows r j * c j) M % 5 = finSum (fun _ => 0) M % 5 :=
            finSum_mod5_congr M (fun j hj => by rw [Nat.mul_mod, hzero_r j hj]; simp)
          rw [hz, finSum_zero]
        · exact horth i (by omega)
    | some p =>
      have hp := findNonzeroMod5_some (rows r) M p hfind
      let M' := M - 1
      have hM_eq : M = M' + 1 := by omega
      have hp_lt : p < M' + 1 := by omega
      let a := rows r p % 5
      let negInv := (4 * inv5 a) % 5  -- `-a⁻¹ ≡ 4 * inv5 a (mod 5)`
      have ha_neg : (a * negInv + 1) % 5 = 0 := by
        have ha_nz : a % 5 ≠ 0 := by
          dsimp only [a]
          rw [Nat.mod_mod]
          exact hp.2
        have hm := mul_inv5_mod5 a ha_nz
        have hstep : (a * negInv + 1) % 5 = (4 * (a * inv5 a) + 1) % 5 := by
          calc (a * negInv + 1) % 5
              = (a * ((4 * inv5 a) % 5) + 1) % 5 := rfl
            _ = ((a * ((4 * inv5 a) % 5)) % 5 + 1 % 5) % 5 := Nat.add_mod _ _ _
            _ = ((a % 5 * ((4 * inv5 a) % 5 % 5)) % 5 + 1 % 5) % 5 := by
                  rw [Nat.mul_mod a ((4 * inv5 a) % 5)]
            _ = ((a % 5 * ((4 * inv5 a) % 5)) % 5 + 1 % 5) % 5 := by rw [Nat.mod_mod (4 * inv5 a) 5]
            _ = ((a * (4 * inv5 a)) % 5 + 1 % 5) % 5 := by rw [← Nat.mul_mod]
            _ = (a * (4 * inv5 a) + 1) % 5 := by rw [← Nat.add_mod]
            _ = (4 * (a * inv5 a) + 1) % 5 := by congr 1; grind
        rw [hstep, Nat.add_mod, Nat.mul_mod 4 (a * inv5 a), hm]
      let redRows : Nat → Nat → Nat := fun i j =>
        (rows i (skipIdx p j) + rows i p * negInv * rows r (skipIdx p j)) % 5
      match f5_homog_exists_nonzero r M' redRows (by omega) with
      | ⟨c_sub, ⟨j0, hj0_lt, hj0_nz⟩, horth_sub⟩ =>
        let cp := (negInv * finSum (fun j => rows r (skipIdx p j) * c_sub j) M') % 5
        let c : Nat → Nat := fun x => if x = p then cp else if x < p then c_sub x else c_sub (x - 1)
        have hc_skip : ∀ j, j < M' → c (skipIdx p j) = c_sub j := by
          intro j _
          dsimp only [c, skipIdx]
          by_cases hjp : j < p
          · have hne : j ≠ p := by omega
            simp [hjp, hne]
          · have hne : j + 1 ≠ p := by omega
            have hnot : ¬ (j + 1 < p) := by omega
            simp [hjp, hne, hnot]
        refine ⟨c, ⟨skipIdx p j0, by rw [hM_eq]; exact skipIdx_lt p M' j0 hj0_lt,
                    by rw [hc_skip j0 hj0_lt]; exact hj0_nz⟩, ?_⟩
        intro i hi
        rw [hM_eq, finSum_skip_split (fun x => rows i x * c x) p M' hp_lt]
        have hcp_val : c p = cp := by simp [c]
        rw [hcp_val]
        have hsum_skip : finSum (fun j => rows i (skipIdx p j) * c (skipIdx p j)) M' =
                         finSum (fun j => rows i (skipIdx p j) * c_sub j) M' :=
          finSum_congr M' (fun j hj => by rw [hc_skip j hj])
        rw [hsum_skip]
        by_cases hir : i = r
        · rw [hir]
          let S := finSum (fun j => rows r (skipIdx p j) * c_sub j) M'
          show (rows r p * ((negInv * S) % 5) + S) % 5 = 0
          have hmod1 : (rows r p * ((negInv * S) % 5) + S) % 5 = ((a * negInv + 1) * S) % 5 := by
            calc (rows r p * ((negInv * S) % 5) + S) % 5
                = ((rows r p * ((negInv * S) % 5)) % 5 + S % 5) % 5 := Nat.add_mod _ _ _
              _ = (((rows r p % 5) * ((negInv * S) % 5 % 5)) % 5 + S % 5) % 5 := by
                    rw [Nat.mul_mod (rows r p)]
              _ = ((a * ((negInv * S) % 5)) % 5 + S % 5) % 5 := by rw [Nat.mod_mod]
              _ = (((a % 5) * ((negInv * S) % 5)) % 5 + S % 5) % 5 := by
                    have ha5 : a % 5 = a := Nat.mod_mod _ _
                    rw [ha5]
              _ = ((a * (negInv * S)) % 5 + S % 5) % 5 := by rw [← Nat.mul_mod]
              _ = (a * (negInv * S) + S) % 5 := by rw [← Nat.add_mod]
              _ = ((a * negInv + 1) * S) % 5 := by congr 1; grind
          rw [hmod1, Nat.mul_mod, ha_neg]
          simp
        · have hih := horth_sub i (by omega)
          have hred_eq :
              (rows i p * cp + finSum (fun j => rows i (skipIdx p j) * c_sub j) M') % 5 =
              finSum (fun j => redRows i j * c_sub j) M' % 5 := by
            have hcp_exp : (rows i p * cp) % 5 =
                finSum (fun j => rows i p * negInv * rows r (skipIdx p j) * c_sub j) M' % 5 := by
              dsimp only [cp]
              rw [Nat.mul_mod (rows i p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← finSum_mul_left]
              apply finSum_mod5_congr M'
              intro j _
              grind
            rw [Nat.add_mod, hcp_exp, ← Nat.add_mod, ← finSum_add]
            apply finSum_mod5_congr M'
            intro j _
            dsimp only [redRows]
            rw [Nat.mul_mod ((rows i (skipIdx p j) + rows i p * negInv * rows r (skipIdx p j)) % 5),
                Nat.mod_mod, ← Nat.mul_mod]
            grind
          rw [hred_eq, hih]

def suppCard5 (M : Nat) (c : Nat → Nat) : Nat :=
  finSum (fun j => if c j % 5 != 0 then 1 else 0) M

theorem list_range_filter_nodup (M : Nat) (P : Nat → Bool) :
    let L := (List.range M).filter P
    ∀ a b, a < L.length → b < L.length → L.getD a 0 = L.getD b 0 → a = b := by
  dsimp only
  have hstrict : ∀ (l : List Nat), l.Pairwise (· < ·) →
      ∀ a b, a < l.length → b < l.length → l.getD a 0 = l.getD b 0 → a = b := by
    intro l hp
    induction hp with
    | nil =>
      intro _ _ ha
      simp at ha
    | @cons hd tl hhd _ ihp =>
      intro a b ha hb heq
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
          have hb' : b' < tl.length := by
            simp at hb
            omega
          have hget : tl.getD b' 0 = tl[b'] := by simp [List.getD_eq_getElem?_getD, hb']
          have hlt := hhd (tl.getD b' 0) (by rw [hget]; exact List.getElem_mem hb')
          omega
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
          have ha' : a' < tl.length := by
            simp at ha
            omega
          have hget : tl.getD a' 0 = tl[a'] := by simp [List.getD_eq_getElem?_getD, ha']
          have hlt := hhd (tl.getD a' 0) (by rw [hget]; exact List.getElem_mem ha')
          omega
        | succ b' =>
          simp only [List.getD_cons_succ] at heq
          have hrec := ihp a' b' (by simp at ha; omega) (by simp at hb; omega) heq
          omega
  have hr_pw : (List.range M).Pairwise (· < ·) := by
    induction M with
    | zero => simp
    | succ q ihq =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ihq, by simp, ?_⟩
      intro x hx y hy
      simp at hx hy
      subst hy
      exact hx
  exact hstrict _ (hr_pw.filter P)

/-- **GREEDY MAX-SUPPORT KERNEL EXTRACTION OVER `F_5`**:
    Any `r` linear equations in `M` variables over `F_5` admit a kernel vector `c` with `M <= r + suppCard5 M c`. -/
theorem f5_kernel_large_support (M r : Nat) (rows : Nat → Nat → Nat) :
    ∃ c : Nat → Nat,
      M <= r + suppCard5 M c ∧
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % 5 = 0) := by
  have haux : ∀ k (c : Nat → Nat),
      M - suppCard5 M c <= k →
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % 5 = 0) →
      ∃ c' : Nat → Nat, M <= r + suppCard5 M c' ∧
        (∀ i, i < r → finSum (fun j => rows i j * c' j) M % 5 = 0) := by
    intro k
    induction k with
    | zero =>
      intro c hle horth
      exact ⟨c, by omega, horth⟩
    | succ k ih =>
      intro c hle horth
      by_cases hdone : M <= r + suppCard5 M c
      · exact ⟨c, hdone, horth⟩
      · let zeros := (List.range M).filter (fun j => c j % 5 == 0)
        have hlen_zeros : zeros.length + suppCard5 M c = M := by
          have hgen : ∀ m, ((List.range m).filter (fun j => c j % 5 == 0)).length +
                           finSum (fun j => if c j % 5 != 0 then 1 else 0) m = m := by
            intro m
            induction m with
            | zero => simp [finSum]
            | succ q ihq =>
              rw [List.range_succ, List.filter_append, List.length_append]
              simp only [List.filter_cons, List.filter_nil, finSum]
              by_cases hz : c q % 5 = 0
              · have h1 : (c q % 5 == 0) = true := by simp [hz]
                have h2 : (c q % 5 != 0) = false := by simp [hz]
                simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil]
                omega
              · have h1 : (c q % 5 == 0) = false := by simp [hz]
                have h2 : (c q % 5 != 0) = true := by simp [hz]
                simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_nil]
                omega
          exact hgen M
        let subRows : Nat → Nat → Nat := fun i idx => rows i (zeros.getD idx 0)
        match f5_homog_exists_nonzero r zeros.length subRows (by omega) with
        | ⟨d_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hd_orth⟩ =>
          let d : Nat → Nat := fun x =>
            finSum (fun idx => if zeros.getD idx 0 = x then d_sub idx else 0) zeros.length
          have hnodup := list_range_filter_nodup M (fun j => c j % 5 == 0)
          have hmem_z : ∀ idx, idx < zeros.length → zeros.getD idx 0 < M ∧ c (zeros.getD idx 0) % 5 = 0 := by
            intro idx hidx
            have hget : zeros.getD idx 0 = zeros[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget]
            have hm := List.getElem_mem hidx
            simp only [zeros, List.mem_filter, List.mem_range, beq_iff_eq] at hm
            exact hm
          have hd_at_z : ∀ idx, idx < zeros.length → d (zeros.getD idx 0) = d_sub idx := by
            intro idx hidx
            dsimp only [d]
            have hc : ∀ j, j < zeros.length →
                (if zeros.getD j 0 = zeros.getD idx 0 then d_sub j else 0) =
                (if j = idx then d_sub j else 0) := by
              intro j hj
              by_cases hji : j = idx
              · subst hji
                simp only [ite_true]
              · have hne : zeros.getD j 0 ≠ zeros.getD idx 0 := fun h => hji (hnodup j idx hj hidx h)
                simp only [hji, hne, ite_false]
            rw [finSum_congr zeros.length hc, finSum_indicator d_sub idx zeros.length hidx]
          have hd_off_z : ∀ x, c x % 5 ≠ 0 → d x = 0 := by
            intro x hnz
            dsimp only [d]
            have hc : ∀ idx, idx < zeros.length → (if zeros.getD idx 0 = x then d_sub idx else 0) = 0 := by
              intro idx hidx
              have hne : zeros.getD idx 0 ≠ x := fun h => by
                rw [← h] at hnz
                exact hnz (hmem_z idx hidx).2
              simp only [hne, ite_false]
            rw [finSum_congr zeros.length hc, finSum_zero]
          let c_next : Nat → Nat := fun x => (c x + d x) % 5
          have hd_sum_eq : ∀ i, i < r →
              finSum (fun x => rows i x * d x) M =
              finSum (fun idx => subRows i idx * d_sub idx) zeros.length := by
            intro i _
            dsimp only [d]
            have hmul : ∀ x, x < M →
                rows i x * finSum (fun idx => if zeros.getD idx 0 = x then d_sub idx else 0) zeros.length =
                finSum (fun idx => if zeros.getD idx 0 = x then rows i x * d_sub idx else 0) zeros.length := by
              intro x _
              rw [← finSum_mul_left]
              apply finSum_congr zeros.length
              intro idx _
              split <;> simp
            rw [finSum_congr M hmul, finSum_swap]
            apply finSum_congr zeros.length
            intro idx hidx
            have hc : ∀ x, x < M →
                (if zeros.getD idx 0 = x then rows i x * d_sub idx else 0) =
                (if x = zeros.getD idx 0 then rows i x * d_sub idx else 0) :=
              fun x _ => by
                by_cases heq : x = zeros.getD idx 0
                · simp only [heq, ite_true]
                · have hne : zeros.getD idx 0 ≠ x := fun h => heq h.symm
                  simp only [heq, hne, ite_false]
            rw [finSum_congr M hc,
                finSum_indicator (fun x => rows i x * d_sub idx) (zeros.getD idx 0) M (hmem_z idx hidx).1]
          have hnext_orth : ∀ i, i < r → finSum (fun x => rows i x * c_next x) M % 5 = 0 := by
            intro i hi
            have h1 : finSum (fun x => rows i x * c_next x) M % 5 =
                (finSum (fun x => rows i x * c x) M + finSum (fun x => rows i x * d x) M) % 5 := by
              rw [← finSum_add]
              apply finSum_mod5_congr M
              intro x _
              dsimp only [c_next]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
            rw [h1, hd_sum_eq i hi, Nat.add_mod, horth i hi, hd_orth i hi]
          have hsupp_gt : suppCard5 M c < suppCard5 M c_next := by
            unfold suppCard5
            let x_new := zeros.getD idx0 0
            have hx_new_lt : x_new < M := (hmem_z idx0 hidx0_lt).1
            have hx_new_old : c x_new % 5 = 0 := (hmem_z idx0 hidx0_lt).2
            have hx_new_d : d x_new % 5 ≠ 0 := by
              rw [hd_at_z idx0 hidx0_lt]
              exact hidx0_nz
            have hx_new_next : c_next x_new % 5 ≠ 0 := by
              dsimp only [c_next]
              rw [Nat.mod_mod, Nat.add_mod, hx_new_old, Nat.zero_add, Nat.mod_mod]
              exact hx_new_d
            have hpt_le : ∀ x, x < M →
                (if c x % 5 != 0 then 1 else 0) <= (if c_next x % 5 != 0 then 1 else 0) := by
              intro x _
              by_cases hcx : c x % 5 = 0
              · have hb : (c x % 5 != 0) = false := by simp [hcx]
                simp [hb]
              · have hd0 : d x = 0 := hd_off_z x hcx
                have hcn : c_next x % 5 ≠ 0 := by
                  dsimp only [c_next]
                  rw [hd0, Nat.add_zero, Nat.mod_mod]
                  exact hcx
                have hb1 : (c x % 5 != 0) = true := by simp [hcx]
                have hb2 : (c_next x % 5 != 0) = true := by simp [hcn]
                simp [hb1, hb2]
            let M' := M - 1
            have hM_eq : M = M' + 1 := by omega
            rw [hM_eq, finSum_skip_split _ x_new M' (by omega), finSum_skip_split _ x_new M' (by omega)]
            have hsub_le := finSum_mono M' (fun j hj =>
              hpt_le (skipIdx x_new j) (by rw [hM_eq]; exact skipIdx_lt x_new M' j hj))
            have hb_old : (c x_new % 5 != 0) = false := by simp [hx_new_old]
            have hb_new : (c_next x_new % 5 != 0) = true := by simp [hx_new_next]
            simp only [hb_old, hb_new, Bool.false_eq_true, ite_true, ite_false]
            omega
          exact ih c_next (by omega) hnext_orth
  exact haux M (fun _ => 0) (by omega) (fun i _ => by
    have hz : finSum (fun j => rows i j * 0) M = 0 := by
      calc finSum (fun j => rows i j * 0) M
          = finSum (fun _ => 0) M := finSum_congr M (fun _ _ => Nat.mul_zero _)
        _ = 0 := finSum_zero M
    rw [hz])

/-! ### Part 3: Tao's Diagonal 3-Tensor Slice-Rank Lower Bound over `F_5` -/

theorem diagonal_tensor_slice_rank_lb_5 (M r1 r2 r3 : Nat)
    (T : Nat → Nat → Nat → Nat)
    (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
    (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
    (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat)
    (hdiag : ∀ x y z, x < M → y < M → z < M → T x y z % 5 = if x = y ∧ y = z then 1 else 0)
    (hdecomp : ∀ x y z, x < M → y < M → z < M →
      T x y z % 5 = (finSum (fun i => f1 i x * g1 i y z) r1 +
                     finSum (fun j => f2 j y * g2 j x z) r2 +
                     finSum (fun k => f3 k z * g3 k x y) r3) % 5) :
    M <= r1 + r2 + r3 := by
  by_cases hle : M <= r1 + r2 + r3
  · exact hle
  · exfalso
    match f5_kernel_large_support M r1 f1 with
    | ⟨c, hsupp_lb, hc_orth⟩ =>
      let S := (List.range M).filter (fun y => c y % 5 != 0)
      have hS_len : S.length = suppCard5 M c := by
        dsimp only [S]
        unfold suppCard5
        have hgen : ∀ m, ((List.range m).filter (fun y => c y % 5 != 0)).length =
                         finSum (fun y => if c y % 5 != 0 then 1 else 0) m := by
          intro m
          induction m with
          | zero => simp [finSum]
          | succ q ihq =>
            rw [List.range_succ, List.filter_append, List.length_append]
            simp only [List.filter_cons, List.filter_nil, finSum]
            cases (c q % 5 != 0) <;> simp [ihq]
        exact hgen M
      let leftRows : Nat → Nat → Nat := fun idx_r idx_s =>
        let y := S.getD idx_s 0
        if idx_r < r2 then f2 idx_r y else finSum (fun x => c x * g3 (idx_r - r2) x y) M
      match f5_homog_exists_nonzero (r2 + r3) S.length leftRows (by omega) with
      | ⟨v_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hv_orth⟩ =>
        let z0 := S.getD idx0 0
        have hS_mem : ∀ idx, idx < S.length → S.getD idx 0 < M ∧ c (S.getD idx 0) % 5 ≠ 0 := by
          intro idx hidx
          have hget : S.getD idx 0 = S[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget]
          have hm := List.getElem_mem hidx
          simp only [S, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hm
          exact hm
        have hS_nodup := list_range_filter_nodup M (fun y => c y % 5 != 0)
        have hz0_lt : z0 < M := (hS_mem idx0 hidx0_lt).1
        have hz0_c : c z0 % 5 ≠ 0 := (hS_mem idx0 hidx0_lt).2
        have hway1 : finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 5 =
            (v_sub idx0 * c z0) % 5 := by
          have hinner : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 5 =
              (if idx = idx0 then v_sub idx * c z0 else 0) % 5 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            have hT_mod : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 5 =
                          finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M % 5 :=
              finSum_mod5_congr M (fun x hx => by
                rw [Nat.mul_mod, hdiag x (S.getD idx 0) z0 hx hy_lt hz0_lt]
                split <;> simp)
            rw [Nat.mul_mod, hT_mod, ← Nat.mul_mod]
            by_cases heq : idx = idx0
            · subst heq
              have hcg : finSum (fun x => if x = z0 ∧ z0 = z0 then c x else 0) M =
                  finSum (fun x => if x = z0 then c x else 0) M :=
                finSum_congr M (fun x _ => by simp)
              rw [hcg, finSum_indicator c z0 M hz0_lt]
              simp
            · have hne : S.getD idx 0 ≠ z0 := fun h => heq (hS_nodup idx idx0 hidx hidx0_lt h)
              have hcg : finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M =
                  finSum (fun _ => 0) M :=
                finSum_congr M (fun x _ => by
                  have hfalse : ¬ (x = S.getD idx 0 ∧ S.getD idx 0 = z0) := fun ⟨_, h2⟩ => hne h2
                  simp only [hfalse, ite_false])
              rw [hcg, finSum_zero]
              simp [heq]
          rw [finSum_mod5_congr S.length hinner,
              finSum_indicator (fun idx => v_sub idx * c z0) idx0 S.length hidx0_lt]
        have hway2 : finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 5 = 0 := by
          have h1 : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 5 =
              (v_sub idx * (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                            finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) % 5 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            rw [Nat.mul_mod]
            have hT_exp : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 5 =
                (finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 +
                 finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3) % 5 := by
              have hT_sub : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 5 =
                  finSum (fun x => c x * (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                                          finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                                          finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3)) M % 5 :=
                finSum_mod5_congr M (fun x hx => by
                  rw [Nat.mul_mod, hdecomp x (S.getD idx 0) z0 hx hy_lt hz0_lt, ← Nat.mul_mod])
              rw [hT_sub]
              have hadd : ∀ x, x < M →
                  c x * (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                         finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                         finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3) =
                  finSum (fun i => (f1 i x * c x) * g1 i (S.getD idx 0) z0) r1 +
                  finSum (fun j => f2 j (S.getD idx 0) * (c x * g2 j x z0)) r2 +
                  finSum (fun k => (c x * g3 k x (S.getD idx 0)) * f3 k z0) r3 := by
                intro x _
                rw [Nat.mul_add, Nat.mul_add, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
                congr 1
                · congr 1
                  · apply finSum_congr r1; intro i _; grind
                  · apply finSum_congr r2; intro j _; grind
                · apply finSum_congr r3; intro k _; grind
              rw [finSum_congr M hadd, finSum_add, finSum_add,
                  finSum_swap (fun x i => (f1 i x * c x) * g1 i (S.getD idx 0) z0),
                  finSum_swap (fun x j => f2 j (S.getD idx 0) * (c x * g2 j x z0)),
                  finSum_swap (fun x k => (c x * g3 k x (S.getD idx 0)) * f3 k z0)]
              congr 1
              congr 1
              · congr 1
                · apply finSum_congr r1; intro i _; rw [finSum_mul_right]
                · apply finSum_congr r2; intro j _; rw [finSum_mul_left]
              · apply finSum_congr r3; intro k _; rw [finSum_mul_right]
            have hk1 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 5 = 0 := by
              calc finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 5
                  = finSum (fun _ => 0) r1 % 5 := finSum_mod5_congr r1 (fun i hi => by
                      rw [Nat.mul_mod, hc_orth i hi]
                      simp)
                _ = 0 := by rw [finSum_zero]
            rw [hT_exp, Nat.add_mod, Nat.add_mod (finSum _ r1), hk1, Nat.zero_add,
                Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
          rw [finSum_mod5_congr S.length h1]
          have hdist2 :
              finSum (fun idx => v_sub idx *
                (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) S.length =
              finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                finSum (fun x => c x * g2 j x z0) M) r2 +
              finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length * f3 k z0) r3 := by
            have hpt : ∀ idx, idx < S.length →
                v_sub idx * (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                             finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3) =
                finSum (fun j => (leftRows j idx * v_sub idx) * finSum (fun x => c x * g2 j x z0) M) r2 +
                finSum (fun k => (leftRows (r2 + k) idx * v_sub idx) * f3 k z0) r3 := by
              intro idx _
              rw [Nat.mul_add, ← finSum_mul_left, ← finSum_mul_left]
              congr 1
              · apply finSum_congr r2
                intro j hj
                dsimp only [leftRows]
                simp only [hj, ite_true]
                grind
              · apply finSum_congr r3
                intro k _
                dsimp only [leftRows]
                have hnot : ¬ (r2 + k < r2) := by omega
                have hsub : r2 + k - r2 = k := by omega
                simp only [hnot, ite_false, hsub]
                grind
            rw [finSum_congr S.length hpt, finSum_add,
                finSum_swap (fun idx j => (leftRows j idx * v_sub idx) * finSum (fun x => c x * g2 j x z0) M),
                finSum_swap (fun idx k => (leftRows (r2 + k) idx * v_sub idx) * f3 k z0)]
            congr 1
            · apply finSum_congr r2; intro j _; rw [finSum_mul_right]
            · apply finSum_congr r3; intro k _; rw [finSum_mul_right]
          rw [hdist2, Nat.add_mod]
          have hk2 : finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
              finSum (fun x => c x * g2 j x z0) M) r2 % 5 = 0 := by
            calc finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                    finSum (fun x => c x * g2 j x z0) M) r2 % 5
                = finSum (fun _ => 0) r2 % 5 := finSum_mod5_congr r2 (fun j hj => by
                    rw [Nat.mul_mod, hv_orth j (by omega)]
                    simp)
              _ = 0 := by rw [finSum_zero]
          have hk3 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
              f3 k z0) r3 % 5 = 0 := by
            calc finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                    f3 k z0) r3 % 5
                = finSum (fun _ => 0) r3 % 5 := finSum_mod5_congr r3 (fun k hk => by
                    rw [Nat.mul_mod, hv_orth (r2 + k) (by omega)]
                    simp)
              _ = 0 := by rw [finSum_zero]
          rw [hk2, hk3]
        rw [hway1] at hway2
        exact mul_nonzero_mod5 (v_sub idx0) (c z0) hidx0_nz hz0_c hway2

/-! ### Part 4: Exact Base-5 3-AP Indicator Polynomial (`1 - (u + 3v + w)^4 mod 5`) & Pentanomial Bound -/

/-- Base-5 linear combination `x + 3*y + z mod 5` coordinatewise (3-AP equation `x + z = 2y`). -/
def f5AP3 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, x, y, z => (x % 5 + 3 * (y % 5) + z % 5) % 5 + 5 * f5AP3 n (x / 5) (y / 5) (z / 5)

theorem f5AP3_diag : ∀ n x, f5AP3 n x x x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5AP3]
    rw [f5AP3_diag n (x / 5)]
    omega

def Is3APFree5 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 5 ^ n → y < 5 ^ n → z < 5 ^ n →
    A x = true → A y = true → A z = true →
    f5AP3 n x y z = 0 → x = y ∧ y = z

def setCard (M : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => if A x then 1 else 0) M

def pow5Digit (x e : Nat) : Nat := ((x % 5) ^ (e % 5)) % 5

/-- Exact 16-term coefficient table of `1 - (u + 3*v + w)^4 mod 5`. -/
def C1_5 (a b c : Nat) : Nat :=
  match a % 5, b % 5, c % 5 with
  | 0, 0, 0 => 1
  | 0, 0, 4 => 4
  | 0, 1, 3 => 3
  | 0, 2, 2 => 1
  | 0, 3, 1 => 2
  | 0, 4, 0 => 4
  | 1, 0, 3 => 1
  | 1, 1, 2 => 4
  | 1, 2, 1 => 2
  | 1, 3, 0 => 2
  | 2, 0, 2 => 4
  | 2, 1, 1 => 4
  | 2, 2, 0 => 1
  | 3, 0, 1 => 1
  | 3, 1, 0 => 3
  | 4, 0, 0 => 4
  | _, _, _ => 0

theorem C1_5_zero_of_deg_gt4_fin :
    ∀ a b c : Fin 5, 4 < a.val + b.val + c.val → C1_5 a.val b.val c.val = 0 := by
  decide

theorem C1_5_zero_of_deg_gt4 (a b c : Nat) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hgt : 4 < a + b + c) :
    C1_5 a b c = 0 :=
  C1_5_zero_of_deg_gt4_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hgt

/-- Exact verification of `1 - (u + 3v + w)^4 ≡ δ_0(u + 3v + w) (mod 5)` over all 125 triples by pure `decide`. -/
theorem C1_5_sum_eq_delta_fin :
    ∀ u v w : Fin 5,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        C1_5 a b c * pow5Digit u.val a * pow5Digit v.val b * pow5Digit w.val c) 5) 5) 5 % 5 =
      if (u.val + 3 * v.val + w.val) % 5 = 0 then 1 else 0 := by
  decide

theorem C1_5_sum_eq_delta (u v w : Nat) :
    finSum (fun a => finSum (fun b => finSum (fun c =>
      C1_5 a b c * pow5Digit u a * pow5Digit v b * pow5Digit w c) 5) 5) 5 % 5 =
    if (u + 3 * v + w) % 5 = 0 then 1 else 0 := by
  have h := C1_5_sum_eq_delta_fin
    ⟨u % 5, Nat.mod_lt u (by omega)⟩
    ⟨v % 5, Nat.mod_lt v (by omega)⟩
    ⟨w % 5, Nat.mod_lt w (by omega)⟩
  have hpow : ∀ x e, pow5Digit (x % 5) e = pow5Digit x e := fun x e => by
    unfold pow5Digit
    rw [Nat.mod_mod]
  have hsum : (u % 5 + 3 * (v % 5) + w % 5) % 5 = (u + 3 * v + w) % 5 := by omega
  simp only [hpow, hsum] at h
  exact h

def deg5 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => a % 5 + deg5 n (a / 5)

def monomVal5 : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, a, x => (pow5Digit x (a % 5) * monomVal5 n (a / 5) (x / 5)) % 5

def coeffN5 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, a, b, c => (C1_5 (a % 5) (b % 5) (c % 5) * coeffN5 n (a / 5) (b / 5) (c / 5)) % 5

theorem coeffN5_zero_of_deg_gt :
    ∀ n a b c, 4 * n < deg5 n a + deg5 n b + deg5 n c → coeffN5 n a b c = 0
  | 0, _, _, _, h => by simp [deg5] at h
  | n + 1, a, b, c, h => by
    simp only [deg5] at h
    simp only [coeffN5]
    by_cases h1 : 4 < a % 5 + b % 5 + c % 5
    · rw [C1_5_zero_of_deg_gt4 (a % 5) (b % 5) (c % 5)
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1]
      simp
    · rw [coeffN5_zero_of_deg_gt n (a / 5) (b / 5) (c / 5) (by omega)]
      simp

theorem finSum_base5_split (g : Nat → Nat) :
    ∀ m, finSum g (5 * m) = finSum (fun r => finSum (fun q => g (r + 5 * q)) m) 5
  | 0 => by simp [finSum]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    change finSum g (5 * m) + g (5 * m) + g (5 * m + 1) + g (5 * m + 2) + g (5 * m + 3) + g (5 * m + 4) =
      finSum (fun r => finSum (fun q => g (r + 5 * q)) (m + 1)) 5
    rw [finSum_base5_split g m]
    simp only [finSum]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    omega

theorem prod_indicator_eq_monom_sum_5 :
    ∀ n x y z,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        coeffN5 n a b c * monomVal5 n a x * monomVal5 n b y * monomVal5 n c z) (5 ^ n)) (5 ^ n)) (5 ^ n) % 5 =
      if f5AP3 n x y z = 0 then 1 else 0
  | 0, _, _, _ => by simp [finSum, coeffN5, monomVal5, f5AP3]
  | n + 1, x, y, z => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    have hfac :
        finSum (fun a => finSum (fun b => finSum (fun c =>
          coeffN5 (n + 1) a b c * monomVal5 (n + 1) a x * monomVal5 (n + 1) b y * monomVal5 (n + 1) c z) (5 ^ (n + 1))) (5 ^ (n + 1))) (5 ^ (n + 1)) % 5 =
        (finSum (fun ra => finSum (fun rb => finSum (fun rc =>
          C1_5 ra rb rc * pow5Digit x ra * pow5Digit y rb * pow5Digit z rc) 5) 5) 5 *
         finSum (fun qa => finSum (fun qb => finSum (fun qc =>
          coeffN5 n qa qb qc * monomVal5 n qa (x / 5) * monomVal5 n qb (y / 5) * monomVal5 n qc (z / 5)) (5 ^ n)) (5 ^ n)) (5 ^ n)) % 5 := by
      rw [h5, finSum_base5_split]
      have hmid : ∀ ra, ra < 5 →
          finSum (fun qa => finSum (fun b => finSum (fun c =>
            coeffN5 (n + 1) (ra + 5 * qa) b c * monomVal5 (n + 1) (ra + 5 * qa) x *
            monomVal5 (n + 1) b y * monomVal5 (n + 1) c z) (5 * 5 ^ n)) (5 * 5 ^ n)) (5 ^ n) % 5 =
          (finSum (fun rb => finSum (fun rc => C1_5 ra rb rc * pow5Digit x ra * pow5Digit y rb * pow5Digit z rc) 5) 5 *
           finSum (fun qa => finSum (fun qb => finSum (fun qc =>
            coeffN5 n qa qb qc * monomVal5 n qa (x / 5) * monomVal5 n qb (y / 5) * monomVal5 n qc (z / 5)) (5 ^ n)) (5 ^ n)) (5 ^ n)) % 5 := by
        intro ra hra
        have hstep_b : ∀ qa, qa < 5 ^ n →
            finSum (fun b => finSum (fun c =>
              coeffN5 (n + 1) (ra + 5 * qa) b c * monomVal5 (n + 1) (ra + 5 * qa) x *
              monomVal5 (n + 1) b y * monomVal5 (n + 1) c z) (5 * 5 ^ n)) (5 * 5 ^ n) % 5 =
            (finSum (fun rb => finSum (fun rc => C1_5 ra rb rc * pow5Digit x ra * pow5Digit y rb * pow5Digit z rc) 5) 5 *
             finSum (fun qb => finSum (fun qc =>
              coeffN5 n qa qb qc * monomVal5 n qa (x / 5) * monomVal5 n qb (y / 5) * monomVal5 n qc (z / 5)) (5 ^ n)) (5 ^ n)) % 5 := by
          intro qa _
          rw [finSum_base5_split]
          have hstep_rb : ∀ rb, rb < 5 →
              finSum (fun qb => finSum (fun c =>
                coeffN5 (n + 1) (ra + 5 * qa) (rb + 5 * qb) c * monomVal5 (n + 1) (ra + 5 * qa) x *
                monomVal5 (n + 1) (rb + 5 * qb) y * monomVal5 (n + 1) c z) (5 * 5 ^ n)) (5 ^ n) % 5 =
              (finSum (fun rc => C1_5 ra rb rc * pow5Digit x ra * pow5Digit y rb * pow5Digit z rc) 5 *
               finSum (fun qb => finSum (fun qc =>
                coeffN5 n qa qb qc * monomVal5 n qa (x / 5) * monomVal5 n qb (y / 5) * monomVal5 n qc (z / 5)) (5 ^ n)) (5 ^ n)) % 5 := by
            intro rb hrb
            have hstep_qb : ∀ qb, qb < 5 ^ n →
                finSum (fun c =>
                  coeffN5 (n + 1) (ra + 5 * qa) (rb + 5 * qb) c * monomVal5 (n + 1) (ra + 5 * qa) x *
                  monomVal5 (n + 1) (rb + 5 * qb) y * monomVal5 (n + 1) c z) (5 * 5 ^ n) % 5 =
                (finSum (fun rc => C1_5 ra rb rc * pow5Digit x ra * pow5Digit y rb * pow5Digit z rc) 5 *
                 finSum (fun qc => coeffN5 n qa qb qc * monomVal5 n qa (x / 5) * monomVal5 n qb (y / 5) * monomVal5 n qc (z / 5)) (5 ^ n)) % 5 := by
              intro qb _
              rw [finSum_base5_split, ← finSum_mul_right]
              apply finSum_mod5_congr 5
              intro rc hrc
              rw [← finSum_mul_left]
              apply finSum_mod5_congr (5 ^ n)
              intro qc _
              simp only [coeffN5, monomVal5]
              have hma : (ra + 5 * qa) % 5 = ra := by omega
              have hda : (ra + 5 * qa) / 5 = qa := by omega
              have hmb : (rb + 5 * qb) % 5 = rb := by omega
              have hdb : (rb + 5 * qb) / 5 = qb := by omega
              have hmc : (rc + 5 * qc) % 5 = rc := by omega
              have hdc : (rc + 5 * qc) / 5 = qc := by omega
              rw [hma, hda, hmb, hdb, hmc, hdc]
              have hstrip : ∀ a1 a2 a3 a4 : Nat,
                  ((a1 % 5) * (a2 % 5) * (a3 % 5) * (a4 % 5)) % 5 = (a1 * a2 * a3 * a4) % 5 := by
                intro a1 a2 a3 a4
                rw [Nat.mul_mod, Nat.mul_mod ((a1 % 5) * (a2 % 5)), Nat.mul_mod (a1 % 5),
                    Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod,
                    ← Nat.mul_mod a1 a2, ← Nat.mul_mod (a1 * a2) a3, ← Nat.mul_mod (a1 * a2 * a3) a4]
              rw [hstrip]
              congr 1
              grind
            rw [finSum_mod5_congr (5 ^ n) hstep_qb, ← finSum_mul_left]
          rw [finSum_mod5_congr 5 hstep_rb, ← finSum_mul_right]
        rw [finSum_mod5_congr (5 ^ n) hstep_b, ← finSum_mul_left]
      rw [finSum_mod5_congr 5 hmid, ← finSum_mul_right]
    rw [hfac, Nat.mul_mod, C1_5_sum_eq_delta x y z,
        prod_indicator_eq_monom_sum_5 n (x / 5) (y / 5) (z / 5)]
    simp only [f5AP3]
    by_cases hlow : (x + 3 * y + z) % 5 = 0
    · have h1 : (x % 5 + 3 * (y % 5) + z % 5) % 5 = 0 := by omega
      by_cases hhi : f5AP3 n (x / 5) (y / 5) (z / 5) = 0
      · simp [hlow, h1, hhi]
      · simp [hlow, h1, hhi]
        omega
    · have h1 : (x % 5 + 3 * (y % 5) + z % 5) % 5 ≠ 0 := by omega
      have hne : (x % 5 + 3 * (y % 5) + z % 5) % 5 + 5 * f5AP3 n (x / 5) (y / 5) (z / 5) ≠ 0 := by omega
      simp only [hlow, hne, ite_false, Nat.zero_mul, Nat.zero_mod]

def lowDegList5 (n : Nat) : List Nat :=
  (List.range (5 ^ n)).filter (fun a => decide (deg5 n a <= (4 * n) / 3))

def pentanomialLowCard (n : Nat) : Nat :=
  (lowDegList5 n).length

theorem finSum_filter_eq (M : Nat) (P : Nat → Bool) (F : Nat → Nat) :
    let L := (List.range M).filter P
    finSum (fun idx => F (L.getD idx 0)) L.length = finSum (fun a => if P a then F a else 0) M := by
  dsimp only
  induction M with
  | zero => simp [finSum]
  | succ m ihm =>
    rw [List.range_succ, List.filter_append]
    simp only [List.filter_cons, List.filter_nil, finSum]
    cases hpm : P m
    · simp only [Bool.false_eq_true, ite_false, List.append_nil, Nat.add_zero]
      exact ihm
    · simp only [ite_true]
      let Lm := (List.range m).filter P
      have hlen : (Lm ++ [m]).length = Lm.length + 1 := by simp
      rw [hlen]
      simp only [finSum]
      have hlast : (Lm ++ [m]).getD Lm.length 0 = m := by simp [List.getD_eq_getElem?_getD]
      have hpre : finSum (fun idx => F ((Lm ++ [m]).getD idx 0)) Lm.length =
          finSum (fun idx => F (Lm.getD idx 0)) Lm.length := by
        apply finSum_congr Lm.length
        intro idx hidx
        have hg : (Lm ++ [m]).getD idx 0 = Lm.getD idx 0 := by
          simp [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_left hidx]
        rw [hg]
      rw [hpre, hlast, ihm]

/-- **MAIN THEOREM 1 (EXACT ELLENBERG-GIJSWIJT PENTANOMIAL 3-AP BOUND ON `F_5^n`)**:
    For EVERY `n : Nat` and EVERY 3-AP-free set `A ⊆ F_5^n`:
      `setCard (5 ^ n) A <= 3 * pentanomialLowCard n`. -/
theorem ellenberg_gijswijt_f5_pentanomial_bound (n : Nat) (A : Nat → Bool) (hfree : Is3APFree5 n A) :
    setCard (5 ^ n) A <= 3 * pentanomialLowCard n := by
  let capL := (List.range (5 ^ n)).filter A
  have hcapL_len : capL.length = setCard (5 ^ n) A := by
    dsimp only [capL]
    unfold setCard
    have h := finSum_filter_eq (5 ^ n) A (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ q ihq => simp [finSum, ihq]
    rw [h1] at h
    exact h
  have hcapL_mem : ∀ i, i < capL.length → capL.getD i 0 < 5 ^ n ∧ A (capL.getD i 0) = true := by
    intro i hi
    have hget : capL.getD i 0 = capL[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hm := List.getElem_mem hi
    simp only [capL, List.mem_filter, List.mem_range] at hm
    exact hm
  have hcapL_inj := list_range_filter_nodup (5 ^ n) A
  let L := lowDegList5 n
  let r := L.length
  let isLow : Nat → Bool := fun a => decide (deg5 n a <= (4 * n) / 3)
  let pt : Nat → Nat := fun i => capL.getD i 0
  let T : Nat → Nat → Nat → Nat := fun i j k => if f5AP3 n (pt i) (pt j) (pt k) = 0 then 1 else 0
  let f1 : Nat → Nat → Nat := fun idx i => monomVal5 n (L.getD idx 0) (pt i)
  let g1 : Nat → Nat → Nat → Nat := fun idx j k =>
    finSum (fun b => finSum (fun c =>
      coeffN5 n (L.getD idx 0) b c * monomVal5 n b (pt j) * monomVal5 n c (pt k)) (5 ^ n)) (5 ^ n)
  let f2 : Nat → Nat → Nat := fun idx j => monomVal5 n (L.getD idx 0) (pt j)
  let g2 : Nat → Nat → Nat → Nat := fun idx i k =>
    finSum (fun a => finSum (fun c =>
      if !isLow a then coeffN5 n a (L.getD idx 0) c * monomVal5 n a (pt i) * monomVal5 n c (pt k) else 0) (5 ^ n)) (5 ^ n)
  let f3 : Nat → Nat → Nat := fun idx k => monomVal5 n (L.getD idx 0) (pt k)
  let g3 : Nat → Nat → Nat → Nat := fun idx i j =>
    finSum (fun a => finSum (fun b =>
      if !isLow a && !isLow b then coeffN5 n a b (L.getD idx 0) * monomVal5 n a (pt i) * monomVal5 n b (pt j) else 0) (5 ^ n)) (5 ^ n)
  have hsr := diagonal_tensor_slice_rank_lb_5 capL.length r r r T f1 g1 f2 g2 f3 g3
    (fun i j k hi hj hk => by
      dsimp only [T]
      have hmi := hcapL_mem i hi
      have hmj := hcapL_mem j hj
      have hmk := hcapL_mem k hk
      by_cases hsum : f5AP3 n (pt i) (pt j) (pt k) = 0
      · have heq := hfree (pt i) (pt j) (pt k) hmi.1 hmj.1 hmk.1 hmi.2 hmj.2 hmk.2 hsum
        simp [hcapL_inj i j hi hj heq.1, hcapL_inj j k hj hk heq.2, f5AP3_diag]
      · have hnot : ¬ (i = j ∧ j = k) := by
          intro ⟨h1, h2⟩
          subst h1
          subst h2
          exact hsum (f5AP3_diag n (pt i))
        simp [hsum, hnot])
    (fun i j k _ _ _ => by
      let F : Nat → Nat → Nat → Nat := fun a b c =>
        coeffN5 n a b c * monomVal5 n a (pt i) * monomVal5 n b (pt j) * monomVal5 n c (pt k)
      have hS1 : finSum (fun idx => f1 idx i * g1 idx j k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c => if isLow a then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
        have h1 := finSum_filter_eq (5 ^ n) isLow (fun a => monomVal5 n a (pt i) *
          finSum (fun b => finSum (fun c => coeffN5 n a b c * monomVal5 n b (pt j) * monomVal5 n c (pt k)) (5 ^ n)) (5 ^ n))
        dsimp only at h1
        change finSum (fun idx => monomVal5 n (L.getD idx 0) (pt i) *
          finSum (fun b => finSum (fun c => coeffN5 n (L.getD idx 0) b c * monomVal5 n b (pt j) * monomVal5 n c (pt k)) (5 ^ n)) (5 ^ n)) L.length = _
        dsimp only [L, lowDegList5]
        rw [h1]
        apply finSum_congr (5 ^ n)
        intro a _
        cases isLow a
        · simp [finSum_zero]
        · simp only [ite_true]
          rw [← finSum_mul_left]
          apply finSum_congr (5 ^ n)
          intro b _
          rw [← finSum_mul_left]
          apply finSum_congr (5 ^ n)
          intro c _
          dsimp only [F]
          grind
      have hS2 : finSum (fun idx => f2 idx j * g2 idx i k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
        have h2 := finSum_filter_eq (5 ^ n) isLow (fun b => monomVal5 n b (pt j) *
          finSum (fun a => finSum (fun c => if !isLow a then coeffN5 n a b c * monomVal5 n a (pt i) * monomVal5 n c (pt k) else 0) (5 ^ n)) (5 ^ n))
        dsimp only at h2
        change finSum (fun idx => monomVal5 n (L.getD idx 0) (pt j) *
          finSum (fun a => finSum (fun c => if !isLow a then coeffN5 n a (L.getD idx 0) c * monomVal5 n a (pt i) * monomVal5 n c (pt k) else 0) (5 ^ n)) (5 ^ n)) L.length = _
        dsimp only [L, lowDegList5]
        rw [h2]
        have hre : finSum (fun b => if isLow b then monomVal5 n b (pt j) *
            finSum (fun a => finSum (fun c => if !isLow a then coeffN5 n a b c * monomVal5 n a (pt i) * monomVal5 n c (pt k) else 0) (5 ^ n)) (5 ^ n) else 0) (5 ^ n) =
            finSum (fun b => finSum (fun a => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
          apply finSum_congr (5 ^ n)
          intro b _
          cases isLow b
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (5 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (5 ^ n)
            intro c _
            cases (!isLow a)
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
      have hS3 : finSum (fun idx => f3 idx k * g3 idx i j) r =
                 finSum (fun a => finSum (fun b => finSum (fun c => if !isLow a && !isLow b && isLow c then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
        have h3 := finSum_filter_eq (5 ^ n) isLow (fun c => monomVal5 n c (pt k) *
          finSum (fun a => finSum (fun b => if !isLow a && !isLow b then coeffN5 n a b c * monomVal5 n a (pt i) * monomVal5 n b (pt j) else 0) (5 ^ n)) (5 ^ n))
        dsimp only at h3
        change finSum (fun idx => monomVal5 n (L.getD idx 0) (pt k) *
          finSum (fun a => finSum (fun b => if !isLow a && !isLow b then coeffN5 n a b (L.getD idx 0) * monomVal5 n a (pt i) * monomVal5 n b (pt j) else 0) (5 ^ n)) (5 ^ n)) L.length = _
        dsimp only [L, lowDegList5]
        rw [h3]
        have hre : finSum (fun c => if isLow c then monomVal5 n c (pt k) *
            finSum (fun a => finSum (fun b => if !isLow a && !isLow b then coeffN5 n a b c * monomVal5 n a (pt i) * monomVal5 n b (pt j) else 0) (5 ^ n)) (5 ^ n) else 0) (5 ^ n) =
            finSum (fun c => finSum (fun a => finSum (fun b => if !isLow a && !isLow b && isLow c then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
          apply finSum_congr (5 ^ n)
          intro c _
          cases isLow c
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (5 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (5 ^ n)
            intro b _
            cases (!isLow a && !isLow b)
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
        apply finSum_congr (5 ^ n)
        intro a _
        rw [finSum_swap]
      rw [hS1, hS2, hS3, ← finSum_add, ← finSum_add]
      have hmerge :
          finSum (fun a =>
            finSum (fun b => finSum (fun c => if isLow a then F a b c else 0) (5 ^ n)) (5 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (5 ^ n)) (5 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && !isLow b && isLow c then F a b c else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) =
          finSum (fun a => finSum (fun b => finSum (fun c => F a b c) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
        apply finSum_congr (5 ^ n)
        intro a _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (5 ^ n)
        intro b _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (5 ^ n)
        intro c _
        cases ha : isLow a
        · cases hb : isLow b
          · cases hc : isLow c
            · dsimp only [isLow] at ha hb hc
              have hda : (4 * n) / 3 < deg5 n a := by
                simp at ha
                exact ha
              have hdb : (4 * n) / 3 < deg5 n b := by
                simp at hb
                exact hb
              have hdc : (4 * n) / 3 < deg5 n c := by
                simp at hc
                exact hc
              simp [F, coeffN5_zero_of_deg_gt n a b c (by omega)]
            · simp
          · simp
        · simp
      rw [hmerge, prod_indicator_eq_monom_sum_5 n (pt i) (pt j) (pt k)]
      dsimp only [T]
      split <;> simp)
  rw [hcapL_len] at hsr
  dsimp only [r, L] at hsr
  unfold pentanomialLowCard
  omega

/-! ### Part 5: Exact Rational Chernoff Exponential Bounds on `F_5^n` (`|A| <= 3 * 4.46172^n`) -/

theorem deg5_le_4n : ∀ n a, deg5 n a <= 4 * n
  | 0, _ => by simp [deg5]
  | n + 1, a => by
    simp only [deg5]
    have ih := deg5_le_4n n (a / 5)
    omega

def genPoly5 (p q : Nat) : Nat :=
  q ^ 4 + p * q ^ 3 + p ^ 2 * q ^ 2 + p ^ 3 * q + p ^ 4

theorem chernoff_gen_sum_5 (p q : Nat) :
    ∀ n, finSum (fun a => p ^ deg5 n a * q ^ (4 * n - deg5 n a)) (5 ^ n) = (genPoly5 p q) ^ n
  | 0 => by simp [finSum, deg5]
  | n + 1 => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, finSum_base5_split]
    simp only [finSum, Nat.zero_add]
    have hbr : ∀ r, r < 5 →
        finSum (fun qa => p ^ deg5 (n + 1) (r + 5 * qa) * q ^ (4 * (n + 1) - deg5 (n + 1) (r + 5 * qa))) (5 ^ n) =
        (p ^ r * q ^ (4 - r)) * finSum (fun qa => p ^ deg5 n qa * q ^ (4 * n - deg5 n qa)) (5 ^ n) := by
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_congr (5 ^ n)
      intro qa _
      simp only [deg5]
      have hm : (r + 5 * qa) % 5 = r := by omega
      have hd : (r + 5 * qa) / 5 = qa := by omega
      rw [hm, hd, Nat.pow_add]
      have hle := deg5_le_4n n qa
      have hexp : 4 * (n + 1) - (r + deg5 n qa) = (4 - r) + (4 * n - deg5 n qa) := by omega
      rw [hexp, Nat.pow_add]
      grind
    have hbr0 := hbr 0 (by omega)
    simp only [Nat.zero_add] at hbr0
    rw [hbr0, hbr 1 (by omega), hbr 2 (by omega), hbr 3 (by omega), hbr 4 (by omega),
        chernoff_gen_sum_5 p q n, Nat.pow_succ]
    unfold genPoly5
    grind

theorem pentanomialLowCard_chernoff (n p q : Nat) (hpq : p <= q) :
    pentanomialLowCard n * (p ^ ((4 * n) / 3) * q ^ (4 * n - (4 * n) / 3)) <= (genPoly5 p q) ^ n := by
  let d := (4 * n) / 3
  have hd_le : d <= 4 * n := by omega
  have hcard_eq : pentanomialLowCard n = finSum (fun a => if deg5 n a <= d then 1 else 0) (5 ^ n) := by
    unfold pentanomialLowCard lowDegList5
    have h := finSum_filter_eq (5 ^ n) (fun a => decide (deg5 n a <= d)) (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => simp [finSum, ihr]
    rw [h1] at h
    rw [h]
    apply finSum_congr (5 ^ n)
    intro a _
    by_cases hle : deg5 n a <= d <;> simp [hle]
  rw [hcard_eq, ← finSum_mul_right, ← chernoff_gen_sum_5 p q n]
  apply finSum_mono (5 ^ n)
  intro a _
  by_cases hle : deg5 n a <= d
  · simp only [hle, ite_true, Nat.one_mul]
    let k := deg5 n a
    have hdiff : d = k + (d - k) := by omega
    have hdiff2 : 4 * n - k = (d - k) + (4 * n - d) := by omega
    have hpow_le : p ^ (d - k) <= q ^ (d - k) := Nat.pow_le_pow_left hpq (d - k)
    change p ^ d * q ^ (4 * n - d) <= p ^ k * q ^ (4 * n - k)
    conv => lhs; arg 1; rw [hdiff, Nat.pow_add]
    conv => rhs; arg 2; rw [hdiff2, Nat.pow_add]
    have hre1 : p ^ k * p ^ (d - k) * q ^ (4 * n - d) = p ^ k * q ^ (4 * n - d) * p ^ (d - k) := by grind
    have hre2 : p ^ k * (q ^ (d - k) * q ^ (4 * n - d)) = p ^ k * q ^ (4 * n - d) * q ^ (d - k) := by grind
    rw [hre1, hre2]
    exact Nat.mul_le_mul_left _ hpow_le
  · simp [hle]

/-- Generic rational Chernoff exponential wrapper for `F_5^n` 3-AP-free sets. -/
theorem ellenberg_gijswijt_f5_exp_general (n p q : Nat) (A : Nat → Bool)
    (hpq : p <= q) (hfree : Is3APFree5 n A) :
    (p ^ 4 * q ^ 8) ^ n * (setCard (5 ^ n) A) ^ 3 <= 27 * ((genPoly5 p q) ^ 3) ^ n := by
  have htr := ellenberg_gijswijt_f5_pentanomial_bound n A hfree
  have hch := pentanomialLowCard_chernoff n p q hpq
  have hcube := Nat.pow_le_pow_left hch 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
  have hgen3 : (genPoly5 p q) ^ (n * 3) = ((genPoly5 p q) ^ 3) ^ n := by
    rw [Nat.mul_comm, Nat.pow_mul]
  rw [hgen3] at hcube
  let d := (4 * n) / 3
  have h3d_le : d * 3 <= 4 * n := by omega
  have hpq_le : (p ^ 4 * q ^ 8) ^ n <= p ^ (d * 3) * q ^ ((4 * n - d) * 3) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    let rem := 4 * n - d * 3
    have he1 : 4 * n = d * 3 + rem := by omega
    have he2 : (4 * n - d) * 3 = rem + 8 * n := by omega
    have hpow := Nat.pow_le_pow_left hpq rem
    rw [he2, he1, Nat.pow_add, Nat.pow_add]
    have hr1 : p ^ (d * 3) * p ^ rem * q ^ (8 * n) = p ^ (d * 3) * q ^ (8 * n) * p ^ rem := by grind
    have hr2 : p ^ (d * 3) * (q ^ rem * q ^ (8 * n)) = p ^ (d * 3) * q ^ (8 * n) * q ^ rem := by grind
    rw [hr1, hr2]
    exact Nat.mul_le_mul_left _ hpow
  have hm3 : (p ^ 4 * q ^ 8) ^ n * (pentanomialLowCard n) ^ 3 <= ((genPoly5 p q) ^ 3) ^ n := by
    have h1 := Nat.mul_le_mul_left ((pentanomialLowCard n) ^ 3) hpq_le
    rw [Nat.mul_comm ((pentanomialLowCard n) ^ 3) ((p ^ 4 * q ^ 8) ^ n)] at h1
    exact Nat.le_trans h1 hcube
  have hA3 : (setCard (5 ^ n) A) ^ 3 <= 27 * (pentanomialLowCard n) ^ 3 := by
    have h1 := Nat.pow_le_pow_left htr 3
    rw [Nat.mul_pow] at h1
    exact h1
  calc
    (p ^ 4 * q ^ 8) ^ n * (setCard (5 ^ n) A) ^ 3
        <= (p ^ 4 * q ^ 8) ^ n * (27 * (pentanomialLowCard n) ^ 3) := Nat.mul_le_mul_left _ hA3
    _   = 27 * ((p ^ 4 * q ^ 8) ^ n * (pentanomialLowCard n) ^ 3) := by grind
    _   <= 27 * ((genPoly5 p q) ^ 3) ^ n := Nat.mul_le_mul_left 27 hm3

/-- **MAIN THEOREM 2A (CLEAN EXPONENTIAL BOUND ON `F_5^n` AT `(p, q) = (2, 3)` — `|A| <= 3 * 4.47287^n`)**: -/
theorem ellenberg_gijswijt_f5_exp_2_3 (n : Nat) (A : Nat → Bool) (hfree : Is3APFree5 n A) :
    104976 ^ n * (setCard (5 ^ n) A) ^ 3 <= 27 * 9393931 ^ n :=
  ellenberg_gijswijt_f5_exp_general n 2 3 A (by omega) hfree

/-- **MAIN THEOREM 2B (NEAR-OPTIMAL EXPONENTIAL BOUND ON `F_5^n` AT `(p, q) = (7, 10)` — `|A| <= 3 * 4.46172^n`)**: -/
theorem ellenberg_gijswijt_f5_exp_7_10 (n : Nat) (A : Nat → Bool) (hfree : Is3APFree5 n A) :
    240100000000 ^ n * (setCard (5 ^ n) A) ^ 3 <= 27 * 21325370858891 ^ n :=
  ellenberg_gijswijt_f5_exp_general n 7 10 A (by omega) hfree

/-! ### Part 6: Audited Base Comparisons & Nonvacuity / Tightness Certificates -/

/-- Exact rational verification that the `(p, q) = (2, 3)` base satisfies
    `(9393931 / 104976)^(1/3) < 4.47287 < 5`. -/
theorem ellenberg_gijswijt_f5_base_2_3_bound :
    9393931 * 100000 ^ 3 < 104976 * 447287 ^ 3 ∧ 9393931 < 104976 * 5 ^ 3 := by
  decide

/-- Exact rational verification that the `(p, q) = (7, 10)` base satisfies
    `(21325370858891 / 240100000000)^(1/3) < 4.46172 < 5`. -/
theorem ellenberg_gijswijt_f5_base_7_10_bound :
    21325370858891 * 100000 ^ 3 < 240100000000 * 446172 ^ 3 ∧
    21325370858891 < 240100000000 * 5 ^ 3 := by
  decide

/-- The binary cube `{0, 1}^n ⊆ F_5^n` (all base-5 digits in `{0, 1}`). -/
def isBinQuint : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => decide (x % 5 < 2) && isBinQuint n (x / 5)

/-- Nonvacuity of `Is3APFree5`: for every `n : Nat`, the binary cube `{0, 1}^n ⊆ F_5^n`
    is 3-AP-free and has exact cardinality `2^n`. -/
theorem nonvacuity_is3APFree5_binary_cube (n : Nat) :
    Is3APFree5 n (isBinQuint n) ∧ setCard (5 ^ n) (isBinQuint n) = 2 ^ n := by
  constructor
  · intro x y z hx hy hz hAx hAy hAz hsum
    have haux : ∀ m u v w, u < 5 ^ m → v < 5 ^ m → w < 5 ^ m →
        isBinQuint m u = true → isBinQuint m v = true → isBinQuint m w = true →
        f5AP3 m u v w = 0 → u = v ∧ v = w := by
      intro m
      induction m with
      | zero =>
        intro u v w hu hv hw _ _ _ _
        simp at hu hv hw
        omega
      | succ q ihq =>
        intro u v w hu hv hw hbu hbv hbw hs
        simp only [isBinQuint, Bool.and_eq_true, decide_eq_true_eq] at hbu hbv hbw
        rcases hbu with ⟨hbu1, hbu2⟩
        rcases hbv with ⟨hbv1, hbv2⟩
        rcases hbw with ⟨hbw1, hbw2⟩
        simp only [f5AP3] at hs
        have h5q : 5 ^ (q + 1) = 5 * 5 ^ q := by
          rw [Nat.pow_succ]
          omega
        have hlow0 : (u % 5 + 3 * (v % 5) + w % 5) % 5 = 0 := by omega
        have hhi0 : f5AP3 q (u / 5) (v / 5) (w / 5) = 0 := by omega
        have hdig : u % 5 = v % 5 ∧ v % 5 = w % 5 := by
          by_cases hv : v % 5 = 0 <;> omega
        have hrec := ihq (u / 5) (v / 5) (w / 5) (by omega) (by omega) (by omega)
          hbu2 hbv2 hbw2 hhi0
        omega
    exact haux n x y z hx hy hz hAx hAy hAz hsum
  · unfold setCard
    induction n with
    | zero => simp [finSum, isBinQuint]
    | succ q ihq =>
      have h5 : 5 ^ (q + 1) = 5 * 5 ^ q := by
        rw [Nat.pow_succ]
        omega
      rw [h5, finSum_base5_split]
      simp only [finSum, Nat.zero_add]
      have hbr_in : ∀ r, r < 2 →
          finSum (fun t => if isBinQuint (q + 1) (r + 5 * t) = true then 1 else 0) (5 ^ q) =
          finSum (fun t => if isBinQuint q t = true then 1 else 0) (5 ^ q) := by
        intro r hr
        apply finSum_congr (5 ^ q)
        intro t _
        have hm : (r + 5 * t) % 5 = r := by omega
        have hd : (r + 5 * t) / 5 = t := by omega
        simp [isBinQuint, hm, hd, hr]
      have hbr_out : ∀ r, 2 <= r → r < 5 →
          finSum (fun t => if isBinQuint (q + 1) (r + 5 * t) = true then 1 else 0) (5 ^ q) = 0 := by
        intro r hr1 hr2
        calc finSum (fun t => if isBinQuint (q + 1) (r + 5 * t) = true then 1 else 0) (5 ^ q)
            = finSum (fun _ => 0) (5 ^ q) := finSum_congr (5 ^ q) (fun t _ => by
                have hm : (r + 5 * t) % 5 = r := by omega
                have hnot : ¬ (r < 2) := by omega
                simp [isBinQuint, hm, hnot])
          _ = 0 := finSum_zero (5 ^ q)
      have hbr0 := hbr_in 0 (by omega)
      simp only [Nat.zero_add] at hbr0
      rw [hbr0, hbr_in 1 (by omega),
          hbr_out 2 (by omega) (by omega), hbr_out 3 (by omega) (by omega),
          hbr_out 4 (by omega) (by omega), ihq, Nat.pow_succ]
      omega

/-- Nonvacuity and tightness of `diagonal_tensor_slice_rank_lb_5`: for every `M : Nat`,
    the identity diagonal 3-tensor over `F_5` satisfies both `hdiag` and `hdecomp`
    with `(r1, r2, r3) = (M, 0, 0)`. -/
theorem nonvacuity_diagonal_tensor_slice_rank_lb_5 (M : Nat) :
    ∃ (T : Nat → Nat → Nat → Nat)
      (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
      (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
      (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat),
      (∀ x y z, x < M → y < M → z < M → T x y z % 5 = if x = y ∧ y = z then 1 else 0) ∧
      (∀ x y z, x < M → y < M → z < M →
        T x y z % 5 = (finSum (fun i => f1 i x * g1 i y z) M +
                       finSum (fun j => f2 j y * g2 j x z) 0 +
                       finSum (fun k => f3 k z * g3 k x y) 0) % 5) := by
  refine ⟨fun x y z => if x = y ∧ y = z then 1 else 0,
    fun i x => if i = x then 1 else 0,
    fun i y z => if y = i ∧ i = z then 1 else 0,
    fun _ _ => 0, fun _ _ _ => 0,
    fun _ _ => 0, fun _ _ _ => 0, ?_, ?_⟩
  · intro x y z _ _ _
    dsimp only
    split <;> rfl
  · intro x y z hx _ _
    simp only [finSum, Nat.add_zero]
    have hpt : ∀ i, i < M →
        (if i = x then 1 else 0) * (if y = i ∧ i = z then 1 else 0) =
        if i = x then (if y = i ∧ i = z then 1 else 0) else 0 := by
      intro i _
      split <;> simp
    rw [finSum_congr M hpt, finSum_indicator (fun i => if y = i ∧ i = z then 1 else 0) x M hx]
    by_cases hxyz : x = y ∧ y = z
    · simp only [hxyz, and_self, ite_true]
    · have h1 : ¬ (y = x ∧ x = z) := fun ⟨hyx, hxz⟩ => hxyz ⟨hyx.symm, hyx.trans hxz⟩
      simp only [hxyz, h1, ite_false]

end Erdos142.EllenbergGijswijtF5
