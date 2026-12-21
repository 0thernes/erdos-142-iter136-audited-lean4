set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M034
  ===================================================================
  Original draft filename: `Universal_Fp_EllenbergGijswijt_3AP.lean`
  Namespace:               `Erdos142.UniversalEllenbergGijswijt`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of the universal all-odd-prime Ellenberg–Gijswijt (2017)
    3-AP upper bound in `F_p^n` via Tao's (2016) slice-rank method and an
    all-`p` pure-`Nat` Chernoff/Bernoulli exponential decay estimate:
      1. Minimal odd-prime field specification `PrimeFieldSpec p` (`p >= 3`),
         concrete kernel-decided instances for `p = 3, 5, 7, 11, 13`,
         homogeneous linear solver (`fp_homog_exists_nonzero`), greedy
         maximum-support kernel extraction (`fp_kernel_large_support`), and
         Tao's diagonal 3-tensor slice-rank lower bound
         (`diagonal_tensor_slice_rank_lb_p`: `M <= r1 + r2 + r3`), with
         explicit tightness/nonvacuity check (`nonvacuity_diagonal_tensor_slice_rank_lb_p`).
      2. Recursive table-free trinomial expansion (`trinomCoeff_eval`),
         single-coordinate and `n`-coordinate 3-AP indicator polynomial
         identities (`C1_p_sum_eq_delta`, `prod_indicator_eq_monom_sum_p`),
         and the universal multinomial bound for every odd prime `p >= 3`,
         every `n : Nat`, and every 3-AP-free `A ⊆ F_p^n`
         (`universal_ellenberg_gijswijt_multinomial`:
          `setCard (p ^ n) A <= 3 * lowDegCardP p n`).
      3. Pure-`Nat` Bernoulli telescoping inequalities
         (`nat_27_pred_pow_ge_8_pow`: `8 * p^p <= 27 * (p - 1)^p` for `p >= 3`,
          `nat_5_p_pow_le_14_pred_pow`: `5 * p^(p - 1) <= 14 * (p - 1)^(p - 1)`
          for `p >= 2`), exact generating-function identity (`chernoff_gen_sum_p`),
         and the uniform all-odd-prime exponential bound
         (`universal_ellenberg_gijswijt_exponential`:
          `98415 ^ n * (setCard (p ^ n) A) ^ 3 <= 27 * (96026 * p ^ 3) ^ n`,
          with strict savings `96026 < 98415`, i.e., base `(96026/98415)^(1/3) < 1`),
         plus explicit `p = 11, 13` corollaries and general `2^n`-element
         binary-cube 3-AP-free nonvacuity (`nonvacuity_3ap_free_binary_cube_p`).
  - What is NOT proved: this is the finite-field 3-AP bound in `F_p^n`
    (formalizing the known Ellenberg–Gijswijt 2017 / Tao 2016 method with a
    uniform rational Chernoff bound across odd primes), not an integer `r_k(N)`
    bound and not a resolution of Erdős Problem #142.
  - Forensic audit result: zero mathematical defects were found in any of the
    39 original theorem statements; all 39 original statements are preserved
    verbatim without weakening (plus three supplementary nonvacuity and strict
    exponential-savings checks). Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 tactic/elaboration syntax drift (single-line
    `have ... := by ...; ...` semicolon scoping, `simp only [finSum]`
    over-unfolding in `finSum_swap`/`finSum_skip_split`, implicit metavariable
    in `list_range_filter_nodup`, a stray label token in `C1_p_sum_eq_delta`,
    and `Nat.mul_mod` unfolding of let-bound variables).
-/

namespace Erdos142.UniversalEllenbergGijswijt

/-! ### Part 1: Prime-Field Specification & Finite Sums mod `p` -/

/-- Minimal algebraic specification of an odd prime field `F_p` (`p >= 3`). -/
structure PrimeFieldSpec (p : Nat) where
  ge3 : 3 <= p
  inv : Nat → Nat
  mul_inv : ∀ a, a % p ≠ 0 → (a * inv a) % p = 1
  mul_nz : ∀ a b, a % p ≠ 0 → b % p ≠ 0 → (a * b) % p ≠ 0
  fermat : ∀ x, x % p ≠ 0 → (x ^ (p - 1)) % p = 1

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => finSum f k + f k

private theorem finSum_succ (f : Nat → Nat) (k : Nat) :
    finSum f (k + 1) = finSum f k + f k := rfl

theorem finSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → finSum f k = finSum g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [finSum_succ, finSum_succ]
    rw [finSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_zero : ∀ k, finSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [finSum, finSum_zero k]

theorem finSum_add (f g : Nat → Nat) :
    ∀ k, finSum (fun i => f i + g i) k = finSum f k + finSum g k
  | 0 => by simp [finSum]
  | k + 1 => by
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_add f g k]
    omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => c * f i) k = c * finSum f k
  | 0 => by simp [finSum]
  | k + 1 => by
    rw [finSum_succ, finSum_succ, finSum_mul_left c f k, Nat.mul_add]

theorem finSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => f i * c) k = finSum f k * c
  | 0 => by simp [finSum]
  | k + 1 => by
    rw [finSum_succ, finSum_succ, finSum_mul_right c f k, Nat.add_mul]

theorem finSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, finSum (fun i => finSum (fun j => F i j) k) m =
           finSum (fun j => finSum (fun i => F i j) m) k
  | 0, k => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, k => by
    rw [finSum_succ, finSum_swap F m k]
    have hstep : ∀ j, j < k → finSum (fun i => F i j) (m + 1) = finSum (fun i => F i j) m + F m j :=
      fun _ _ => rfl
    rw [finSum_congr k hstep, finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) k]

theorem finSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → finSum f k <= finSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    rw [finSum_succ, finSum_succ]
    exact Nat.add_le_add (finSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSum_mod_congr (p : Nat) {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % p = g i % p) → finSum f k % p = finSum g k % p
  | 0, _ => rfl
  | k + 1, h => by
    rw [finSum_succ, finSum_succ, Nat.add_mod,
        finSum_mod_congr p k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

theorem finSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → finSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    rw [finSum_succ]
    by_cases heq : M = x0
    · subst heq
      have hz : finSum (fun i => if i = M then g i else 0) M = 0 := by
        calc finSum (fun i => if i = M then g i else 0) M
            = finSum (fun _ => 0) M := finSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := finSum_zero M
      simp [hz]
    · simp [heq, finSum_indicator g x0 M (by omega)]

theorem finSum_base_p_split (p : Nat) (g : Nat → Nat) :
    ∀ m, finSum g (p * m) = finSum (fun r => finSum (fun q => g (r + p * q)) m) p
  | 0 => by
    simp only [Nat.mul_zero, finSum]
    exact (finSum_zero p).symm
  | m + 1 => by
    rw [Nat.mul_succ]
    have hadd_sp : ∀ a b (f : Nat → Nat),
        finSum f (a + b) = finSum f a + finSum (fun r => f (a + r)) b := by
      intro a b f
      induction b with
      | zero => simp [finSum]
      | succ k ihk =>
        have he : a + (k + 1) = (a + k) + 1 := by omega
        rw [he, finSum_succ, finSum_succ, ihk]
        omega
    rw [hadd_sp (p * m) p g, finSum_base_p_split p g m]
    have hc : finSum (fun r => g (p * m + r)) p = finSum (fun r => g (r + p * m)) p :=
      finSum_congr p (fun r _ => by rw [Nat.add_comm])
    rw [hc, ← finSum_add]
    apply finSum_congr p
    intro r _
    rfl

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
      rw [finSum_succ]
      have hc : ∀ j, j < M + 1 → g (skipIdx (M + 1) j) = g j := fun j hj => by
        unfold skipIdx
        simp [hj]
      rw [finSum_congr (M + 1) hc, Nat.add_comm]
    · rw [finSum_succ, finSum_succ (fun j => g (skipIdx p j)) M]
      rw [finSum_skip_split g p M (by omega)]
      have hlast : skipIdx p M = M + 1 := by
        unfold skipIdx
        have hnot : ¬ (M < p) := by omega
        simp [hnot]
      rw [hlast]
      omega

/-! ### Part 2: Universal Prime-`p` Homogeneous Linear Solver, Kernel & Tao Slice-Rank Theorem -/

def findNonzeroMod (p : Nat) (row : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if row k % p != 0 then some k else findNonzeroMod p row k

theorem findNonzeroMod_some (p : Nat) (row : Nat → Nat) :
    ∀ k idx, findNonzeroMod p row k = some idx → idx < k ∧ row idx % p ≠ 0
  | 0, _, h => by simp [findNonzeroMod] at h
  | k + 1, idx, h => by
    simp only [findNonzeroMod] at h
    by_cases hnz : row k % p ≠ 0
    · have hb : (row k % p != 0) = true := bne_iff_ne.mpr hnz
      rw [hb] at h
      simp at h
      subst h
      exact ⟨Nat.lt_succ_self k, hnz⟩
    · have hzero : row k % p = 0 := by omega
      have hb : (row k % p != 0) = false := by simp [hzero]
      rw [hb] at h
      simp at h
      have ih := findNonzeroMod_some p row k idx h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

theorem findNonzeroMod_none (p : Nat) (row : Nat → Nat) :
    ∀ k, findNonzeroMod p row k = none → ∀ j, j < k → row j % p = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [findNonzeroMod] at h
    by_cases hnz : row k % p ≠ 0
    · have hb : (row k % p != 0) = true := bne_iff_ne.mpr hnz
      rw [hb] at h
      simp at h
    · have hzero : row k % p = 0 := by omega
      have hb : (row k % p != 0) = false := by simp [hzero]
      rw [hb] at h
      simp at h
      by_cases heq : j = k
      · subst heq
        exact hzero
      · exact findNonzeroMod_none p row k h j (by omega)

theorem fp_homog_exists_nonzero (p : Nat) (hp : PrimeFieldSpec p) :
    ∀ r M (rows : Nat → Nat → Nat), r < M →
      ∃ c : Nat → Nat, (∃ j0, j0 < M ∧ c j0 % p ≠ 0) ∧
        (∀ i, i < r → finSum (fun j => rows i j * c j) M % p = 0)
  | 0, M, _, hM =>
    ⟨fun j => if j = 0 then 1 else 0,
     ⟨0, hM, by
       have hge3 := hp.ge3
       simp [Nat.mod_eq_of_lt (by omega : 1 < p)]⟩,
     fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r + 1, M, rows, hlt => by
    match hfind : findNonzeroMod p (rows r) M with
    | none =>
      have hzero_r := findNonzeroMod_none p (rows r) M hfind
      match fp_homog_exists_nonzero p hp r M rows (by omega) with
      | ⟨c, hnz, horth⟩ =>
        refine ⟨c, hnz, ?_⟩
        intro i hi
        by_cases heq : i = r
        · subst heq
          have hmod0 : finSum (fun j => rows i j * c j) M % p = finSum (fun _ => 0) M % p :=
            finSum_mod_congr p M (fun j hj => by
              rw [Nat.mul_mod, hzero_r j hj]
              simp)
          rw [hmod0, finSum_zero]
          simp
        · exact horth i (by omega)
    | some piv =>
      have hpiv := findNonzeroMod_some p (rows r) M piv hfind
      let M' := M - 1
      have hM_eq : M = M' + 1 := by omega
      have hp_lt : piv < M' + 1 := by omega
      let a := rows r piv % p
      let negInv := ((p - 1) * hp.inv a) % p
      have ha_neg : (a * negInv + 1) % p = 0 := by
        have hge3 := hp.ge3
        have ha_nz : a % p ≠ 0 := by
          change (rows r piv % p) % p ≠ 0
          rw [Nat.mod_mod]
          exact hpiv.2
        have hm := hp.mul_inv a ha_nz
        have hre : a * ((p - 1) * hp.inv a) = (p - 1) * (a * hp.inv a) := by grind
        have hmul : (a * negInv) % p = (p - 1) % p := by
          have h1 : (a * negInv) % p = (a * ((p - 1) * hp.inv a)) % p := by
            change (a * (((p - 1) * hp.inv a) % p)) % p = _
            calc (a * (((p - 1) * hp.inv a) % p)) % p
                = ((a % p) * ((((p - 1) * hp.inv a) % p) % p)) % p := Nat.mul_mod _ _ p
              _ = ((a % p) * (((p - 1) * hp.inv a) % p)) % p := by rw [Nat.mod_mod ((p - 1) * hp.inv a) p]
              _ = (a * ((p - 1) * hp.inv a)) % p := (Nat.mul_mod _ _ p).symm
          rw [h1, hre, Nat.mul_mod, hm, Nat.mul_one, Nat.mod_mod]
        rw [Nat.add_mod, hmul, ← Nat.add_mod]
        have hpp : p - 1 + 1 = p := by omega
        rw [hpp, Nat.mod_self]
      let redRows : Nat → Nat → Nat :=
        fun i j => (rows i (skipIdx piv j) + rows i piv * negInv * rows r (skipIdx piv j)) % p
      match fp_homog_exists_nonzero p hp r M' redRows (by omega) with
      | ⟨c_sub, ⟨j0, hj0_lt, hj0_nz⟩, horth_sub⟩ =>
        let cp := (negInv * finSum (fun j => rows r (skipIdx piv j) * c_sub j) M') % p
        let c : Nat → Nat := fun x =>
          if x = piv then cp else if x < piv then c_sub x else c_sub (x - 1)
        have hc_skip : ∀ j, j < M' → c (skipIdx piv j) = c_sub j := by
          intro j _
          dsimp only [c, skipIdx]
          by_cases hjp : j < piv
          · have hne : j ≠ piv := by omega
            simp [hjp, hne]
          · have hne : j + 1 ≠ piv := by omega
            have hnot : ¬ (j + 1 < piv) := by omega
            simp [hjp, hne, hnot]
        refine ⟨c,
          ⟨skipIdx piv j0, by rw [hM_eq]; exact skipIdx_lt piv M' j0 hj0_lt,
           by rw [hc_skip j0 hj0_lt]; exact hj0_nz⟩, ?_⟩
        intro i hi
        rw [hM_eq, finSum_skip_split (fun x => rows i x * c x) piv M' hp_lt]
        have hcp_val : c piv = cp := by simp [c]
        rw [hcp_val, finSum_congr M' (fun j hj => by rw [hc_skip j hj])]
        by_cases hir : i = r
        · rw [hir]
          let S := finSum (fun j => rows r (skipIdx piv j) * c_sub j) M'
          change (rows r piv * ((negInv * S) % p) + S) % p = 0
          have hmod1 : (rows r piv * ((negInv * S) % p) + S) % p = ((a * negInv + 1) * S) % p := by
            have hm1 : (rows r piv * ((negInv * S) % p)) % p = (a * negInv * S) % p := by
              have ha_mod : a % p = a := Nat.mod_mod (rows r piv) p
              calc (rows r piv * ((negInv * S) % p)) % p
                  = (rows r piv % p * ((negInv * S) % p % p)) % p := Nat.mul_mod _ _ p
                _ = (a * ((negInv * S) % p)) % p := by rw [Nat.mod_mod]
                _ = (a % p * ((negInv * S) % p)) % p := by rw [ha_mod]
                _ = (a * (negInv * S)) % p := (Nat.mul_mod _ _ p).symm
                _ = (a * negInv * S) % p := by rw [Nat.mul_assoc]
            rw [Nat.add_mod, hm1, ← Nat.add_mod]
            congr 1
            grind
          rw [hmod1, Nat.mul_mod, ha_neg]
          simp
        · have hih := horth_sub i (by omega)
          have hred_eq :
              (rows i piv * cp + finSum (fun j => rows i (skipIdx piv j) * c_sub j) M') % p =
              finSum (fun j => redRows i j * c_sub j) M' % p := by
            have hcp_exp :
                (rows i piv * cp) % p =
                finSum (fun j => rows i piv * negInv * rows r (skipIdx piv j) * c_sub j) M' % p := by
              dsimp only [cp]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← finSum_mul_left]
              apply finSum_mod_congr p M'
              intro j _
              grind
            rw [Nat.add_mod, hcp_exp, ← Nat.add_mod, ← finSum_add]
            apply finSum_mod_congr p M'
            intro j _
            dsimp only [redRows]
            rw [Nat.mul_mod ((_ + _) % p), Nat.mod_mod, ← Nat.mul_mod]
            grind
          rw [hred_eq, hih]

def suppCardP (p M : Nat) (c : Nat → Nat) : Nat :=
  finSum (fun j => if c j % p != 0 then 1 else 0) M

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
          have hb' : b' < tl.length := by simp at hb; omega
          have hget : tl.getD b' 0 = tl[b'] := by simp [List.getD_eq_getElem?_getD, hb']
          have hmem : tl.getD b' 0 ∈ tl := by
            rw [hget]
            exact List.getElem_mem hb'
          have hlt := hhd (tl.getD b' 0) hmem
          omega
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
          have ha' : a' < tl.length := by simp at ha; omega
          have hget : tl.getD a' 0 = tl[a'] := by simp [List.getD_eq_getElem?_getD, ha']
          have hmem : tl.getD a' 0 ∈ tl := by
            rw [hget]
            exact List.getElem_mem ha'
          have hlt := hhd (tl.getD a' 0) hmem
          omega
        | succ b' =>
          simp only [List.getD_cons_succ] at heq
          have ha' : a' < tl.length := by simp at ha; omega
          have hb' : b' < tl.length := by simp at hb; omega
          have h := ihp a' b' ha' hb' heq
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

theorem fp_kernel_large_support (p : Nat) (hp : PrimeFieldSpec p) (M r : Nat) (rows : Nat → Nat → Nat) :
    ∃ c : Nat → Nat, M <= r + suppCardP p M c ∧
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % p = 0) := by
  have haux : ∀ k (c : Nat → Nat), M - suppCardP p M c <= k →
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % p = 0) →
      ∃ c' : Nat → Nat, M <= r + suppCardP p M c' ∧
        (∀ i, i < r → finSum (fun j => rows i j * c' j) M % p = 0) := by
    intro k
    induction k with
    | zero =>
      intro c hle horth
      exact ⟨c, by omega, horth⟩
    | succ k ih =>
      intro c hle horth
      by_cases hdone : M <= r + suppCardP p M c
      · exact ⟨c, hdone, horth⟩
      · let zeros := (List.range M).filter (fun j => c j % p == 0)
        have hlen_zeros : zeros.length + suppCardP p M c = M := by
          have hgen : ∀ m, ((List.range m).filter (fun j => c j % p == 0)).length +
              finSum (fun j => if c j % p != 0 then 1 else 0) m = m := by
            intro m
            induction m with
            | zero => simp [finSum]
            | succ q ihq =>
              rw [List.range_succ, List.filter_append, List.length_append, finSum_succ]
              simp only [List.filter_cons, List.filter_nil]
              by_cases hz : c q % p = 0
              · have h1 : (c q % p == 0) = true := by simp [hz]
                have h2 : (c q % p != 0) = false := by simp [hz]
                simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]
                omega
              · have h1 : (c q % p == 0) = false := by simp [hz]
                have h2 : (c q % p != 0) = true := bne_iff_ne.mpr hz
                simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, List.length_nil]
                omega
          exact hgen M
        let subRows : Nat → Nat → Nat := fun i idx => rows i (zeros.getD idx 0)
        match fp_homog_exists_nonzero p hp r zeros.length subRows (by omega) with
        | ⟨d_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hd_orth⟩ =>
          let d : Nat → Nat := fun x =>
            finSum (fun idx => if zeros.getD idx 0 = x then d_sub idx else 0) zeros.length
          have hnodup := list_range_filter_nodup M (fun j => c j % p == 0)
          have hmem_z : ∀ idx, idx < zeros.length → zeros.getD idx 0 < M ∧ c (zeros.getD idx 0) % p = 0 := by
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
                simp
              · have hne : zeros.getD j 0 ≠ zeros.getD idx 0 := fun h => hji (hnodup j idx hj hidx h)
                simp only [hne, hji, ite_false]
            rw [finSum_congr zeros.length hc, finSum_indicator d_sub idx zeros.length hidx]
          have hd_off_z : ∀ x, c x % p ≠ 0 → d x = 0 := by
            intro x hnz
            dsimp only [d]
            have hc : ∀ idx, idx < zeros.length →
                (if zeros.getD idx 0 = x then d_sub idx else 0) = 0 := by
              intro idx hidx
              have hne : zeros.getD idx 0 ≠ x := fun h => by
                rw [← h] at hnz
                exact hnz (hmem_z idx hidx).2
              simp only [hne, ite_false]
            rw [finSum_congr zeros.length hc, finSum_zero]
          let c_next : Nat → Nat := fun x => (c x + d x) % p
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
                (if x = zeros.getD idx 0 then rows i x * d_sub idx else 0) := fun x _ => by
              by_cases heq : x = zeros.getD idx 0 <;> simp [heq, eq_comm]
            rw [finSum_congr M hc,
                finSum_indicator (fun x => rows i x * d_sub idx) (zeros.getD idx 0) M (hmem_z idx hidx).1]
          have hnext_orth : ∀ i, i < r → finSum (fun x => rows i x * c_next x) M % p = 0 := by
            intro i hi
            have h1 : finSum (fun x => rows i x * c_next x) M % p =
                (finSum (fun x => rows i x * c x) M + finSum (fun x => rows i x * d x) M) % p := by
              rw [← finSum_add]
              apply finSum_mod_congr p M
              intro x _
              dsimp only [c_next]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
            rw [h1, hd_sum_eq i hi, Nat.add_mod, horth i hi, hd_orth i hi]
            simp
          have hsupp_gt : suppCardP p M c < suppCardP p M c_next := by
            unfold suppCardP
            let x_new := zeros.getD idx0 0
            have hx_new_lt : x_new < M := (hmem_z idx0 hidx0_lt).1
            have hx_new_old : c x_new % p = 0 := (hmem_z idx0 hidx0_lt).2
            have hx_new_d : d x_new % p ≠ 0 := by
              rw [hd_at_z idx0 hidx0_lt]
              exact hidx0_nz
            have hx_new_next : c_next x_new % p ≠ 0 := by
              dsimp only [c_next]
              rw [Nat.mod_mod, Nat.add_mod, hx_new_old, Nat.zero_add, Nat.mod_mod]
              exact hx_new_d
            have hpt_le : ∀ x, x < M →
                (if c x % p != 0 then 1 else 0) <= (if c_next x % p != 0 then 1 else 0) := by
              intro x _
              by_cases hcx : c x % p = 0
              · have hb : (c x % p != 0) = false := by simp [hcx]
                simp [hb]
              · have hd0 : d x = 0 := hd_off_z x hcx
                have hcn : c_next x % p ≠ 0 := by
                  dsimp only [c_next]
                  rw [hd0, Nat.add_zero, Nat.mod_mod]
                  exact hcx
                have hb1 : (c x % p != 0) = true := bne_iff_ne.mpr hcx
                have hb2 : (c_next x % p != 0) = true := bne_iff_ne.mpr hcn
                simp [hb1, hb2]
            let M' := M - 1
            have hM_eq : M = M' + 1 := by omega
            rw [hM_eq, finSum_skip_split _ x_new M' (by omega), finSum_skip_split _ x_new M' (by omega)]
            have hsub_le := finSum_mono M' (fun j hj => hpt_le (skipIdx x_new j) (by rw [hM_eq]; exact skipIdx_lt x_new M' j hj))
            have hb_old : (c x_new % p != 0) = false := by simp [hx_new_old]
            have hb_new : (c_next x_new % p != 0) = true := bne_iff_ne.mpr hx_new_next
            simp only [hb_old, hb_new, ite_true, ite_false, Bool.false_eq_true]
            omega
          exact ih c_next (by omega) hnext_orth
  exact haux M (fun _ => 0) (by omega)
    (fun _ _ => by rw [finSum_congr M (fun _ _ => Nat.mul_zero _), finSum_zero]; simp)

theorem diagonal_tensor_slice_rank_lb_p (p : Nat) (hp : PrimeFieldSpec p) (M r1 r2 r3 : Nat)
    (T : Nat → Nat → Nat → Nat)
    (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
    (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
    (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat)
    (hdiag : ∀ x y z, x < M → y < M → z < M → T x y z % p = if x = y ∧ y = z then 1 else 0)
    (hdecomp : ∀ x y z, x < M → y < M → z < M →
      T x y z % p = (finSum (fun i => f1 i x * g1 i y z) r1 +
                     finSum (fun j => f2 j y * g2 j x z) r2 +
                     finSum (fun k => f3 k z * g3 k x y) r3) % p) :
    M <= r1 + r2 + r3 := by
  by_cases hle : M <= r1 + r2 + r3
  · exact hle
  · exfalso
    match fp_kernel_large_support p hp M r1 f1 with
    | ⟨c, hsupp_lb, hc_orth⟩ =>
      let S := (List.range M).filter (fun y => c y % p != 0)
      have hS_len : S.length = suppCardP p M c := by
        dsimp only [S]
        unfold suppCardP
        have hgen : ∀ m, ((List.range m).filter (fun y => c y % p != 0)).length =
            finSum (fun y => if c y % p != 0 then 1 else 0) m := by
          intro m
          induction m with
          | zero => simp [finSum]
          | succ q ihq =>
            rw [List.range_succ, List.filter_append, List.length_append, finSum_succ]
            simp only [List.filter_cons, List.filter_nil]
            cases (c q % p != 0) <;> simp [ihq]
        exact hgen M
      let leftRows : Nat → Nat → Nat := fun idx_r idx_s =>
        let y := S.getD idx_s 0
        if idx_r < r2 then f2 idx_r y else finSum (fun x => c x * g3 (idx_r - r2) x y) M
      match fp_homog_exists_nonzero p hp (r2 + r3) S.length leftRows (by omega) with
      | ⟨v_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hv_orth⟩ =>
        let z0 := S.getD idx0 0
        have hS_mem : ∀ idx, idx < S.length → S.getD idx 0 < M ∧ c (S.getD idx 0) % p ≠ 0 := by
          intro idx hidx
          have hget : S.getD idx 0 = S[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget]
          have hm := List.getElem_mem hidx
          simp only [S, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hm
          exact hm
        have hS_nodup := list_range_filter_nodup M (fun y => c y % p != 0)
        have hz0_lt : z0 < M := (hS_mem idx0 hidx0_lt).1
        have hz0_c : c z0 % p ≠ 0 := (hS_mem idx0 hidx0_lt).2
        have hway1 :
            finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % p =
            (v_sub idx0 * c z0) % p := by
          have hinner : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % p =
              (if idx = idx0 then v_sub idx * c z0 else 0) % p := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            have hT_mod :
                finSum (fun x => c x * T x (S.getD idx 0) z0) M % p =
                finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M % p :=
              finSum_mod_congr p M (fun x hx => by
                rw [Nat.mul_mod, hdiag x (S.getD idx 0) z0 hx hy_lt hz0_lt]
                split <;> simp)
            rw [Nat.mul_mod, hT_mod, ← Nat.mul_mod]
            by_cases heq : idx = idx0
            · subst heq
              have hcond : ∀ x, x < M →
                  (if x = z0 ∧ z0 = z0 then c x else 0) = (if x = z0 then c x else 0) :=
                fun x _ => by simp
              rw [finSum_congr M hcond, finSum_indicator c z0 M hz0_lt]
              simp
            · have hne : S.getD idx 0 ≠ z0 := fun h => heq (hS_nodup idx idx0 hidx hidx0_lt h)
              have hzero : finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M = 0 := by
                calc finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M
                    = finSum (fun _ => 0) M := finSum_congr M (fun x _ => by
                        have hnot : ¬ (x = S.getD idx 0 ∧ S.getD idx 0 = z0) := fun h => hne h.2
                        simp only [hnot, ite_false])
                  _ = 0 := finSum_zero M
              rw [hzero]
              simp [heq]
          rw [finSum_mod_congr p S.length hinner,
              finSum_indicator (fun idx => v_sub idx * c z0) idx0 S.length hidx0_lt]
        have hway2 :
            finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % p = 0 := by
          have h1 : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % p =
              (v_sub idx * (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                            finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) % p := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            rw [Nat.mul_mod]
            have hT_exp : finSum (fun x => c x * T x (S.getD idx 0) z0) M % p =
                (finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 +
                 finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3) % p := by
              have hT_sub : finSum (fun x => c x * T x (S.getD idx 0) z0) M % p =
                  finSum (fun x => c x *
                    (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                     finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                     finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3)) M % p :=
                finSum_mod_congr p M (fun x hx => by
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
            have hk1 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % p = 0 := by
              have h0 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % p =
                  finSum (fun _ => 0) r1 % p :=
                finSum_mod_congr p r1 (fun i hi => by
                  rw [Nat.mul_mod, hc_orth i hi]
                  simp)
              rw [h0, finSum_zero]
              simp
            rw [hT_exp, Nat.add_mod, Nat.add_mod (finSum _ r1), hk1, Nat.zero_add,
                Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
          rw [finSum_mod_congr p S.length h1]
          have hdist2 :
              finSum (fun idx => v_sub idx *
                (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) S.length =
              finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                finSum (fun x => c x * g2 j x z0) M) r2 +
              finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                f3 k z0) r3 := by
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
                simp [hj]
                grind
              · apply finSum_congr r3
                intro k _
                dsimp only [leftRows]
                have hnot : ¬ (r2 + k < r2) := by omega
                have hsub : r2 + k - r2 = k := by omega
                simp [hnot, hsub]
                grind
            rw [finSum_congr S.length hpt, finSum_add,
                finSum_swap (fun idx j => (leftRows j idx * v_sub idx) * finSum (fun x => c x * g2 j x z0) M),
                finSum_swap (fun idx k => (leftRows (r2 + k) idx * v_sub idx) * f3 k z0)]
            congr 1
            · apply finSum_congr r2; intro j _; rw [finSum_mul_right]
            · apply finSum_congr r3; intro k _; rw [finSum_mul_right]
          rw [hdist2, Nat.add_mod]
          have hk2 : finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
              finSum (fun x => c x * g2 j x z0) M) r2 % p = 0 := by
            have h0 : finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                finSum (fun x => c x * g2 j x z0) M) r2 % p = finSum (fun _ => 0) r2 % p :=
              finSum_mod_congr p r2 (fun j hj => by
                rw [Nat.mul_mod, hv_orth j (by omega)]
                simp)
            rw [h0, finSum_zero]
            simp
          have hk3 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
              f3 k z0) r3 % p = 0 := by
            have h0 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                f3 k z0) r3 % p = finSum (fun _ => 0) r3 % p :=
              finSum_mod_congr p r3 (fun k hk => by
                rw [Nat.mul_mod, hv_orth (r2 + k) (by omega)]
                simp)
            rw [h0, finSum_zero]
            simp
          rw [hk2, hk3]
          simp
        rw [hway1] at hway2
        exact hp.mul_nz (v_sub idx0) (c z0) hidx0_nz hz0_c hway2

/-- Nonvacuity and tightness check for `diagonal_tensor_slice_rank_lb_p`:
    the diagonal tensor on `[0, M)^3` admits an explicit `r1 = M, r2 = 0, r3 = 0`
    slice decomposition over every odd prime field `F_p`. -/
theorem nonvacuity_diagonal_tensor_slice_rank_lb_p (p : Nat) (hp : PrimeFieldSpec p) (M : Nat) :
    let T : Nat → Nat → Nat → Nat := fun x y z => if x = y ∧ y = z then 1 else 0
    let f1 : Nat → Nat → Nat := fun i x => if x = i then 1 else 0
    let g1 : Nat → Nat → Nat → Nat := fun i y z => if y = i ∧ z = i then 1 else 0
    let zf : Nat → Nat → Nat := fun _ _ => 0
    let zg : Nat → Nat → Nat → Nat := fun _ _ _ => 0
    (∀ x y z, x < M → y < M → z < M → T x y z % p = if x = y ∧ y = z then 1 else 0) ∧
    (∀ x y z, x < M → y < M → z < M →
      T x y z % p = (finSum (fun i => f1 i x * g1 i y z) M +
                     finSum (fun j => zf j y * zg j x z) 0 +
                     finSum (fun k => zf k z * zg k x y) 0) % p) ∧
    M <= M + 0 + 0 := by
  have hge3 := hp.ge3
  have hdiag : ∀ x y z, x < M → y < M → z < M →
      (if x = y ∧ y = z then 1 else 0) % p = if x = y ∧ y = z then 1 else 0 := by
    intro x y z _ _ _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · simp
  refine ⟨hdiag, ?_, by omega⟩
  intro x y z hx _ _
  simp only [finSum, Nat.add_zero]
  have hsum : finSum (fun i => (if x = i then 1 else 0) * (if y = i ∧ z = i then 1 else 0)) M =
      if x = y ∧ y = z then 1 else 0 := by
    have hc : ∀ i, i < M →
        (if x = i then 1 else 0) * (if y = i ∧ z = i then 1 else 0) =
        if i = x then (if y = i ∧ z = i then 1 else 0) else 0 := by
      intro i _
      by_cases hxi : i = x
      · subst hxi; simp
      · have hne : x ≠ i := Ne.symm hxi
        simp [hxi, hne]
    rw [finSum_congr M hc, finSum_indicator (fun i => if y = i ∧ z = i then 1 else 0) x M hx]
    by_cases hxyz : x = y ∧ y = z
    · have h1 : y = x ∧ z = x := ⟨hxyz.1.symm, (hxyz.1.trans hxyz.2).symm⟩
      have hL : (if y = x ∧ z = x then 1 else 0) = 1 := by
        split
        · rfl
        · contradiction
      have hR : (if x = y ∧ y = z then 1 else 0) = 1 := by
        split
        · rfl
        · contradiction
      rw [hL, hR]
    · have h1 : ¬ (y = x ∧ z = x) := fun h => hxyz ⟨h.1.symm, h.1.trans h.2.symm⟩
      simp only [h1, hxyz, ite_false]
  rw [hsum]

/-! ### Part 3: Zero-Table Recursive Trinomial Expansion & Universal Slice-Rank Bound -/

/-- Base-`p` 3-AP equation `x + (p - 2)*y + z ≡ 0 (mod p)` coordinatewise. -/
def fpAP3 (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, x, y, z =>
    (x % p + (p - 2) * (y % p) + z % p) % p + p * fpAP3 p n (x / p) (y / p) (z / p)

theorem fpAP3_diag (p : Nat) (hp : 3 <= p) : ∀ n x, fpAP3 p n x x x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [fpAP3]
    rw [fpAP3_diag p hp n (x / p), Nat.mul_zero, Nat.add_zero]
    have heq : x % p + (p - 2) * (x % p) + x % p = p * (x % p) := by
      have h2 : 2 + (p - 2) = p := by omega
      calc x % p + (p - 2) * (x % p) + x % p
          = (2 + (p - 2)) * (x % p) := by grind
        _ = p * (x % p) := by rw [h2]
    rw [heq, Nat.mul_mod_right]

def Is3APFreeP (p n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < p ^ n → y < p ^ n → z < p ^ n →
    A x = true → A y = true → A z = true → fpAP3 p n x y z = 0 → x = y ∧ y = z

def setCard (M : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => if A x then 1 else 0) M

/-- Zero-table recursive coefficient of `u^a v^b w^c` in `(u + (p - 2)*v + w)^k mod p`. -/
def trinomCoeff (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, a, b, c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0
  | k + 1, a, b, c =>
    ((if 0 < a then trinomCoeff p k (a - 1) b c else 0) +
     (if 0 < b then (p - 2) * trinomCoeff p k a (b - 1) c else 0) +
     (if 0 < c then trinomCoeff p k a b (c - 1) else 0)) % p

theorem trinomCoeff_zero_of_deg_gt (p : Nat) :
    ∀ k a b c, k < a + b + c → trinomCoeff p k a b c = 0
  | 0, a, b, c, h => by
    simp only [trinomCoeff]
    have hnot : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by omega
    simp [hnot]
  | k + 1, a, b, c, h => by
    simp only [trinomCoeff]
    have h1 : (if 0 < a then trinomCoeff p k (a - 1) b c else 0) = 0 := by
      split
      · exact trinomCoeff_zero_of_deg_gt p k (a - 1) b c (by omega)
      · rfl
    have h2 : (if 0 < b then (p - 2) * trinomCoeff p k a (b - 1) c else 0) = 0 := by
      split
      · rw [trinomCoeff_zero_of_deg_gt p k a (b - 1) c (by omega)]; simp
      · rfl
    have h3 : (if 0 < c then trinomCoeff p k a b (c - 1) else 0) = 0 := by
      split
      · exact trinomCoeff_zero_of_deg_gt p k a b (c - 1) (by omega)
      · rfl
    rw [h1, h2, h3]
    simp

theorem trinomCoeff_eval (p : Nat) (hp : 3 <= p) (u v w : Nat) :
    ∀ k, k < p →
      finSum (fun a => finSum (fun b => finSum (fun c =>
        trinomCoeff p k a b c * (u ^ a * v ^ b * w ^ c)) p) p) p % p =
      (u + (p - 2) * v + w) ^ k % p
  | 0, _ => by
    have hp0 : 0 < p := by omega
    have h0 : finSum (fun a => finSum (fun b => finSum (fun c =>
                (if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p = 1 := by
      have ha : ∀ a, a < p →
          finSum (fun b => finSum (fun c =>
            (if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) * (u ^ a * v ^ b * w ^ c)) p) p =
          if a = 0 then 1 else 0 := by
        intro a _
        by_cases ha0 : a = 0
        · subst ha0
          have h00 : (if (0 : Nat) = 0 then 1 else 0) = 1 := rfl
          rw [h00]
          have hb : ∀ b, b < p →
              finSum (fun c =>
                (if 0 = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) * (u ^ 0 * v ^ b * w ^ c)) p =
              if b = 0 then 1 else 0 := by
            intro b _
            by_cases hb0 : b = 0
            · subst hb0
              rw [h00]
              have hc : ∀ c, c < p →
                  (if 0 = 0 ∧ 0 = 0 ∧ c = 0 then 1 else 0) * (u ^ 0 * v ^ 0 * w ^ c) =
                  if c = 0 then 1 else 0 := by
                intro c _
                by_cases hc0 : c = 0 <;> simp [hc0]
              rw [finSum_congr p hc, finSum_indicator (fun _ => 1) 0 p hp0]
            · simp only [hb0, false_and, and_false, ite_false, Nat.zero_mul, finSum_zero]
          rw [finSum_congr p hb, finSum_indicator (fun _ => 1) 0 p hp0]
        · simp only [ha0, false_and, ite_false, Nat.zero_mul, finSum_zero]
      rw [finSum_congr p ha, finSum_indicator (fun _ => 1) 0 p hp0]
    simp only [trinomCoeff]
    rw [h0]
    simp
  | k + 1, hk => by
    have ih := trinomCoeff_eval p hp u v w k (by omega)
    have hshift : ∀ (f : Nat → Nat) (x : Nat), f (p - 1) = 0 →
        finSum (fun i => (if 0 < i then f (i - 1) else 0) * x ^ i) p =
        x * finSum (fun i => f i * x ^ i) p := by
      intro f x hlast
      have hp1 : p = (p - 1) + 1 := by omega
      have hsplit : ∀ m, finSum (fun i => (if 0 < i then f (i - 1) else 0) * x ^ i) (m + 1) =
                         x * finSum (fun i => f i * x ^ i) m := by
        intro m
        induction m with
        | zero => simp [finSum]
        | succ q ihq =>
          rw [finSum_succ _ (q + 1), ihq, finSum_succ _ q, Nat.mul_add]
          have hq : 0 < q + 1 := Nat.succ_pos q
          simp only [hq, ite_true, Nat.add_sub_cancel, Nat.pow_succ]
          grind
      conv => lhs; rw [hp1]
      rw [hsplit (p - 1)]
      conv => rhs; rw [hp1]
      rw [finSum_succ, hlast, Nat.zero_mul, Nat.add_zero]
    have hsp3 :
        finSum (fun a => finSum (fun b => finSum (fun c =>
          trinomCoeff p (k + 1) a b c * (u ^ a * v ^ b * w ^ c)) p) p) p % p =
        (finSum (fun a => finSum (fun b => finSum (fun c =>
            (if 0 < a then trinomCoeff p k (a - 1) b c else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p +
         finSum (fun a => finSum (fun b => finSum (fun c =>
            (if 0 < b then (p - 2) * trinomCoeff p k a (b - 1) c else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p +
         finSum (fun a => finSum (fun b => finSum (fun c =>
            (if 0 < c then trinomCoeff p k a b (c - 1) else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p) % p := by
      rw [← finSum_add, ← finSum_add]
      apply finSum_mod_congr p p
      intro a _
      rw [← finSum_add, ← finSum_add]
      apply finSum_mod_congr p p
      intro b _
      rw [← finSum_add, ← finSum_add]
      apply finSum_mod_congr p p
      intro c _
      dsimp only [trinomCoeff]
      rw [Nat.mul_mod ((_ + _ + _) % p), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      grind
    rw [hsp3]
    let S := finSum (fun a => finSum (fun b => finSum (fun c =>
      trinomCoeff p k a b c * (u ^ a * v ^ b * w ^ c)) p) p) p
    have hT1 : finSum (fun a => finSum (fun b => finSum (fun c =>
        (if 0 < a then trinomCoeff p k (a - 1) b c else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p = u * S := by
      have h1 : ∀ a, a < p →
          finSum (fun b => finSum (fun c =>
            (if 0 < a then trinomCoeff p k (a - 1) b c else 0) * (u ^ a * v ^ b * w ^ c)) p) p =
          (if 0 < a then finSum (fun b => finSum (fun c =>
            trinomCoeff p k (a - 1) b c * (v ^ b * w ^ c)) p) p else 0) * u ^ a := by
        intro a _
        by_cases ha : 0 < a
        · simp only [ha, ite_true, ← finSum_mul_right]
          apply finSum_congr p
          intro b _
          apply finSum_congr p
          intro c _
          grind
        · simp [ha, finSum_zero]
      have hlast1 : finSum (fun b => finSum (fun c =>
          trinomCoeff p k (p - 1) b c * (v ^ b * w ^ c)) p) p = 0 := by
        calc finSum (fun b => finSum (fun c => trinomCoeff p k (p - 1) b c * (v ^ b * w ^ c)) p) p
            = finSum (fun _ => 0) p := finSum_congr p (fun b _ => by
                calc finSum (fun c => trinomCoeff p k (p - 1) b c * (v ^ b * w ^ c)) p
                    = finSum (fun _ => 0) p := finSum_congr p (fun c _ => by
                        rw [trinomCoeff_zero_of_deg_gt p k (p - 1) b c (by omega)]
                        simp)
                  _ = 0 := finSum_zero p)
          _ = 0 := finSum_zero p
      rw [finSum_congr p h1,
          hshift (fun a => finSum (fun b => finSum (fun c =>
            trinomCoeff p k a b c * (v ^ b * w ^ c)) p) p) u hlast1]
      congr 1
      dsimp only [S]
      apply finSum_congr p
      intro a _
      rw [← finSum_mul_right]
      apply finSum_congr p
      intro b _
      rw [← finSum_mul_right]
      apply finSum_congr p
      intro c _
      grind
    have hT2 : finSum (fun a => finSum (fun b => finSum (fun c =>
        (if 0 < b then (p - 2) * trinomCoeff p k a (b - 1) c else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p =
        ((p - 2) * v) * S := by
      dsimp only [S]
      rw [← finSum_mul_left]
      apply finSum_congr p
      intro a _
      have h1 : ∀ b, b < p →
          finSum (fun c =>
            (if 0 < b then (p - 2) * trinomCoeff p k a (b - 1) c else 0) * (u ^ a * v ^ b * w ^ c)) p =
          (p - 2) * ((if 0 < b then finSum (fun c =>
            trinomCoeff p k a (b - 1) c * (u ^ a * w ^ c)) p else 0) * v ^ b) := by
        intro b _
        by_cases hb : 0 < b
        · simp only [hb, ite_true, ← finSum_mul_right, ← finSum_mul_left]
          apply finSum_congr p
          intro c _
          grind
        · simp [hb, finSum_zero]
      have hlast2 : finSum (fun c => trinomCoeff p k a (p - 1) c * (u ^ a * w ^ c)) p = 0 := by
        calc finSum (fun c => trinomCoeff p k a (p - 1) c * (u ^ a * w ^ c)) p
            = finSum (fun _ => 0) p := finSum_congr p (fun c _ => by
                rw [trinomCoeff_zero_of_deg_gt p k a (p - 1) c (by omega)]
                simp)
          _ = 0 := finSum_zero p
      rw [finSum_congr p h1, finSum_mul_left,
          hshift (fun b => finSum (fun c => trinomCoeff p k a b c * (u ^ a * w ^ c)) p) v hlast2]
      rw [← Nat.mul_assoc]
      congr 1
      apply finSum_congr p
      intro b _
      rw [← finSum_mul_right]
      apply finSum_congr p
      intro c _
      grind
    have hT3 : finSum (fun a => finSum (fun b => finSum (fun c =>
        (if 0 < c then trinomCoeff p k a b (c - 1) else 0) * (u ^ a * v ^ b * w ^ c)) p) p) p = w * S := by
      dsimp only [S]
      rw [← finSum_mul_left]
      apply finSum_congr p
      intro a _
      rw [← finSum_mul_left]
      apply finSum_congr p
      intro b _
      have h1 : ∀ c, c < p →
          (if 0 < c then trinomCoeff p k a b (c - 1) else 0) * (u ^ a * v ^ b * w ^ c) =
          (if 0 < c then trinomCoeff p k a b (c - 1) * (u ^ a * v ^ b) else 0) * w ^ c := by
        intro c _
        by_cases hc : 0 < c
        · simp only [hc, ite_true]; grind
        · simp [hc]
      have hlast3 : trinomCoeff p k a b (p - 1) * (u ^ a * v ^ b) = 0 := by
        rw [trinomCoeff_zero_of_deg_gt p k a b (p - 1) (by omega)]
        simp
      rw [finSum_congr p h1, hshift (fun c => trinomCoeff p k a b c * (u ^ a * v ^ b)) w hlast3]
      congr 1
      apply finSum_congr p
      intro c _
      grind
    rw [hT1, hT2, hT3]
    have hre : u * S + (p - 2) * v * S + w * S = S * (u + (p - 2) * v + w) := by grind
    rw [hre, Nat.mul_mod, ih, ← Nat.mul_mod, ← Nat.pow_succ]

/-- Single-coordinate 3-AP indicator coefficient `1 - (u + (p-2)v + w)^(p-1) mod p`. -/
def C1_p (p a b c : Nat) : Nat :=
  if a = 0 ∧ b = 0 ∧ c = 0 then (1 + (p - 1) * trinomCoeff p (p - 1) 0 0 0) % p
  else ((p - 1) * trinomCoeff p (p - 1) a b c) % p

theorem C1_p_zero_of_deg_gt (p a b c : Nat) (hgt : p - 1 < a + b + c) : C1_p p a b c = 0 := by
  unfold C1_p
  have hnot : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by omega
  simp only [hnot, ite_false]
  rw [trinomCoeff_zero_of_deg_gt p (p - 1) a b c hgt]
  simp

private theorem mod_lin3 (p u v w : Nat) :
    (u % p + (p - 2) * (v % p) + w % p) % p = (u + (p - 2) * v + w) % p := by
  have hmul : ((p - 2) * (v % p)) % p = ((p - 2) * v) % p := by
    calc ((p - 2) * (v % p)) % p
        = ((p - 2) % p * (v % p % p)) % p := Nat.mul_mod _ _ p
      _ = ((p - 2) % p * (v % p)) % p := by rw [Nat.mod_mod]
      _ = ((p - 2) * v) % p := (Nat.mul_mod _ _ p).symm
  have h12 : (u % p + (p - 2) * (v % p)) % p = (u + (p - 2) * v) % p := by
    calc (u % p + (p - 2) * (v % p)) % p
        = (u % p % p + ((p - 2) * (v % p)) % p) % p := Nat.add_mod _ _ p
      _ = (u % p + ((p - 2) * v) % p) % p := by rw [Nat.mod_mod, hmul]
      _ = (u + (p - 2) * v) % p := (Nat.add_mod _ _ p).symm
  calc (u % p + (p - 2) * (v % p) + w % p) % p
      = ((u % p + (p - 2) * (v % p)) % p + w % p % p) % p := Nat.add_mod _ _ p
    _ = ((u + (p - 2) * v) % p + w % p) % p := by rw [h12, Nat.mod_mod]
    _ = (u + (p - 2) * v + w) % p := (Nat.add_mod _ _ p).symm

theorem C1_p_sum_eq_delta (p : Nat) (hp : PrimeFieldSpec p) (u v w : Nat) :
    finSum (fun a => finSum (fun b => finSum (fun c =>
      C1_p p a b c * ((u % p) ^ a * (v % p) ^ b * (w % p) ^ c)) p) p) p % p =
    if (u + (p - 2) * v + w) % p = 0 then 1 else 0 := by
  have hge3 := hp.ge3
  have hp0 : 0 < p := by omega
  have hrew :
      finSum (fun a => finSum (fun b => finSum (fun c =>
        C1_p p a b c * ((u % p) ^ a * (v % p) ^ b * (w % p) ^ c)) p) p) p % p =
      (1 + (p - 1) * finSum (fun a => finSum (fun b => finSum (fun c =>
        trinomCoeff p (p - 1) a b c * ((u % p) ^ a * (v % p) ^ b * (w % p) ^ c)) p) p) p) % p := by
    have h1_ind : 1 = finSum (fun a => finSum (fun b => finSum (fun c =>
        if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) p) p) p := by
      have ha : ∀ a, a < p →
          finSum (fun b => finSum (fun c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) p) p =
          if a = 0 then 1 else 0 := by
        intro a _
        by_cases ha0 : a = 0
        · subst ha0
          have h00 : (if (0 : Nat) = 0 then 1 else 0) = 1 := rfl
          rw [h00]
          have hb : ∀ b, b < p →
              finSum (fun c => if 0 = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) p =
              if b = 0 then 1 else 0 := by
            intro b _
            by_cases hb0 : b = 0
            · subst hb0
              rw [h00]
              have hc : ∀ c, c < p → (if 0 = 0 ∧ 0 = 0 ∧ c = 0 then 1 else 0) = if c = 0 then 1 else 0 :=
                fun c _ => by by_cases hc0 : c = 0 <;> simp [hc0]
              rw [finSum_congr p hc, finSum_indicator (fun _ => 1) 0 p hp0]
            · simp [hb0, finSum_zero]
          rw [finSum_congr p hb, finSum_indicator (fun _ => 1) 0 p hp0]
        · simp [ha0, finSum_zero]
      rw [finSum_congr p ha, finSum_indicator (fun _ => 1) 0 p hp0]
    have hrew_rhs :
        1 + (p - 1) * finSum (fun a => finSum (fun b => finSum (fun c =>
          trinomCoeff p (p - 1) a b c * ((u % p) ^ a * (v % p) ^ b * (w % p) ^ c)) p) p) p =
        finSum (fun a => finSum (fun b => finSum (fun c =>
          (if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0) +
          (p - 1) * (trinomCoeff p (p - 1) a b c * ((u % p) ^ a * (v % p) ^ b * (w % p) ^ c))) p) p) p := by
      conv => lhs; arg 1; rw [h1_ind]
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr p
      intro a _
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr p
      intro b _
      rw [← finSum_mul_left, ← finSum_add]
    rw [hrew_rhs]
    apply finSum_mod_congr p p
    intro a _
    apply finSum_mod_congr p p
    intro b _
    apply finSum_mod_congr p p
    intro c _
    unfold C1_p
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · have ha : a = 0 := h0.1
      have hb : b = 0 := h0.2.1
      have hc : c = 0 := h0.2.2
      subst ha hb hc
      simp
    · simp only [h0, ite_false, Nat.zero_add]
      rw [Nat.mul_mod ((_ * _) % p), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      grind
  rw [hrew, Nat.add_mod, Nat.mul_mod (p - 1),
      trinomCoeff_eval p hge3 (u % p) (v % p) (w % p) (p - 1) (by omega),
      ← Nat.mul_mod, ← Nat.add_mod]
  have hsum_mod : (u % p + (p - 2) * (v % p) + w % p) % p = (u + (p - 2) * v + w) % p :=
    mod_lin3 p u v w
  have hpow_mod : (u % p + (p - 2) * (v % p) + w % p) ^ (p - 1) % p =
                  (u + (p - 2) * v + w) ^ (p - 1) % p := by
    have hbase : ∀ x y k, x % p = y % p → x ^ k % p = y ^ k % p := by
      intro x y k hxy
      induction k with
      | zero => rfl
      | succ q ihq => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihq, hxy, ← Nat.mul_mod]
    exact hbase _ _ (p - 1) hsum_mod
  rw [Nat.add_mod, Nat.mul_mod (p - 1), hpow_mod]
  by_cases hz : (u + (p - 2) * v + w) % p = 0
  · have hp0_val : (u + (p - 2) * v + w) ^ (p - 1) % p = 0 := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      rw [hp1, Nat.pow_succ, Nat.mul_mod, hz]
      simp
    rw [hp0_val]
    simp [hz, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · rw [hp.fermat _ hz]
    simp only [hz, ite_false, Nat.mul_one, ← Nat.add_mod]
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    have hpp : 1 + (p - 1) = p := by omega
    rw [hpp, Nat.mod_self]

def degP (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => a % p + degP p n (a / p)

def monomValP (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, a, x => ((x % p) ^ (a % p) * monomValP p n (a / p) (x / p)) % p

def coeffNP (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, a, b, c => (C1_p p (a % p) (b % p) (c % p) * coeffNP p n (a / p) (b / p) (c / p)) % p

theorem coeffNP_zero_of_deg_gt (p : Nat) :
    ∀ n a b c, (p - 1) * n < degP p n a + degP p n b + degP p n c → coeffNP p n a b c = 0
  | 0, _, _, _, h => by simp [degP] at h
  | n + 1, a, b, c, h => by
    simp only [degP] at h
    simp only [coeffNP]
    by_cases h1 : p - 1 < a % p + b % p + c % p
    · rw [C1_p_zero_of_deg_gt p (a % p) (b % p) (c % p) h1]
      simp
    · have h2 : (p - 1) * n < degP p n (a / p) + degP p n (b / p) + degP p n (c / p) := by
        rw [Nat.mul_succ] at h
        omega
      rw [coeffNP_zero_of_deg_gt p n (a / p) (b / p) (c / p) h2]
      simp

theorem prod_indicator_eq_monom_sum_p (p : Nat) (hp : PrimeFieldSpec p) :
    ∀ n x y z,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        coeffNP p n a b c * monomValP p n a x * monomValP p n b y * monomValP p n c z)
        (p ^ n)) (p ^ n)) (p ^ n) % p =
      if fpAP3 p n x y z = 0 then 1 else 0
  | 0, _, _, _ => by
    have hge3 := hp.ge3
    simp [finSum, coeffNP, monomValP, fpAP3, Nat.mod_eq_of_lt (by omega : 1 < p)]
  | n + 1, x, y, z => by
    have hge3 := hp.ge3
    have hpn : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hfac :
        finSum (fun a => finSum (fun b => finSum (fun c =>
          coeffNP p (n + 1) a b c * monomValP p (n + 1) a x *
          monomValP p (n + 1) b y * monomValP p (n + 1) c z)
          (p ^ (n + 1))) (p ^ (n + 1))) (p ^ (n + 1)) % p =
        (finSum (fun ra => finSum (fun rb => finSum (fun rc =>
          C1_p p ra rb rc * ((x % p) ^ ra * (y % p) ^ rb * (z % p) ^ rc)) p) p) p *
         finSum (fun qa => finSum (fun qb => finSum (fun qc =>
          coeffNP p n qa qb qc * monomValP p n qa (x / p) *
          monomValP p n qb (y / p) * monomValP p n qc (z / p))
          (p ^ n)) (p ^ n)) (p ^ n)) % p := by
      rw [hpn, finSum_base_p_split p]
      have hmid : ∀ ra, ra < p →
          finSum (fun qa => finSum (fun b => finSum (fun c =>
            coeffNP p (n + 1) (ra + p * qa) b c * monomValP p (n + 1) (ra + p * qa) x *
            monomValP p (n + 1) b y * monomValP p (n + 1) c z)
            (p * p ^ n)) (p * p ^ n)) (p ^ n) % p =
          (finSum (fun rb => finSum (fun rc =>
            C1_p p ra rb rc * ((x % p) ^ ra * (y % p) ^ rb * (z % p) ^ rc)) p) p *
           finSum (fun qa => finSum (fun qb => finSum (fun qc =>
            coeffNP p n qa qb qc * monomValP p n qa (x / p) *
            monomValP p n qb (y / p) * monomValP p n qc (z / p))
            (p ^ n)) (p ^ n)) (p ^ n)) % p := by
        intro ra hra
        have hstep_b : ∀ qa, qa < p ^ n →
            finSum (fun b => finSum (fun c =>
              coeffNP p (n + 1) (ra + p * qa) b c * monomValP p (n + 1) (ra + p * qa) x *
              monomValP p (n + 1) b y * monomValP p (n + 1) c z)
              (p * p ^ n)) (p * p ^ n) % p =
            (finSum (fun rb => finSum (fun rc =>
              C1_p p ra rb rc * ((x % p) ^ ra * (y % p) ^ rb * (z % p) ^ rc)) p) p *
             finSum (fun qb => finSum (fun qc =>
              coeffNP p n qa qb qc * monomValP p n qa (x / p) *
              monomValP p n qb (y / p) * monomValP p n qc (z / p))
              (p ^ n)) (p ^ n)) % p := by
          intro qa _
          rw [finSum_base_p_split p]
          have hstep_rb : ∀ rb, rb < p →
              finSum (fun qb => finSum (fun c =>
                coeffNP p (n + 1) (ra + p * qa) (rb + p * qb) c * monomValP p (n + 1) (ra + p * qa) x *
                monomValP p (n + 1) (rb + p * qb) y * monomValP p (n + 1) c z)
                (p * p ^ n)) (p ^ n) % p =
              (finSum (fun rc =>
                C1_p p ra rb rc * ((x % p) ^ ra * (y % p) ^ rb * (z % p) ^ rc)) p *
               finSum (fun qb => finSum (fun qc =>
                coeffNP p n qa qb qc * monomValP p n qa (x / p) *
                monomValP p n qb (y / p) * monomValP p n qc (z / p))
                (p ^ n)) (p ^ n)) % p := by
            intro rb hrb
            have hstep_qb : ∀ qb, qb < p ^ n →
                finSum (fun c =>
                  coeffNP p (n + 1) (ra + p * qa) (rb + p * qb) c * monomValP p (n + 1) (ra + p * qa) x *
                  monomValP p (n + 1) (rb + p * qb) y * monomValP p (n + 1) c z)
                  (p * p ^ n) % p =
                (finSum (fun rc =>
                  C1_p p ra rb rc * ((x % p) ^ ra * (y % p) ^ rb * (z % p) ^ rc)) p *
                 finSum (fun qc =>
                  coeffNP p n qa qb qc * monomValP p n qa (x / p) *
                  monomValP p n qb (y / p) * monomValP p n qc (z / p)) (p ^ n)) % p := by
              intro qb _
              rw [finSum_base_p_split p, ← finSum_mul_right]
              apply finSum_mod_congr p p
              intro rc hrc
              rw [← finSum_mul_left]
              apply finSum_mod_congr p (p ^ n)
              intro qc _
              simp only [coeffNP, monomValP]
              have hma : (ra + p * qa) % p = ra := by
                rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hra]
              have hda : (ra + p * qa) / p = qa := by
                rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hra, Nat.zero_add]
              have hmb : (rb + p * qb) % p = rb := by
                rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrb]
              have hdb : (rb + p * qb) / p = qb := by
                rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrb, Nat.zero_add]
              have hmc : (rc + p * qc) % p = rc := by
                rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrc]
              have hdc : (rc + p * qc) / p = qc := by
                rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrc, Nat.zero_add]
              rw [hma, hda, hmb, hdb, hmc, hdc]
              have hstrip : ∀ a1 a2 a3 a4 : Nat,
                  ((a1 % p) * (a2 % p) * (a3 % p) * (a4 % p)) % p = (a1 * a2 * a3 * a4) % p := by
                intro a1 a2 a3 a4
                rw [Nat.mul_mod, Nat.mul_mod ((a1 % p) * (a2 % p)), Nat.mul_mod (a1 % p),
                    Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod,
                    ← Nat.mul_mod a1 a2, ← Nat.mul_mod (a1 * a2) a3, ← Nat.mul_mod (a1 * a2 * a3) a4]
              rw [hstrip]
              congr 1
              grind
            rw [finSum_mod_congr p (p ^ n) hstep_qb, ← finSum_mul_left]
          rw [finSum_mod_congr p p hstep_rb, ← finSum_mul_right]
        rw [finSum_mod_congr p (p ^ n) hstep_b, ← finSum_mul_left]
      rw [finSum_mod_congr p p hmid, ← finSum_mul_right]
    rw [hfac, Nat.mul_mod, C1_p_sum_eq_delta p hp x y z,
        prod_indicator_eq_monom_sum_p p hp n (x / p) (y / p) (z / p)]
    have hsm : (x % p + (p - 2) * (y % p) + z % p) % p = (x + (p - 2) * y + z) % p :=
      mod_lin3 p x y z
    have hfp : fpAP3 p (n + 1) x y z = (x + (p - 2) * y + z) % p + p * fpAP3 p n (x / p) (y / p) (z / p) := by
      simp only [fpAP3, hsm]
    rw [hfp]
    by_cases hlow : (x + (p - 2) * y + z) % p = 0
    · by_cases hhi : fpAP3 p n (x / p) (y / p) (z / p) = 0
      · simp [hlow, hhi, Nat.mod_eq_of_lt (by omega : 1 < p)]
      · have hne : p * fpAP3 p n (x / p) (y / p) (z / p) ≠ 0 := by
          intro hz
          rcases Nat.mul_eq_zero.mp hz with h0 | h0
          · omega
          · exact hhi h0
        simp [hlow, hhi, hne]
    · simp [hlow]

def lowDegListP (p n : Nat) : List Nat :=
  (List.range (p ^ n)).filter (fun a => decide (degP p n a <= ((p - 1) * n) / 3))

def lowDegCardP (p n : Nat) : Nat := (lowDegListP p n).length

theorem finSum_filter_eq (M : Nat) (P : Nat → Bool) (F : Nat → Nat) :
    let L := (List.range M).filter P
    finSum (fun idx => F (L.getD idx 0)) L.length = finSum (fun a => if P a then F a else 0) M := by
  dsimp only
  induction M with
  | zero => simp [finSum]
  | succ m ihm =>
    rw [List.range_succ, List.filter_append, finSum_succ]
    simp only [List.filter_cons, List.filter_nil]
    cases hpm : P m
    · simp only [Bool.false_eq_true, ite_false, List.append_nil, Nat.add_zero]
      exact ihm
    · simp only [ite_true]
      let Lm := (List.range m).filter P
      have hlen : (Lm ++ [m]).length = Lm.length + 1 := by simp
      rw [hlen, finSum_succ]
      have hlast : (Lm ++ [m]).getD Lm.length 0 = m := by simp [List.getD_eq_getElem?_getD]
      have hpre : finSum (fun idx => F ((Lm ++ [m]).getD idx 0)) Lm.length =
                  finSum (fun idx => F (Lm.getD idx 0)) Lm.length := by
        apply finSum_congr Lm.length
        intro idx hidx
        have hg : (Lm ++ [m]).getD idx 0 = Lm.getD idx 0 := by
          simp [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_left hidx]
        rw [hg]
      rw [hpre, hlast, ihm]

/-- **MAIN THEOREM 1 (UNIVERSAL ALL-ODD-PRIME ELLENBERG-GIJSWIJT MULTINOMIAL BOUND)**:
    For EVERY odd prime `p >= 3` (`PrimeFieldSpec p`), EVERY `n : Nat`, and EVERY 3-AP-free `A ⊆ F_p^n`:
      `setCard (p ^ n) A <= 3 * lowDegCardP p n`. -/
theorem universal_ellenberg_gijswijt_multinomial (p n : Nat) (hp : PrimeFieldSpec p)
    (A : Nat → Bool) (hfree : Is3APFreeP p n A) :
    setCard (p ^ n) A <= 3 * lowDegCardP p n := by
  have hge3 := hp.ge3
  let capL := (List.range (p ^ n)).filter A
  have hcapL_len : capL.length = setCard (p ^ n) A := by
    dsimp only [capL]
    unfold setCard
    have h := finSum_filter_eq (p ^ n) A (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ q ihq => simp [finSum, ihq]
    rw [h1] at h
    exact h
  have hcapL_mem : ∀ i, i < capL.length → capL.getD i 0 < p ^ n ∧ A (capL.getD i 0) = true := by
    intro i hi
    have hget : capL.getD i 0 = capL[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hm := List.getElem_mem hi
    simp only [capL, List.mem_filter, List.mem_range] at hm
    exact hm
  have hcapL_inj := list_range_filter_nodup (p ^ n) A
  let L := lowDegListP p n
  let r := L.length
  let isLow : Nat → Bool := fun a => decide (degP p n a <= ((p - 1) * n) / 3)
  let pt : Nat → Nat := fun i => capL.getD i 0
  let T : Nat → Nat → Nat → Nat := fun i j k => if fpAP3 p n (pt i) (pt j) (pt k) = 0 then 1 else 0
  let f1 : Nat → Nat → Nat := fun idx i => monomValP p n (L.getD idx 0) (pt i)
  let g1 : Nat → Nat → Nat → Nat := fun idx j k =>
    finSum (fun b => finSum (fun c =>
      coeffNP p n (L.getD idx 0) b c * monomValP p n b (pt j) * monomValP p n c (pt k)) (p ^ n)) (p ^ n)
  let f2 : Nat → Nat → Nat := fun idx j => monomValP p n (L.getD idx 0) (pt j)
  let g2 : Nat → Nat → Nat → Nat := fun idx i k =>
    finSum (fun a => finSum (fun c =>
      if !isLow a then coeffNP p n a (L.getD idx 0) c * monomValP p n a (pt i) * monomValP p n c (pt k)
      else 0) (p ^ n)) (p ^ n)
  let f3 : Nat → Nat → Nat := fun idx k => monomValP p n (L.getD idx 0) (pt k)
  let g3 : Nat → Nat → Nat → Nat := fun idx i j =>
    finSum (fun a => finSum (fun b =>
      if !isLow a && !isLow b then coeffNP p n a b (L.getD idx 0) * monomValP p n a (pt i) * monomValP p n b (pt j)
      else 0) (p ^ n)) (p ^ n)
  have hsr := diagonal_tensor_slice_rank_lb_p p hp capL.length r r r T f1 g1 f2 g2 f3 g3
    (fun i j k hi hj hk => by
      dsimp only [T]
      have hmi := hcapL_mem i hi
      have hmj := hcapL_mem j hj
      have hmk := hcapL_mem k hk
      by_cases hsum : fpAP3 p n (pt i) (pt j) (pt k) = 0
      · have heq := hfree (pt i) (pt j) (pt k) hmi.1 hmj.1 hmk.1 hmi.2 hmj.2 hmk.2 hsum
        have hij : i = j := hcapL_inj i j hi hj heq.1
        have hjk : j = k := hcapL_inj j k hj hk heq.2
        have hijk : i = j ∧ j = k := ⟨hij, hjk⟩
        have hL : (if fpAP3 p n (pt i) (pt j) (pt k) = 0 then 1 else 0) = 1 := by
          split
          · rfl
          · contradiction
        have hR : (if i = j ∧ j = k then 1 else 0) = 1 := by
          split
          · rfl
          · contradiction
        rw [hL, hR]
        exact Nat.mod_eq_of_lt (by omega : 1 < p)
      · have hnot : ¬ (i = j ∧ j = k) := by
          intro ⟨h1, h2⟩
          subst h1
          subst h2
          exact hsum (fpAP3_diag p hge3 n (pt i))
        simp only [hsum, hnot, ite_false]
        simp)
    (fun i j k _ _ _ => by
      let F : Nat → Nat → Nat → Nat := fun a b c =>
        coeffNP p n a b c * monomValP p n a (pt i) * monomValP p n b (pt j) * monomValP p n c (pt k)
      have hS1 : finSum (fun idx => f1 idx i * g1 idx j k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if isLow a then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) := by
        have h1 := finSum_filter_eq (p ^ n) isLow (fun a => monomValP p n a (pt i) *
          finSum (fun b => finSum (fun c =>
            coeffNP p n a b c * monomValP p n b (pt j) * monomValP p n c (pt k)) (p ^ n)) (p ^ n))
        dsimp only at h1
        change finSum (fun idx => monomValP p n (((List.range (p ^ n)).filter isLow).getD idx 0) (pt i) *
          finSum (fun b => finSum (fun c =>
            coeffNP p n (((List.range (p ^ n)).filter isLow).getD idx 0) b c * monomValP p n b (pt j) * monomValP p n c (pt k))
            (p ^ n)) (p ^ n)) ((List.range (p ^ n)).filter isLow).length = _
        rw [h1]
        apply finSum_congr (p ^ n)
        intro a _
        cases isLow a
        · simp [finSum_zero]
        · simp only [ite_true]
          rw [← finSum_mul_left]
          apply finSum_congr (p ^ n)
          intro b _
          rw [← finSum_mul_left]
          apply finSum_congr (p ^ n)
          intro c _
          dsimp only [F]
          grind
      have hS2 : finSum (fun idx => f2 idx j * g2 idx i k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && isLow b then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) := by
        have h2 := finSum_filter_eq (p ^ n) isLow (fun b => monomValP p n b (pt j) *
          finSum (fun a => finSum (fun c =>
            if !isLow a then coeffNP p n a b c * monomValP p n a (pt i) * monomValP p n c (pt k)
            else 0) (p ^ n)) (p ^ n))
        dsimp only at h2
        change finSum (fun idx => monomValP p n (((List.range (p ^ n)).filter isLow).getD idx 0) (pt j) *
          finSum (fun a => finSum (fun c =>
            if !isLow a then coeffNP p n a (((List.range (p ^ n)).filter isLow).getD idx 0) c * monomValP p n a (pt i) * monomValP p n c (pt k)
            else 0) (p ^ n)) (p ^ n)) ((List.range (p ^ n)).filter isLow).length = _
        rw [h2]
        have hre : finSum (fun b => if isLow b then monomValP p n b (pt j) *
            finSum (fun a => finSum (fun c =>
              if !isLow a then coeffNP p n a b c * monomValP p n a (pt i) * monomValP p n c (pt k)
              else 0) (p ^ n)) (p ^ n) else 0) (p ^ n) =
            finSum (fun b => finSum (fun a => finSum (fun c =>
              if !isLow a && isLow b then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) := by
          apply finSum_congr (p ^ n)
          intro b _
          cases isLow b
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (p ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (p ^ n)
            intro c _
            cases !isLow a
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
      have hS3 : finSum (fun idx => f3 idx k * g3 idx i j) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && !isLow b && isLow c then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) := by
        have h3 := finSum_filter_eq (p ^ n) isLow (fun c => monomValP p n c (pt k) *
          finSum (fun a => finSum (fun b =>
            if !isLow a && !isLow b then coeffNP p n a b c * monomValP p n a (pt i) * monomValP p n b (pt j)
            else 0) (p ^ n)) (p ^ n))
        dsimp only at h3
        change finSum (fun idx => monomValP p n (((List.range (p ^ n)).filter isLow).getD idx 0) (pt k) *
          finSum (fun a => finSum (fun b =>
            if !isLow a && !isLow b then coeffNP p n a b (((List.range (p ^ n)).filter isLow).getD idx 0) * monomValP p n a (pt i) * monomValP p n b (pt j)
            else 0) (p ^ n)) (p ^ n)) ((List.range (p ^ n)).filter isLow).length = _
        rw [h3]
        have hre : finSum (fun c => if isLow c then monomValP p n c (pt k) *
            finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b then coeffNP p n a b c * monomValP p n a (pt i) * monomValP p n b (pt j)
              else 0) (p ^ n)) (p ^ n) else 0) (p ^ n) =
            finSum (fun c => finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b && isLow c then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) := by
          apply finSum_congr (p ^ n)
          intro c _
          cases isLow c
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (p ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (p ^ n)
            intro b _
            cases (!isLow a && !isLow b)
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
        apply finSum_congr (p ^ n)
        intro a _
        rw [finSum_swap]
      rw [hS1, hS2, hS3, ← finSum_add, ← finSum_add]
      have hmerge :
          finSum (fun a =>
            finSum (fun b => finSum (fun c => if isLow a then F a b c else 0) (p ^ n)) (p ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (p ^ n)) (p ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && !isLow b && isLow c then F a b c else 0) (p ^ n)) (p ^ n)) (p ^ n) =
          finSum (fun a => finSum (fun b => finSum (fun c => F a b c) (p ^ n)) (p ^ n)) (p ^ n) := by
        apply finSum_congr (p ^ n)
        intro a _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (p ^ n)
        intro b _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (p ^ n)
        intro c _
        cases ha : isLow a
        · cases hb : isLow b
          · cases hc : isLow c
            · dsimp only [isLow] at ha hb hc
              have hda : ((p - 1) * n) / 3 < degP p n a := by simp at ha; exact ha
              have hdb : ((p - 1) * n) / 3 < degP p n b := by simp at hb; exact hb
              have hdc : ((p - 1) * n) / 3 < degP p n c := by simp at hc; exact hc
              simp [F, coeffNP_zero_of_deg_gt p n a b c (by omega)]
            · simp
          · simp
        · simp
      rw [hmerge, prod_indicator_eq_monom_sum_p p hp n (pt i) (pt j) (pt k)]
      dsimp only [T]
      split <;> simp [Nat.mod_eq_of_lt (by omega : 1 < p)])
  rw [hcapL_len] at hsr
  dsimp only [r, L] at hsr
  unfold lowDegCardP
  omega

/-! ### Part 4: Pure-`Nat` Bernoulli Monotonicity & Universal All-Odd-Prime Exponential Theorem -/

/-- Exact 2-term pure-`Nat` Bernoulli inequality: `(a + 1)^k >= a^k + k * a^(k - 1)` for `k >= 1`. -/
theorem nat_bernoulli_two_terms (a : Nat) :
    ∀ k, 1 <= k → a ^ k + k * a ^ (k - 1) <= (a + 1) ^ k
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := nat_bernoulli_two_terms a (k + 1) (by omega)
    have hmul := Nat.mul_le_mul_right (a + 1) ih
    rw [← Nat.pow_succ] at hmul
    have hstep : a ^ (k + 2) + (k + 2) * a ^ (k + 1) <= (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
      have hp1 : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
      have hp2 : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
      rw [hp1, hp2]
      grind
    exact Nat.le_trans hstep hmul

/-- Exact telescoping step: `(p^2 - 1)^p * (p + 1) <= p^(2*p + 1)`. -/
theorem nat_one_sub_inv_step (p : Nat) (hp : 2 <= p) :
    (p * p - 1) ^ p * (p + 1) <= p ^ (2 * p + 1) := by
  have hb := nat_bernoulli_two_terms (p * p - 1) p (by omega)
  have h1 : p * p - 1 + 1 = p * p := by
    have : 4 <= p * p := Nat.mul_le_mul hp hp
    omega
  rw [h1] at hb
  have hm := Nat.mul_le_mul_right p hb
  have hr : (p * p) ^ p * p = p ^ (2 * p + 1) := by
    have hpp : p * p = p ^ 2 := by simp [Nat.pow_succ]
    rw [hpp, ← Nat.pow_mul, ← Nat.pow_succ]
  rw [hr] at hm
  have hl : (p * p - 1) ^ p * (p + 1) <= ((p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1)) * p := by
    have hsplit : (p * p - 1) ^ p = (p * p - 1) ^ (p - 1) * (p * p - 1) := by
      have he : p = (p - 1) + 1 := by omega
      conv => lhs; arg 2; rw [he]
      rw [Nat.pow_succ]
    rw [hsplit]
    have hcoeff : (p * p - 1) * (p + 1) <= ((p * p - 1) + p) * p := by
      have hge4 : 4 <= p * p := Nat.mul_le_mul hp hp
      grind
    have hre1 : (p * p - 1) ^ (p - 1) * (p * p - 1) * (p + 1) =
                (p * p - 1) ^ (p - 1) * ((p * p - 1) * (p + 1)) := by grind
    have hre2 : ((p * p - 1) ^ (p - 1) * (p * p - 1) + p * (p * p - 1) ^ (p - 1)) * p =
                (p * p - 1) ^ (p - 1) * (((p * p - 1) + p) * p) := by grind
    rw [hre1, hre2]
    exact Nat.mul_le_mul_left _ hcoeff
  exact Nat.le_trans hl hm

/-- **PURE-`Nat` LEMMA A**: `8 * p^p <= 27 * (p - 1)^p` for ALL `p >= 3`. -/
theorem nat_27_pred_pow_ge_8_pow : ∀ p, 3 <= p → 8 * p ^ p <= 27 * (p - 1) ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | p + 1, h => by
    by_cases hp3 : p = 2
    · subst hp3; decide
    · have ih := nat_27_pred_pow_ge_8_pow p (by omega)
      have hstep := nat_one_sub_inv_step p (by omega)
      have hprod : (p - 1) ^ p * (p + 1) ^ (p + 1) = (p * p - 1) ^ p * (p + 1) := by
        have hdiff : (p - 1) * (p + 1) = p * p - 1 := by
          have hp1 : p = (p - 1) + 1 := by omega
          have hlin : (p - 1) * (p + 1) + 1 = p * p := by
            conv => rhs; rw [hp1]
            grind
          omega
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_pow, hdiff]
      have h1 : 8 * ((p - 1) ^ p * (p + 1) ^ (p + 1)) <= 8 * p ^ (2 * p + 1) := by
        rw [hprod]
        exact Nat.mul_le_mul_left 8 hstep
      have h2 : 8 * p ^ (2 * p + 1) <= 27 * (p - 1) ^ p * p ^ (p + 1) := by
        have hpow : p ^ (2 * p + 1) = p ^ p * p ^ (p + 1) := by
          have he : 2 * p + 1 = p + (p + 1) := by omega
          rw [he, Nat.pow_add]
        rw [hpow, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (p ^ (p + 1)) ih
      have hcomb := Nat.le_trans h1 h2
      have hl : 8 * ((p - 1) ^ p * (p + 1) ^ (p + 1)) = (p - 1) ^ p * (8 * (p + 1) ^ (p + 1)) := by grind
      have hr : 27 * (p - 1) ^ p * p ^ (p + 1) = (p - 1) ^ p * (27 * p ^ (p + 1)) := by grind
      rw [hl, hr] at hcomb
      have hpos : 0 < (p - 1) ^ p := Nat.pow_pos (by omega)
      exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- **PURE-`Nat` LEMMA B (tail)**: `5 * (m + 1)^(m + 1) <= 14 * m^(m + 1)` for ALL `m >= 17`. -/
theorem nat_5_succ_pow_le_14_pow_succ_ge17 :
    ∀ m, 17 <= m → 5 * (m + 1) ^ (m + 1) <= 14 * m ^ (m + 1)
  | 0, h => by omega
  | m + 1, h => by
    by_cases h16 : m = 16
    · subst h16; decide
    · have ih := nat_5_succ_pow_le_14_pow_succ_ge17 m (by omega)
      have hstep := nat_one_sub_inv_step (m + 1) (by omega)
      have hdiff : m * (m + 2) = (m + 1) * (m + 1) - 1 := by grind
      have hprod : m ^ (m + 1) * (m + 2) ^ (m + 2) = ((m + 1) * (m + 1) - 1) ^ (m + 1) * (m + 2) := by
        rw [Nat.pow_succ (m + 2), ← Nat.mul_assoc, ← Nat.mul_pow, hdiff]
      have h1 : 5 * (m ^ (m + 1) * (m + 2) ^ (m + 2)) <= 5 * (m + 1) ^ (2 * (m + 1) + 1) := by
        rw [hprod]
        exact Nat.mul_le_mul_left 5 hstep
      have h2 : 5 * (m + 1) ^ (2 * (m + 1) + 1) <= 14 * m ^ (m + 1) * (m + 1) ^ (m + 2) := by
        have hpow : (m + 1) ^ (2 * (m + 1) + 1) = (m + 1) ^ (m + 1) * (m + 1) ^ (m + 2) := by
          have he : 2 * (m + 1) + 1 = (m + 1) + (m + 2) := by omega
          rw [he, Nat.pow_add]
        rw [hpow, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right ((m + 1) ^ (m + 2)) ih
      have hcomb := Nat.le_trans h1 h2
      have hl : 5 * (m ^ (m + 1) * (m + 2) ^ (m + 2)) = m ^ (m + 1) * (5 * (m + 2) ^ (m + 2)) := by grind
      have hr : 14 * m ^ (m + 1) * (m + 1) ^ (m + 2) = m ^ (m + 1) * (14 * (m + 1) ^ (m + 2)) := by grind
      rw [hl, hr] at hcomb
      exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))

theorem nat_5_succ_pow_le_14_pow_small :
    ∀ m : Fin 17, 1 <= m.val → 5 * (m.val + 1) ^ m.val <= 14 * m.val ^ m.val := by
  decide

theorem nat_5_p_pow_le_14_pred_pow (p : Nat) (hp : 2 <= p) :
    5 * p ^ (p - 1) <= 14 * (p - 1) ^ (p - 1) := by
  let m := p - 1
  have hm : p = m + 1 := by omega
  rw [hm]
  by_cases h17 : 17 <= m
  · have h := nat_5_succ_pow_le_14_pow_succ_ge17 m h17
    have hle : 5 * (m + 1) ^ m * m <= 5 * (m + 1) ^ m * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    have hr : 5 * (m + 1) ^ m * (m + 1) = 5 * (m + 1) ^ (m + 1) := by
      rw [Nat.pow_succ]
      grind
    rw [hr] at hle
    have hcomb := Nat.le_trans hle h
    have hr2 : 14 * m ^ (m + 1) = (14 * m ^ m) * m := by
      rw [Nat.pow_succ]
      grind
    rw [hr2] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb (by omega)
  · have hm1 : 1 <= m := by omega
    exact nat_5_succ_pow_le_14_pow_small ⟨m, by omega⟩ hm1

/-- Exact geometric sum identity: `∑_{r < p} (p - 1)^r * p^(p - 1 - r) = p^p - (p - 1)^p`. -/
theorem geom_sum_pred_p (p : Nat) (hp : 1 <= p) :
    finSum (fun r => (p - 1) ^ r * p ^ (p - 1 - r)) p = p ^ p - (p - 1) ^ p := by
  have haux : ∀ k, k <= p →
      finSum (fun r => (p - 1) ^ r * p ^ (p - 1 - r)) k + (p - 1) ^ k * p ^ (p - k) = p ^ p := by
    intro k
    induction k with
    | zero => intro _; simp [finSum]
    | succ r ihr =>
      intro hr
      rw [finSum_succ]
      have hih := ihr (by omega)
      have hstep : (p - 1) ^ r * p ^ (p - 1 - r) + (p - 1) ^ (r + 1) * p ^ (p - (r + 1)) =
                   (p - 1) ^ r * p ^ (p - r) := by
        have he1 : p - 1 - r = p - (r + 1) := by omega
        have he2 : p - r = (p - (r + 1)) + 1 := by omega
        rw [he1, he2, Nat.pow_succ p, Nat.pow_succ (p - 1)]
        have hre : (p - 1) ^ r * p ^ (p - (r + 1)) + (p - 1) ^ r * (p - 1) * p ^ (p - (r + 1)) =
                   (p - 1) ^ r * p ^ (p - (r + 1)) * (1 + (p - 1)) := by grind
        rw [hre, (by omega : 1 + (p - 1) = p)]
        grind
      omega
  have hfull := haux p (Nat.le_refl p)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hfull
  omega

theorem degP_le_max (p : Nat) (hp : 1 <= p) : ∀ n a, degP p n a <= (p - 1) * n
  | 0, _ => by simp [degP]
  | n + 1, a => by
    simp only [degP]
    have ih := degP_le_max p hp n (a / p)
    have hlt : a % p < p := Nat.mod_lt a (by omega)
    rw [Nat.mul_succ]
    omega

theorem chernoff_gen_sum_p (p : Nat) (hp : 1 <= p) :
    ∀ n, finSum (fun a => (p - 1) ^ degP p n a * p ^ ((p - 1) * n - degP p n a)) (p ^ n) =
         (p ^ p - (p - 1) ^ p) ^ n
  | 0 => by simp [finSum, degP]
  | n + 1 => by
    have hpn : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpn, finSum_base_p_split p]
    have hbr : ∀ r, r < p →
        finSum (fun qa => (p - 1) ^ degP p (n + 1) (r + p * qa) *
          p ^ ((p - 1) * (n + 1) - degP p (n + 1) (r + p * qa))) (p ^ n) =
        ((p - 1) ^ r * p ^ (p - 1 - r)) *
          finSum (fun qa => (p - 1) ^ degP p n qa * p ^ ((p - 1) * n - degP p n qa)) (p ^ n) := by
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_congr (p ^ n)
      intro qa _
      simp only [degP]
      have hm : (r + p * qa) % p = r := by
        rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hd : (r + p * qa) / p = qa := by
        rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hm, hd, Nat.pow_add]
      have hle := degP_le_max p hp n qa
      have hexp : (p - 1) * (n + 1) - (r + degP p n qa) =
                  (p - 1 - r) + ((p - 1) * n - degP p n qa) := by
        rw [Nat.mul_succ]
        omega
      rw [hexp, Nat.pow_add]
      grind
    rw [finSum_congr p hbr, finSum_mul_right, geom_sum_pred_p p hp, chernoff_gen_sum_p p hp n,
        Nat.pow_succ, Nat.mul_comm]

/-- **MAIN THEOREM 2 (UNIVERSAL ALL-ODD-PRIME EXPONENTIAL ELLENBERG-GIJSWIJT 3-AP THEOREM)**:
    For EVERY odd prime `p >= 3` (`PrimeFieldSpec p`), EVERY dimension `n : Nat`, and EVERY
    3-AP-free set `A ⊆ F_p^n`:
      `98415 ^ n * (setCard (p ^ n) A) ^ 3 <= 27 * (96026 * p ^ 3) ^ n`
    (equivalently `|A| <= 3 * (0.991842... * p)^n`, proving uniform exponential savings `< p^n`
    for EVERY odd prime `p >= 3` simultaneously with zero real numbers and zero Mathlib). -/
theorem universal_ellenberg_gijswijt_exponential (p n : Nat) (hp : PrimeFieldSpec p)
    (A : Nat → Bool) (hfree : Is3APFreeP p n A) :
    98415 ^ n * (setCard (p ^ n) A) ^ 3 <= 27 * (96026 * p ^ 3) ^ n := by
  have hge3 := hp.ge3
  have htr := universal_ellenberg_gijswijt_multinomial p n hp A hfree
  let d := ((p - 1) * n) / 3
  have hcard_eq : lowDegCardP p n = finSum (fun a => if degP p n a <= d then 1 else 0) (p ^ n) := by
    unfold lowDegCardP lowDegListP
    have h := finSum_filter_eq (p ^ n) (fun a => decide (degP p n a <= d)) (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ q ihq => simp [finSum, ihq]
    rw [h1] at h
    rw [h]
    apply finSum_congr (p ^ n)
    intro a _
    by_cases hle : degP p n a <= d <;> simp [hle]
  have hch : lowDegCardP p n * ((p - 1) ^ d * p ^ ((p - 1) * n - d)) <= (p ^ p - (p - 1) ^ p) ^ n := by
    rw [hcard_eq, ← finSum_mul_right, ← chernoff_gen_sum_p p (by omega) n]
    apply finSum_mono (p ^ n)
    intro a _
    by_cases hle : degP p n a <= d
    · simp only [hle, ite_true, Nat.one_mul]
      let k := degP p n a
      have hd1 : d = k + (d - k) := by omega
      have hd2 : (p - 1) * n - k = (d - k) + ((p - 1) * n - d) := by omega
      have hpow := Nat.pow_le_pow_left (by omega : p - 1 <= p) (d - k)
      conv => lhs; arg 1; rw [hd1, Nat.pow_add]
      conv => rhs; arg 2; rw [hd2, Nat.pow_add]
      have hr1 : (p - 1) ^ k * (p - 1) ^ (d - k) * p ^ ((p - 1) * n - d) =
                 (p - 1) ^ k * p ^ ((p - 1) * n - d) * (p - 1) ^ (d - k) := by grind
      have hr2 : (p - 1) ^ k * (p ^ (d - k) * p ^ ((p - 1) * n - d)) =
                 (p - 1) ^ k * p ^ ((p - 1) * n - d) * p ^ (d - k) := by grind
      rw [hr1, hr2]
      exact Nat.mul_le_mul_left _ hpow
    · simp [hle]
  have hcube := Nat.pow_le_pow_left hch 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
  have hrem_le : ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) ^ n <=
                 (p - 1) ^ (d * 3) * p ^ (((p - 1) * n - d) * 3) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    let rem := (p - 1) * n - d * 3
    have he1 : (p - 1) * n = d * 3 + rem := by omega
    have he2 : ((p - 1) * n - d) * 3 = rem + 2 * (p - 1) * n := by
      have hassoc : 2 * (p - 1) * n = 2 * ((p - 1) * n) := Nat.mul_assoc 2 (p - 1) n
      omega
    have hpow := Nat.pow_le_pow_left (by omega : p - 1 <= p) rem
    rw [he2, he1, Nat.pow_add, Nat.pow_add]
    have hr1 : (p - 1) ^ (d * 3) * (p - 1) ^ rem * p ^ (2 * (p - 1) * n) =
               (p - 1) ^ (d * 3) * p ^ (2 * (p - 1) * n) * (p - 1) ^ rem := by grind
    have hr2 : (p - 1) ^ (d * 3) * (p ^ rem * p ^ (2 * (p - 1) * n)) =
               (p - 1) ^ (d * 3) * p ^ (2 * (p - 1) * n) * p ^ rem := by grind
    rw [hr1, hr2]
    exact Nat.mul_le_mul_left _ hpow
  have hbase_step : 98415 * (p ^ p - (p - 1) ^ p) ^ 3 <=
                    96026 * p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by
    have hA := nat_27_pred_pow_ge_8_pow p hge3
    have hB := nat_5_p_pow_le_14_pred_pow p (by omega)
    have hdiff : 27 * (p ^ p - (p - 1) ^ p) <= 19 * p ^ p := by
      have hle_pp : (p - 1) ^ p <= p ^ p := Nat.pow_le_pow_left (by omega) p
      have hsub : 27 * (p ^ p - (p - 1) ^ p) + 27 * (p - 1) ^ p = 27 * p ^ p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_pp]
      omega
    have hdiff3 := Nat.pow_le_pow_left hdiff 3
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hdiff3
    have hm5 := Nat.mul_le_mul_left 5 hdiff3
    have h98415 : 5 * (27 ^ 3 * (p ^ p - (p - 1) ^ p) ^ 3) =
                  98415 * (p ^ p - (p - 1) ^ p) ^ 3 := by grind
    have hsplit_p : 5 * (19 ^ 3 * p ^ (p * 3)) =
                    6859 * p ^ 3 * p ^ (2 * (p - 1)) * (5 * p ^ (p - 1)) := by
      have hexp : p * 3 = 3 + 2 * (p - 1) + (p - 1) := by omega
      have h19 : 19 ^ 3 = 6859 := by decide
      rw [h19, hexp, Nat.pow_add, Nat.pow_add]
      grind
    rw [h98415, hsplit_p] at hm5
    have hplug := Nat.mul_le_mul_left (6859 * p ^ 3 * p ^ (2 * (p - 1))) hB
    have h96026 : 6859 * p ^ 3 * p ^ (2 * (p - 1)) * (14 * (p - 1) ^ (p - 1)) =
                  96026 * p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by grind
    rw [h96026] at hplug
    exact Nat.le_trans hm5 hplug
  let B_base := (p - 1) ^ (p - 1) * p ^ (2 * (p - 1))
  have hB_pos : 0 < B_base ^ n :=
    Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hbase_n := Nat.pow_le_pow_left hbase_step n
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 3 n] at hbase_n
  have hm3 : B_base ^ n * (lowDegCardP p n) ^ 3 <= (p ^ p - (p - 1) ^ p) ^ (n * 3) := by
    have h1 := Nat.mul_le_mul_left ((lowDegCardP p n) ^ 3) hrem_le
    rw [Nat.mul_comm ((lowDegCardP p n) ^ 3)] at h1
    exact Nat.le_trans h1 hcube
  have hchain : B_base ^ n * (98415 ^ n * (lowDegCardP p n) ^ 3) <= B_base ^ n * (96026 * p ^ 3) ^ n := by
    have h1 := Nat.mul_le_mul_left (98415 ^ n) hm3
    have hre1 : 98415 ^ n * (B_base ^ n * (lowDegCardP p n) ^ 3) =
                B_base ^ n * (98415 ^ n * (lowDegCardP p n) ^ 3) := by grind
    have hre2 : (96026 * p ^ 3) ^ n * B_base ^ n = B_base ^ n * (96026 * p ^ 3) ^ n := Nat.mul_comm _ _
    rw [hre1] at h1
    rw [hre2] at hbase_n
    exact Nat.le_trans h1 hbase_n
  have hm_final := Nat.le_of_mul_le_mul_left hchain hB_pos
  have hA3 : (setCard (p ^ n) A) ^ 3 <= 27 * (lowDegCardP p n) ^ 3 := by
    have h1 := Nat.pow_le_pow_left htr 3
    rw [Nat.mul_pow] at h1
    exact h1
  calc
    98415 ^ n * (setCard (p ^ n) A) ^ 3
        <= 98415 ^ n * (27 * (lowDegCardP p n) ^ 3) := Nat.mul_le_mul_left _ hA3
    _   = 27 * (98415 ^ n * (lowDegCardP p n) ^ 3) := by grind
    _   <= 27 * (96026 * p ^ 3) ^ n := Nat.mul_le_mul_left 27 hm_final

/-- Strict exponential savings sanity check: `96026 < 98415`, so `(96026/98415)^(1/3) < 1`. -/
theorem universal_ellenberg_gijswijt_base_lt_one : 96026 < 98415 := by decide

/-! ### Part 5: Concrete `PrimeFieldSpec` Instances for `p = 3, 5, 7, 11, 13` & Nonvacuity -/

def invModSearch (p a : Nat) : Nat :=
  match (List.range p).find? (fun b => (a * b) % p == 1) with
  | some b => b
  | none => 0

def mkPrimeField (p : Nat) (h3 : 3 <= p)
    (hinv : ∀ a : Fin p, a.val ≠ 0 → (a.val * invModSearch p a.val) % p = 1)
    (hnz : ∀ a b : Fin p, a.val ≠ 0 → b.val ≠ 0 → (a.val * b.val) % p ≠ 0)
    (hferm : ∀ x : Fin p, x.val ≠ 0 → (x.val ^ (p - 1)) % p = 1) : PrimeFieldSpec p where
  ge3 := h3
  inv := fun a => invModSearch p (a % p)
  mul_inv := fun a ha => by
    calc (a * invModSearch p (a % p)) % p
        = (a % p * (invModSearch p (a % p) % p)) % p := Nat.mul_mod _ _ p
      _ = ((a % p) % p * (invModSearch p (a % p) % p)) % p := by rw [Nat.mod_mod]
      _ = (a % p * invModSearch p (a % p)) % p := (Nat.mul_mod _ _ p).symm
      _ = 1 := hinv ⟨a % p, Nat.mod_lt a (by omega)⟩ ha
  mul_nz := fun a b ha hb => by
    rw [Nat.mul_mod]
    exact hnz ⟨a % p, Nat.mod_lt a (by omega)⟩ ⟨b % p, Nat.mod_lt b (by omega)⟩ ha hb
  fermat := fun x hx => by
    have hpow : ∀ k, x ^ k % p = (x % p) ^ k % p := by
      intro k
      induction k with
      | zero => rfl
      | succ q ihq =>
        calc x ^ (q + 1) % p
            = (x ^ q * x) % p := by rw [Nat.pow_succ]
          _ = (x ^ q % p * (x % p)) % p := Nat.mul_mod _ _ p
          _ = ((x % p) ^ q % p * (x % p % p)) % p := by rw [ihq, Nat.mod_mod]
          _ = ((x % p) ^ q * (x % p)) % p := (Nat.mul_mod _ _ p).symm
          _ = (x % p) ^ (q + 1) % p := by rw [Nat.pow_succ]
    rw [hpow]
    exact hferm ⟨x % p, Nat.mod_lt x (by omega)⟩ hx

def primeField3  : PrimeFieldSpec 3  := mkPrimeField 3  (by decide) (by decide) (by decide) (by decide)
def primeField5  : PrimeFieldSpec 5  := mkPrimeField 5  (by decide) (by decide) (by decide) (by decide)
def primeField7  : PrimeFieldSpec 7  := mkPrimeField 7  (by decide) (by decide) (by decide) (by decide)
def primeField11 : PrimeFieldSpec 11 := mkPrimeField 11 (by decide) (by decide) (by decide) (by decide)
def primeField13 : PrimeFieldSpec 13 := mkPrimeField 13 (by decide) (by decide) (by decide) (by decide)

theorem cor_F11_exponential_3ap (n : Nat) (A : Nat → Bool) (hfree : Is3APFreeP 11 n A) :
    98415 ^ n * (setCard (11 ^ n) A) ^ 3 <= 27 * (96026 * 11 ^ 3) ^ n :=
  universal_ellenberg_gijswijt_exponential 11 n primeField11 A hfree

theorem cor_F13_exponential_3ap (n : Nat) (A : Nat → Bool) (hfree : Is3APFreeP 13 n A) :
    98415 ^ n * (setCard (13 ^ n) A) ^ 3 <= 27 * (96026 * 13 ^ 3) ^ n :=
  universal_ellenberg_gijswijt_exponential 13 n primeField13 A hfree

/-- Base-`p` binary-cube indicator `{0, 1}^n ⊆ F_p^n`. -/
def isBinaryCubeP (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => decide (x % p < 2) && isBinaryCubeP p n (x / p)

/-- Nonvacuity witness: for every `p >= 3` and every `n : Nat`, the binary cube
    `{0, 1}^n ⊆ F_p^n` is 3-AP-free and has cardinality exactly `2 ^ n`. -/
theorem nonvacuity_3ap_free_binary_cube_p (p : Nat) (hp : 3 <= p) :
    ∀ n, Is3APFreeP p n (isBinaryCubeP p n) ∧ setCard (p ^ n) (isBinaryCubeP p n) = 2 ^ n
  | 0 => by
    constructor
    · intro x y z hx hy hz _ _ _ _
      simp only [Nat.pow_zero] at hx hy hz
      omega
    · simp [setCard, finSum, isBinaryCubeP]
  | n + 1 => by
    have ih := nonvacuity_3ap_free_binary_cube_p p hp n
    constructor
    · intro x y z hx hy hz hAx hAy hAz hap
      simp only [isBinaryCubeP, Bool.and_eq_true, decide_eq_true_eq] at hAx hAy hAz
      simp only [fpAP3] at hap
      have hlow : (x % p + (p - 2) * (y % p) + z % p) % p = 0 := by omega
      have hhi : fpAP3 p n (x / p) (y / p) (z / p) = 0 := by
        have hp_mul : p * fpAP3 p n (x / p) (y / p) (z / p) = 0 := by omega
        rcases Nat.mul_eq_zero.mp hp_mul with h0 | h0
        · omega
        · exact h0
      have hdiv_lt : ∀ u, u < p ^ (n + 1) → u / p < p ^ n := by
        intro u hu
        rw [Nat.pow_succ, Nat.mul_comm] at hu
        exact Nat.div_lt_of_lt_mul hu
      have hdiv_eq := ih.1 (x / p) (y / p) (z / p) (hdiv_lt x hx) (hdiv_lt y hy) (hdiv_lt z hz)
        hAx.2 hAy.2 hAz.2 hhi
      have hmod_eq : x % p = y % p ∧ y % p = z % p := by
        have hx2 := hAx.1
        have hy2 := hAy.1
        have hz2 := hAz.1
        by_cases hy0 : y % p = 0
        · rw [hy0, Nat.mul_zero, Nat.add_zero] at hlow
          have hlt : x % p + z % p < p := by omega
          rw [Nat.mod_eq_of_lt hlt] at hlow
          omega
        · have hy1 : y % p = 1 := by omega
          rw [hy1, Nat.mul_one] at hlow
          by_cases hsum2 : x % p + z % p = 2
          · omega
          · have hlt : x % p + (p - 2) + z % p < p := by omega
            rw [Nat.mod_eq_of_lt hlt] at hlow
            omega
      have hrx := Nat.div_add_mod x p
      have hry := Nat.div_add_mod y p
      have hrz := Nat.div_add_mod z p
      exact ⟨by rw [← hrx, ← hry, hdiv_eq.1, hmod_eq.1], by rw [← hry, ← hrz, hdiv_eq.2, hmod_eq.2]⟩
    · unfold setCard
      have hpn : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpn, finSum_base_p_split p]
      have hr_fn : ∀ r, r < p →
          finSum (fun q => if isBinaryCubeP p (n + 1) (r + p * q) then 1 else 0) (p ^ n) =
          if r < 2 then setCard (p ^ n) (isBinaryCubeP p n) else 0 := by
        intro r hr
        have hm : ∀ q, (r + p * q) % p = r := fun q => by
          rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        have hd : ∀ q, (r + p * q) / p = q := fun q => by
          rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
        by_cases hr2 : r < 2
        · simp only [hr2, ite_true]
          unfold setCard
          apply finSum_congr (p ^ n)
          intro q _
          simp only [isBinaryCubeP, hm q, hd q, hr2, decide_true, Bool.true_and]
        · simp only [hr2, ite_false]
          calc finSum (fun q => if isBinaryCubeP p (n + 1) (r + p * q) then 1 else 0) (p ^ n)
              = finSum (fun _ => 0) (p ^ n) := finSum_congr (p ^ n) (fun q _ => by
                  simp [isBinaryCubeP, hm q, hr2])
            _ = 0 := finSum_zero (p ^ n)
      rw [finSum_congr p hr_fn, ih.2]
      have hsplit2 : finSum (fun r => if r < 2 then 2 ^ n else 0) p =
                     2 ^ n + 2 ^ n := by
        have hstep : ∀ m, 2 <= m → finSum (fun r => if r < 2 then 2 ^ n else 0) m = 2 ^ n + 2 ^ n := by
          intro m
          induction m with
          | zero => intro h; omega
          | succ q ihq =>
            intro hq
            by_cases hq2 : q = 1
            · subst hq2
              simp [finSum]
            · rw [finSum_succ, ihq (by omega)]
              have hnot : ¬ (q < 2) := by omega
              simp [hnot]
        exact hstep p (by omega)
      rw [hsplit2, Nat.pow_succ]
      omega

end Erdos142.UniversalEllenbergGijswijt
