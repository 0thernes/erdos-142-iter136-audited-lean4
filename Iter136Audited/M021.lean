set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M021
  ===================================================================
  Original draft filename: `F3_EllenbergGijswijt_CapSet.lean`
  Namespace:               `Erdos142.EllenbergGijswijt`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of the Ellenberg–Gijswijt (2017) cap-set upper bound in
    `F_3^n` via Tao's (2016) slice-rank method:
      1. Constructive homogeneous linear system solver over `F_3`
         (`f3_homog_exists_nonzero`) and greedy maximum-support kernel
         extraction (`f3_kernel_large_support`: `M <= r + suppCard M c`).
      2. Tao's diagonal 3-tensor slice-rank lower bound over `F_3`
         (`diagonal_tensor_slice_rank_lb`: `M <= r1 + r2 + r3`), with
         tightness/nonvacuity check (`nonvacuity_diagonal_tensor_slice_rank_lb`).
      3. Exact base-3 polynomial expansion of the `F_3^n` 3-AP indicator
         `delta_0(x + y + z)` (`prod_indicator_eq_monom_sum`) and degree
         vanishing (`coeffN_eq_zero_of_deg_gt`).
      4. Exact Ellenberg–Gijswijt trinomial cap-set bound for every `n : Nat`
         and every cap set `A ⊆ F_3^n` (`ellenberg_gijswijt_trinomial_bound`:
         `|A| <= 3 * trinomialLowCard n`).
      5. Exact generating-function and rational Chernoff tail bound
         (`chernoff_gen_sum`, `trinomialLowCard_chernoff`) yielding the
         explicit exponential upper bound
         `ellenberg_gijswijt_exponential_bound`:
           `5625 ^ n * |A| ^ 3 <= 27 * 117649 ^ n`,
         together with `ellenberg_gijswijt_base_lt_three` (`117649 < 5625 * 27`,
         confirming `(117649 / 5625)^(1/3) < 3`) and `nonvacuity_capSet_binary_cube`
         exhibiting the `2^n`-element cap set `{0, 1}^n ⊆ F_3^n` for all `n`.
  - What is NOT proved: this is the finite-field cap-set theorem in `F_3^n`
    (a formalized known theorem, Ellenberg–Gijswijt 2017 / Tao 2016), not an
    integer `r_k(N)` theorem or any resolution of Erdős Problem #142.
  - Forensic audit result: zero mathematical defects were found in any of the
    29 original theorem statements; all 29 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 tactic/elaboration drift (e.g., `simp only [finSum]`
    over-unfolding in `finSum_swap`/`finSum_skip_split`, single-line
    `by omega; simp` scoping, `subst` direction on `i = r`, nonlinear
    `a * a % 3 = 1` passed to `omega`, `simp` rewriting `List.getD` to
    `List.getElem?`, and implicit metavariables in `finSum_mod3_congr`).
-/

namespace Erdos142.EllenbergGijswijt

/-! ### Part 1: Finite Sums over `Nat` & Modular Arithmetic mod 3 -/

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
    rw [finSum_swap F m k, finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) k]

theorem finSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → finSum f k <= finSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [finSum]
    exact Nat.add_le_add (finSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSum_mod3_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 3 = g i % 3) → finSum f k % 3 = finSum g k % 3
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [Nat.add_mod, finSum_mod3_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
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
                simp [hne])
          _ = 0 := finSum_zero M
      simp [hz]
    · simp [heq, finSum_indicator g x0 M (by omega)]

/-- Remove index `p` from `{0..M}`: maps `j < M` into `{0..M} \ {p}`. -/
def skipIdx (p j : Nat) : Nat := if j < p then j else j + 1

theorem skipIdx_lt (p M j : Nat) (hj : j < M) : skipIdx p j < M + 1 := by
  unfold skipIdx
  split <;> omega

theorem skipIdx_ne (p j : Nat) : skipIdx p j ≠ p := by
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
      have hc : ∀ j, j < M + 1 → g (skipIdx (M + 1) j) = g j := by
        intro j hj
        unfold skipIdx
        simp [hj]
      rw [finSum_congr (M + 1) hc, Nat.add_comm]
    · have hp_lt : p < M + 1 := by omega
      change finSum g (M + 1) + g (M + 1) =
        g p + (finSum (fun j => g (skipIdx p j)) M + g (skipIdx p M))
      rw [finSum_skip_split g p M hp_lt]
      have hlast : skipIdx p M = M + 1 := by
        unfold skipIdx
        have hnot : ¬ (M < p) := by omega
        simp [hnot]
      rw [hlast]
      omega

private theorem range_filter_getD_inj (M : Nat) (P : Nat → Bool) :
    let L := (List.range M).filter P
    ∀ a b, a < L.length → b < L.length → L.getD a 0 = L.getD b 0 → a = b := by
  dsimp only
  have hstrict : ∀ (l : List Nat), l.Pairwise (· < ·) →
      ∀ a b, a < l.length → b < l.length → l.getD a 0 = l.getD b 0 → a = b := by
    intro l hp
    induction hp with
    | nil =>
      intro a _ ha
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
          have hlt := hhd (tl.getD b' 0) (by rw [hget]; exact List.getElem_mem hb')
          omega
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
          have ha' : a' < tl.length := by simp at ha; omega
          have hget : tl.getD a' 0 = tl[a'] := by simp [List.getD_eq_getElem?_getD, ha']
          have hlt := hhd (tl.getD a' 0) (by rw [hget]; exact List.getElem_mem ha')
          omega
        | succ b' =>
          simp only [List.getD_cons_succ] at heq
          have ha' : a' < tl.length := by simp at ha; omega
          have hb' : b' < tl.length := by simp at hb; omega
          have hsub := ihp a' b' ha' hb' heq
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
  exact hstrict ((List.range M).filter P) (hr_pw.filter _)

/-! ### Part 2: Constructive `F_3` Homogeneous Linear Solver & Greedy Large-Support Kernel -/

/-- Check if a vector `row` has a nonzero entry mod 3 below `k`. -/
def findNonzeroMod3 (row : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if row k % 3 != 0 then some k else findNonzeroMod3 row k

theorem findNonzeroMod3_some (row : Nat → Nat) :
    ∀ k p, findNonzeroMod3 row k = some p → p < k ∧ row p % 3 ≠ 0
  | 0, _, h => by simp [findNonzeroMod3] at h
  | k + 1, p, h => by
    simp only [findNonzeroMod3] at h
    by_cases hz : row k % 3 = 0
    · have hb : (row k % 3 != 0) = false := by simp [hz]
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have ih := findNonzeroMod3_some row k p h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    · have hb : (row k % 3 != 0) = true := by simp [hz]
      rw [hb] at h
      simp only [ite_true, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self k, hz⟩

theorem findNonzeroMod3_none (row : Nat → Nat) :
    ∀ k, findNonzeroMod3 row k = none → ∀ j, j < k → row j % 3 = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [findNonzeroMod3] at h
    by_cases hz : row k % 3 = 0
    · have hb : (row k % 3 != 0) = false := by simp [hz]
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      by_cases heq : j = k
      · subst heq
        exact hz
      · exact findNonzeroMod3_none row k h j (by omega)
    · have hb : (row k % 3 != 0) = true := by simp [hz]
      rw [hb] at h
      simp at h

/-- **CONSTRUCTIVE `F_3` HOMOGENEOUS LINEAR SYSTEM SOLVER**:
    For ANY `r` equations in `M` variables (`r < M`) over `F_3`, there exists a vector `c : Nat → Nat`
    orthogonal to all `r` rows mod 3 with at least one nonzero coordinate `j0 < M` (`c j0 % 3 ≠ 0`). -/
theorem f3_homog_exists_nonzero :
    ∀ r M (rows : Nat → Nat → Nat), r < M →
      ∃ c : Nat → Nat,
        (∃ j0, j0 < M ∧ c j0 % 3 ≠ 0) ∧
        (∀ i, i < r → finSum (fun j => rows i j * c j) M % 3 = 0)
  | 0, M, _, hM => by
    refine ⟨fun j => if j = 0 then 1 else 0, ⟨0, hM, by simp⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r + 1, M, rows, hlt => by
    match hfind : findNonzeroMod3 (rows r) M with
    | none =>
      have hzero_r := findNonzeroMod3_none (rows r) M hfind
      match f3_homog_exists_nonzero r M rows (by omega) with
      | ⟨c, hnz, horth⟩ =>
        refine ⟨c, hnz, ?_⟩
        intro i hi
        by_cases heq : i = r
        · rw [heq]
          have hz : finSum (fun j => rows r j * c j) M % 3 = finSum (fun _ => 0) M % 3 :=
            finSum_mod3_congr M (fun j hj => by
              rw [Nat.mul_mod, hzero_r j hj]
              simp)
          rw [hz, finSum_zero]
        · exact horth i (by omega)
    | some p =>
      have hp := findNonzeroMod3_some (rows r) M p hfind
      let M' := M - 1
      have hM_eq : M = M' + 1 := by omega
      have hp_lt : p < M' + 1 := by omega
      let a := rows r p % 3
      have ha_cases : a = 1 ∨ a = 2 := by
        have hlt3 : a < 3 := Nat.mod_lt _ (by omega)
        have hnz_a : a ≠ 0 := hp.2
        omega
      have ha_sq : (a * a) % 3 = 1 := by
        cases ha_cases with
        | inl h1 => simp [h1]
        | inr h2 => simp [h2]
      let redRows : Nat → Nat → Nat := fun i j =>
        (rows i (skipIdx p j) + rows i p * (2 * a) * rows r (skipIdx p j)) % 3
      match f3_homog_exists_nonzero r M' redRows (by omega) with
      | ⟨c_sub, ⟨j0, hj0_lt, hj0_nz⟩, horth_sub⟩ =>
        let cp := (2 * a * finSum (fun j => rows r (skipIdx p j) * c_sub j) M') % 3
        let c : Nat → Nat := fun x =>
          if x = p then cp
          else if x < p then c_sub x
          else c_sub (x - 1)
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
          change (rows r p * ((2 * a * S) % 3) + S) % 3 = 0
          have ha_mod : a % 3 = a := Nat.mod_mod _ _
          have hmod1 : (rows r p * ((2 * a * S) % 3) + S) % 3 = (a * (2 * a * S) + S) % 3 := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
                Nat.add_mod (a * (2 * a * S)) S, Nat.mul_mod a (2 * a * S), ha_mod]
          rw [hmod1]
          have hre : a * (2 * a * S) + S = (2 * (a * a) + 1) * S := by grind
          rw [hre, Nat.mul_mod]
          have h30 : (2 * (a * a) + 1) % 3 = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, ha_sq]
          rw [h30]
          simp
        · have hih := horth_sub i (by omega)
          have hred_eq :
              (rows i p * cp + finSum (fun j => rows i (skipIdx p j) * c_sub j) M') % 3 =
              finSum (fun j => redRows i j * c_sub j) M' % 3 := by
            have hcp_exp : (rows i p * cp) % 3 =
                finSum (fun j => rows i p * (2 * a) * rows r (skipIdx p j) * c_sub j) M' % 3 := by
              dsimp only [cp]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← finSum_mul_left]
              apply finSum_mod3_congr M'
              intro j _
              have hre : rows i p * (2 * a) * (rows r (skipIdx p j) * c_sub j) =
                  rows i p * (2 * a) * rows r (skipIdx p j) * c_sub j := by grind
              rw [hre]
            rw [Nat.add_mod, hcp_exp, ← Nat.add_mod, ← finSum_add]
            apply finSum_mod3_congr M'
            intro j _
            dsimp only [redRows]
            rw [Nat.mul_mod ((rows i (skipIdx p j) + rows i p * (2 * a) * rows r (skipIdx p j)) % 3),
                Nat.mod_mod, ← Nat.mul_mod]
            have hre : rows i p * (2 * a) * rows r (skipIdx p j) * c_sub j +
                rows i (skipIdx p j) * c_sub j =
                (rows i (skipIdx p j) + rows i p * (2 * a) * rows r (skipIdx p j)) * c_sub j := by grind
            rw [hre]
          rw [hred_eq, hih]

/-- Support size `#{j < M : c j % 3 ≠ 0}` over `F_3`. -/
def suppCard (M : Nat) (c : Nat → Nat) : Nat :=
  finSum (fun j => if c j % 3 != 0 then 1 else 0) M

/-- **GREEDY MAX-SUPPORT KERNEL EXTRACTION OVER `F_3`**:
    For ANY `r` linear equations in `M` variables over `F_3`, there exists a kernel vector `c`
    with `M <= r + suppCard M c` (i.e. support size `>= M - r`)! -/
theorem f3_kernel_large_support (M r : Nat) (rows : Nat → Nat → Nat) :
    ∃ c : Nat → Nat,
      M <= r + suppCard M c ∧
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % 3 = 0) := by
  have haux : ∀ k (c : Nat → Nat),
      M - suppCard M c <= k →
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % 3 = 0) →
      ∃ c' : Nat → Nat,
        M <= r + suppCard M c' ∧
        (∀ i, i < r → finSum (fun j => rows i j * c' j) M % 3 = 0) := by
    intro k
    induction k with
    | zero =>
      intro c hle horth
      exact ⟨c, by omega, horth⟩
    | succ k ih =>
      intro c hle horth
      by_cases hdone : M <= r + suppCard M c
      · exact ⟨c, hdone, horth⟩
      · let zeros := (List.range M).filter (fun j => c j % 3 == 0)
        have hlen_zeros : zeros.length + suppCard M c = M := by
          have hgen : ∀ m, ((List.range m).filter (fun j => c j % 3 == 0)).length +
                           finSum (fun j => if c j % 3 != 0 then 1 else 0) m = m := by
            intro m
            induction m with
            | zero => simp [finSum]
            | succ q ihq =>
              rw [List.range_succ, List.filter_append, List.length_append]
              simp only [List.filter_cons, List.filter_nil, finSum]
              by_cases hz : c q % 3 = 0
              · have h1 : (c q % 3 == 0) = true := by simp [hz]
                have h2 : (c q % 3 != 0) = false := by simp [hz]
                rw [h1, h2]
                simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
                omega
              · have h1 : (c q % 3 == 0) = false := by simp [hz]
                have h2 : (c q % 3 != 0) = true := by simp [hz]
                rw [h1, h2]
                simp only [Bool.false_eq_true, ite_false, ite_true, List.length_nil]
                omega
          exact hgen M
        have hr_lt_z : r < zeros.length := by omega
        let subRows : Nat → Nat → Nat := fun i idx => rows i (zeros.getD idx 0)
        match f3_homog_exists_nonzero r zeros.length subRows hr_lt_z with
        | ⟨d_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hd_orth⟩ =>
          let d : Nat → Nat := fun x =>
            finSum (fun idx => if zeros.getD idx 0 = x then d_sub idx else 0) zeros.length
          have hnodup : ∀ a b, a < zeros.length → b < zeros.length →
              zeros.getD a 0 = zeros.getD b 0 → a = b :=
            range_filter_getD_inj M (fun j => c j % 3 == 0)
          have hmem_z : ∀ idx, idx < zeros.length →
              zeros.getD idx 0 < M ∧ c (zeros.getD idx 0) % 3 = 0 := by
            intro idx hidx
            have hget : zeros.getD idx 0 = zeros[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget]
            have hmem := List.getElem_mem hidx
            simp only [zeros, List.mem_filter, List.mem_range, beq_iff_eq] at hmem
            exact hmem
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
          have hd_off_z : ∀ x, c x % 3 ≠ 0 → d x = 0 := by
            intro x hnz
            dsimp only [d]
            have hc : ∀ idx, idx < zeros.length →
                (if zeros.getD idx 0 = x then d_sub idx else 0) = 0 := by
              intro idx hidx
              have hne : zeros.getD idx 0 ≠ x := by
                intro heq
                rw [← heq] at hnz
                exact hnz (hmem_z idx hidx).2
              simp only [hne, ite_false]
            rw [finSum_congr zeros.length hc, finSum_zero]
          let c_next : Nat → Nat := fun x => (c x + d x) % 3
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
            have hlt_x := (hmem_z idx hidx).1
            have hc : ∀ x, x < M →
                (if zeros.getD idx 0 = x then rows i x * d_sub idx else 0) =
                (if x = zeros.getD idx 0 then rows i x * d_sub idx else 0) := by
              intro x _
              by_cases heq : x = zeros.getD idx 0
              · subst heq
                simp only [ite_true]
              · have hne : zeros.getD idx 0 ≠ x := fun h => heq h.symm
                simp only [hne, heq, ite_false]
            rw [finSum_congr M hc,
                finSum_indicator (fun x => rows i x * d_sub idx) (zeros.getD idx 0) M hlt_x]
          have hnext_orth : ∀ i, i < r → finSum (fun x => rows i x * c_next x) M % 3 = 0 := by
            intro i hi
            have h1 : finSum (fun x => rows i x * c_next x) M % 3 =
                      (finSum (fun x => rows i x * c x) M + finSum (fun x => rows i x * d x) M) % 3 := by
              rw [← finSum_add]
              apply finSum_mod3_congr M
              intro x _
              dsimp only [c_next]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
            rw [h1, hd_sum_eq i hi, Nat.add_mod, horth i hi, hd_orth i hi]
          have hsupp_gt : suppCard M c < suppCard M c_next := by
            unfold suppCard
            let x_new := zeros.getD idx0 0
            have hx_new_lt : x_new < M := (hmem_z idx0 hidx0_lt).1
            have hx_new_old : c x_new % 3 = 0 := (hmem_z idx0 hidx0_lt).2
            have hx_new_d : d x_new % 3 ≠ 0 := by
              rw [hd_at_z idx0 hidx0_lt]
              exact hidx0_nz
            have hx_new_next : c_next x_new % 3 ≠ 0 := by
              dsimp only [c_next]
              rw [Nat.mod_mod, Nat.add_mod, hx_new_old, Nat.zero_add, Nat.mod_mod]
              exact hx_new_d
            have hpt_le : ∀ x, x < M →
                (if c x % 3 != 0 then 1 else 0) <= (if c_next x % 3 != 0 then 1 else 0) := by
              intro x _
              by_cases hcx : c x % 3 = 0
              · have hb : (c x % 3 != 0) = false := by simp [hcx]
                rw [hb]
                simp
              · have hd0 : d x = 0 := hd_off_z x hcx
                have hcn : c_next x % 3 ≠ 0 := by
                  dsimp only [c_next]
                  rw [hd0, Nat.add_zero, Nat.mod_mod]
                  exact hcx
                have hb1 : (c x % 3 != 0) = true := by simp [hcx]
                have hb2 : (c_next x % 3 != 0) = true := by simp [hcn]
                rw [hb1, hb2]
                simp
            let M' := M - 1
            have hM_eq : M = M' + 1 := by omega
            rw [hM_eq, finSum_skip_split _ x_new M' (by omega), finSum_skip_split _ x_new M' (by omega)]
            have hsub_le : finSum (fun j => if c (skipIdx x_new j) % 3 != 0 then 1 else 0) M' <=
                           finSum (fun j => if c_next (skipIdx x_new j) % 3 != 0 then 1 else 0) M' :=
              finSum_mono M' (fun j hj => hpt_le (skipIdx x_new j) (by rw [hM_eq]; exact skipIdx_lt x_new M' j hj))
            have hb_old : (c x_new % 3 != 0) = false := by simp [hx_new_old]
            have hb_new : (c_next x_new % 3 != 0) = true := by simp [hx_new_next]
            rw [hb_old, hb_new]
            simp only [Bool.false_eq_true, ite_false, ite_true]
            omega
          exact ih c_next (by omega) hnext_orth
  exact haux M (fun _ => 0) (by omega) (fun i _ => by
    have hz : finSum (fun j => rows i j * 0) M = 0 := by
      calc finSum (fun j => rows i j * 0) M
          = finSum (fun _ => 0) M := finSum_congr M (fun j _ => Nat.mul_zero _)
        _ = 0 := finSum_zero M
    rw [hz])

/-! ### Part 3: Tao's Diagonal 3-Tensor Slice-Rank Lower Bound (`M <= r1 + r2 + r3`) -/

/-- **TAO'S DIAGONAL 3-TENSOR SLICE-RANK THEOREM OVER `F_3`**:
    If `T(x, y, z) ≡ δ_{x=y=z} (mod 3)` on `{0..M-1}^3` is written as a sum of `r1 + r2 + r3`
    slice-rank-1 tensors, then `M <= r1 + r2 + r3`! -/
theorem diagonal_tensor_slice_rank_lb (M r1 r2 r3 : Nat)
    (T : Nat → Nat → Nat → Nat)
    (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
    (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
    (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat)
    (hdiag : ∀ x y z, x < M → y < M → z < M → T x y z % 3 = if x = y ∧ y = z then 1 else 0)
    (hdecomp : ∀ x y z, x < M → y < M → z < M →
      T x y z % 3 = (finSum (fun i => f1 i x * g1 i y z) r1 +
                     finSum (fun j => f2 j y * g2 j x z) r2 +
                     finSum (fun k => f3 k z * g3 k x y) r3) % 3) :
    M <= r1 + r2 + r3 := by
  by_cases hle : M <= r1 + r2 + r3
  · exact hle
  · exfalso
    match f3_kernel_large_support M r1 f1 with
    | ⟨c, hsupp_lb, hc_orth⟩ =>
      let S := (List.range M).filter (fun y => c y % 3 != 0)
      have hS_len : S.length = suppCard M c := by
        dsimp only [S]
        unfold suppCard
        have hgen : ∀ m, ((List.range m).filter (fun y => c y % 3 != 0)).length =
                         finSum (fun y => if c y % 3 != 0 then 1 else 0) m := by
          intro m
          induction m with
          | zero => simp [finSum]
          | succ q ihq =>
            rw [List.range_succ, List.filter_append, List.length_append]
            simp only [List.filter_cons, List.filter_nil, finSum]
            cases h : (c q % 3 != 0)
            · simp [ihq]
            · simp [ihq]
        exact hgen M
      have hr23_lt : r2 + r3 < S.length := by omega
      let leftRows : Nat → Nat → Nat := fun idx_r idx_s =>
        let y := S.getD idx_s 0
        if idx_r < r2 then f2 idx_r y
        else finSum (fun x => c x * g3 (idx_r - r2) x y) M
      match f3_homog_exists_nonzero (r2 + r3) S.length leftRows hr23_lt with
      | ⟨v_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hv_orth⟩ =>
        let z0 := S.getD idx0 0
        have hS_mem : ∀ idx, idx < S.length → S.getD idx 0 < M ∧ c (S.getD idx 0) % 3 ≠ 0 := by
          intro idx hidx
          have hget : S.getD idx 0 = S[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget]
          have hm := List.getElem_mem hidx
          simp only [S, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hm
          exact hm
        have hS_nodup : ∀ a b, a < S.length → b < S.length → S.getD a 0 = S.getD b 0 → a = b :=
          range_filter_getD_inj M (fun y => c y % 3 != 0)
        have hz0_lt : z0 < M := (hS_mem idx0 hidx0_lt).1
        have hz0_c : c z0 % 3 ≠ 0 := (hS_mem idx0 hidx0_lt).2
        have hway1 :
            finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 3 =
            (v_sub idx0 * c z0) % 3 := by
          have hinner : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 3 =
              (if idx = idx0 then v_sub idx * c z0 else 0) % 3 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            have hT_mod : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 3 =
                          finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M % 3 :=
              finSum_mod3_congr M (fun x hx => by
                rw [Nat.mul_mod, hdiag x (S.getD idx 0) z0 hx hy_lt hz0_lt]
                by_cases hcond : x = S.getD idx 0 ∧ S.getD idx 0 = z0
                · simp only [hcond, and_self, ite_true, Nat.mul_one, Nat.mod_mod]
                · simp only [hcond, ite_false, Nat.mul_zero])
            rw [Nat.mul_mod, hT_mod, ← Nat.mul_mod]
            by_cases heq : idx = idx0
            · subst heq
              have hc2 : ∀ x, x < M →
                  (if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) =
                  (if x = z0 then c x else 0) := by
                intro x _
                change (if x = z0 ∧ z0 = z0 then c x else 0) = (if x = z0 then c x else 0)
                simp
              rw [finSum_congr M hc2, finSum_indicator c z0 M hz0_lt]
              simp only [ite_true]
            · have hne : S.getD idx 0 ≠ z0 := fun h => heq (hS_nodup idx idx0 hidx hidx0_lt h)
              have hc2 : ∀ x, x < M →
                  (if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) = 0 := by
                intro x _
                have hnf : ¬ (x = S.getD idx 0 ∧ S.getD idx 0 = z0) := fun h => hne h.2
                simp only [hnf, ite_false]
              rw [finSum_congr M hc2, finSum_zero]
              simp only [heq, ite_false, Nat.mul_zero]
          rw [finSum_mod3_congr S.length hinner,
              finSum_indicator (fun idx => v_sub idx * c z0) idx0 S.length hidx0_lt]
        have hway2 :
            finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 3 = 0 := by
          have h1 : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 3 =
              (v_sub idx * (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                            finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) % 3 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            rw [Nat.mul_mod]
            have hT_exp : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 3 =
                (finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 +
                 finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3) % 3 := by
              have hstep :
                  finSum (fun x => c x * T x (S.getD idx 0) z0) M % 3 =
                  finSum (fun x => c x *
                    (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                     finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                     finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3)) M % 3 :=
                finSum_mod3_congr M (fun x hx => by
                  rw [Nat.mul_mod, hdecomp x (S.getD idx 0) z0 hx hy_lt hz0_lt, ← Nat.mul_mod])
              rw [hstep]
              have hdist :
                  finSum (fun x => c x * (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                                          finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                                          finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3)) M =
                  finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 +
                  finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                  finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3 := by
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
                · congr 1
                  · apply finSum_congr r1; intro i _; rw [finSum_mul_right]
                  · apply finSum_congr r2; intro j _; rw [finSum_mul_left]
                · apply finSum_congr r3; intro k _; rw [finSum_mul_right]
              rw [hdist]
            have hkill1 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 3 = 0 := by
              have hz : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 3 =
                  finSum (fun _ => 0) r1 % 3 :=
                finSum_mod3_congr r1 (fun i hi => by
                  rw [Nat.mul_mod, hc_orth i hi]
                  simp)
              rw [hz, finSum_zero]
            let A1 := finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1
            let A2 := finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2
            let A3 := finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3
            have hdrop : (A1 + A2 + A3) % 3 = (A2 + A3) % 3 := by
              rw [Nat.add_mod (A1 + A2) A3, Nat.add_mod A1 A2, hkill1, Nat.zero_add,
                  Nat.mod_mod, ← Nat.add_mod]
            rw [hT_exp]
            change (v_sub idx % 3 * ((A1 + A2 + A3) % 3)) % 3 = (v_sub idx * (A2 + A3)) % 3
            rw [hdrop, ← Nat.mul_mod]
          rw [finSum_mod3_congr S.length h1]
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
                                      finSum (fun x => c x * g2 j x z0) M) r2 % 3 = 0 := by
            have hz : finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                                       finSum (fun x => c x * g2 j x z0) M) r2 % 3 =
                finSum (fun _ => 0) r2 % 3 :=
              finSum_mod3_congr r2 (fun j hj => by
                rw [Nat.mul_mod, hv_orth j (by omega)]
                simp)
            rw [hz, finSum_zero]
          have hk3 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                                      f3 k z0) r3 % 3 = 0 := by
            have hz : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                                       f3 k z0) r3 % 3 =
                finSum (fun _ => 0) r3 % 3 :=
              finSum_mod3_congr r3 (fun k hk => by
                rw [Nat.mul_mod, hv_orth (r2 + k) (by omega)]
                simp)
            rw [hz, finSum_zero]
          rw [hk2, hk3]
        rw [hway1] at hway2
        have h1 : v_sub idx0 % 3 = 1 ∨ v_sub idx0 % 3 = 2 := by
          have := Nat.mod_lt (v_sub idx0) (by omega : 0 < 3)
          omega
        have h2 : c z0 % 3 = 1 ∨ c z0 % 3 = 2 := by
          have := Nat.mod_lt (c z0) (by omega : 0 < 3)
          omega
        rw [Nat.mul_mod] at hway2
        cases h1 with
        | inl hv1 =>
          cases h2 with
          | inl hc1 => simp [hv1, hc1] at hway2
          | inr hc2 => simp [hv1, hc2] at hway2
        | inr hv2 =>
          cases h2 with
          | inl hc1 => simp [hv2, hc1] at hway2
          | inr hc2 => simp [hv2, hc2] at hway2

/-! ### Part 4: Exact Base-3 Polynomial Expansion of `δ_0(x + y + z)` & Ellenberg-Gijswijt Theorem -/

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)

def IsCapSet (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
    A x = true → A y = true → A z = true →
    f3Add n (f3Add n x y) z = 0 → x = y ∧ y = z

def setCard (M : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => if A x then 1 else 0) M

/-- Single-trit exponentiation `x^e mod 3` for `e ∈ {0, 1, 2}`. -/
def pow3Trit (x e : Nat) : Nat :=
  match e % 3 with
  | 0 => 1
  | 1 => x % 3
  | _ => (x * x) % 3

/-- Single-coordinate coefficient `C1(a, b, c) ∈ {0, 1, 2}` of `1 - (u + v + w)^2 mod 3`. -/
def C1 (a b c : Nat) : Nat :=
  match a % 3, b % 3, c % 3 with
  | 0, 0, 0 => 1
  | 2, 0, 0 => 2
  | 0, 2, 0 => 2
  | 0, 0, 2 => 2
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 1 => 1
  | _, _, _ => 0

theorem C1_zero_of_deg_gt2 (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) (hgt : 2 < a + b + c) :
    C1 a b c = 0 := by
  have ha0 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb0 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hc0 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  match ha0, hb0, hc0 with
  | Or.inl h1, Or.inl h2, Or.inl h3 => omega
  | Or.inl h1, Or.inl h2, Or.inr (Or.inl h3) => omega
  | Or.inl h1, Or.inl h2, Or.inr (Or.inr h3) => omega
  | Or.inl h1, Or.inr (Or.inl h2), Or.inl h3 => omega
  | Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inl h3) => omega
  | Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inl h1, Or.inr (Or.inr h2), Or.inl h3 => omega
  | Or.inl h1, Or.inr (Or.inr h2), Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inl h1, Or.inr (Or.inr h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inl h2, Or.inl h3 => omega
  | Or.inr (Or.inl h1), Or.inl h2, Or.inr (Or.inl h3) => omega
  | Or.inr (Or.inl h1), Or.inl h2, Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inr (Or.inl h2), Or.inl h3 => omega
  | Or.inr (Or.inl h1), Or.inr (Or.inl h2), Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inr (Or.inl h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inr (Or.inr h2), Or.inl h3 => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inr (Or.inr h2), Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inl h1), Or.inr (Or.inr h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inl h2, Or.inl h3 => omega
  | Or.inr (Or.inr h1), Or.inl h2, Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inl h2, Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inl h2), Or.inl h3 => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inl h2), Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inl h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inr h2), Or.inl h3 => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inr h2), Or.inr (Or.inl h3) => subst h1 h2 h3; rfl
  | Or.inr (Or.inr h1), Or.inr (Or.inr h2), Or.inr (Or.inr h3) => subst h1 h2 h3; rfl

/-- Verified single-coordinate indicator identity over all 27 triples in `F_3^3` by pure kernel `decide`! -/
theorem C1_sum_eq_delta_fin :
    ∀ u v w : Fin 3,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        C1 a b c * pow3Trit u.val a * pow3Trit v.val b * pow3Trit w.val c) 3) 3) 3 % 3 =
      if (u.val + v.val + w.val) % 3 = 0 then 1 else 0 := by
  decide

theorem C1_sum_eq_delta (u v w : Nat) :
    finSum (fun a => finSum (fun b => finSum (fun c =>
      C1 a b c * pow3Trit u a * pow3Trit v b * pow3Trit w c) 3) 3) 3 % 3 =
    if (u + v + w) % 3 = 0 then 1 else 0 := by
  have hu : u % 3 < 3 := Nat.mod_lt u (by omega)
  have hv : v % 3 < 3 := Nat.mod_lt v (by omega)
  have hw : w % 3 < 3 := Nat.mod_lt w (by omega)
  have h := C1_sum_eq_delta_fin ⟨u % 3, hu⟩ ⟨v % 3, hv⟩ ⟨w % 3, hw⟩
  have hpow : ∀ x e, pow3Trit (x % 3) e = pow3Trit x e := by
    intro x e
    unfold pow3Trit
    split <;> simp [Nat.mul_mod]
  have hsum_m : (u % 3 + v % 3 + w % 3) % 3 = (u + v + w) % 3 := by omega
  simp only [hpow, hsum_m] at h
  exact h

/-- Total base-3 digit sum (degree of monomial `α ∈ {0,1,2}^n`), monomial evaluation, and coefficient `coeffN`. -/
def tritDeg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => a % 3 + tritDeg n (a / 3)

def monomVal : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, a, x => (pow3Trit x (a % 3) * monomVal n (a / 3) (x / 3)) % 3

def coeffN : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, a, b, c => (C1 (a % 3) (b % 3) (c % 3) * coeffN n (a / 3) (b / 3) (c / 3)) % 3

theorem coeffN_eq_zero_of_deg_gt :
    ∀ n a b c, 2 * n < tritDeg n a + tritDeg n b + tritDeg n c → coeffN n a b c = 0
  | 0, _, _, _, h => by simp [tritDeg] at h
  | n + 1, a, b, c, h => by
    simp only [tritDeg] at h
    simp only [coeffN]
    by_cases h1 : 2 < a % 3 + b % 3 + c % 3
    · rw [C1_zero_of_deg_gt2 (a % 3) (b % 3) (c % 3)
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1]
      simp
    · have h2 : 2 * n < tritDeg n (a / 3) + tritDeg n (b / 3) + tritDeg n (c / 3) := by omega
      rw [coeffN_eq_zero_of_deg_gt n (a / 3) (b / 3) (c / 3) h2]
      simp

theorem finSum_mod3_base3 (g : Nat → Nat) :
    ∀ m, finSum g (3 * m) = finSum (fun r => finSum (fun q => g (r + 3 * q)) m) 3
  | 0 => by simp [finSum]
  | m + 1 => by
    have h1 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [h1]
    change finSum g (3 * m) + g (3 * m) + g (3 * m + 1) + g (3 * m + 2) =
      finSum (fun r => finSum (fun q => g (r + 3 * q)) m + g (r + 3 * m)) 3
    rw [finSum_mod3_base3 g m]
    simp only [finSum]
    have h0 : 0 + 3 * m = 3 * m := by omega
    have h1' : 1 + 3 * m = 3 * m + 1 := by omega
    have h2' : 2 + 3 * m = 3 * m + 2 := by omega
    rw [h0, h1', h2']
    omega

/-- **EXACT POLYNOMIAL INDICATOR IDENTITY ON `F_3^n`**:
    `∑_{a,b,c < 3^n} coeffN n a b c * monomVal n a x * monomVal n b y * monomVal n c z ≡ δ_0(x + y + z) (mod 3)`! -/
theorem prod_indicator_eq_monom_sum :
    ∀ n x y z,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        coeffN n a b c * monomVal n a x * monomVal n b y * monomVal n c z) (3 ^ n)) (3 ^ n)) (3 ^ n) % 3 =
      if f3Add n (f3Add n x y) z = 0 then 1 else 0
  | 0, _, _, _ => by simp [finSum, coeffN, monomVal, f3Add]
  | n + 1, x, y, z => by
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; omega
    have hfac :
        finSum (fun a => finSum (fun b => finSum (fun c =>
          coeffN (n + 1) a b c * monomVal (n + 1) a x * monomVal (n + 1) b y * monomVal (n + 1) c z)
            (3 ^ (n + 1))) (3 ^ (n + 1))) (3 ^ (n + 1)) % 3 =
        (finSum (fun ra => finSum (fun rb => finSum (fun rc =>
          C1 ra rb rc * pow3Trit x ra * pow3Trit y rb * pow3Trit z rc) 3) 3) 3 *
         finSum (fun qa => finSum (fun qb => finSum (fun qc =>
          coeffN n qa qb qc * monomVal n qa (x / 3) * monomVal n qb (y / 3) * monomVal n qc (z / 3))
            (3 ^ n)) (3 ^ n)) (3 ^ n)) % 3 := by
      rw [h3, finSum_mod3_base3]
      have hmid : ∀ ra, ra < 3 →
          finSum (fun qa => finSum (fun b => finSum (fun c =>
            coeffN (n + 1) (ra + 3 * qa) b c * monomVal (n + 1) (ra + 3 * qa) x *
            monomVal (n + 1) b y * monomVal (n + 1) c z) (3 * 3 ^ n)) (3 * 3 ^ n)) (3 ^ n) % 3 =
          (finSum (fun rb => finSum (fun rc =>
            C1 ra rb rc * pow3Trit x ra * pow3Trit y rb * pow3Trit z rc) 3) 3 *
           finSum (fun qa => finSum (fun qb => finSum (fun qc =>
            coeffN n qa qb qc * monomVal n qa (x / 3) * monomVal n qb (y / 3) * monomVal n qc (z / 3))
              (3 ^ n)) (3 ^ n)) (3 ^ n)) % 3 := by
        intro ra hra
        have hstep_b : ∀ qa, qa < 3 ^ n →
            finSum (fun b => finSum (fun c =>
              coeffN (n + 1) (ra + 3 * qa) b c * monomVal (n + 1) (ra + 3 * qa) x *
              monomVal (n + 1) b y * monomVal (n + 1) c z) (3 * 3 ^ n)) (3 * 3 ^ n) % 3 =
            (finSum (fun rb => finSum (fun rc =>
              C1 ra rb rc * pow3Trit x ra * pow3Trit y rb * pow3Trit z rc) 3) 3 *
             finSum (fun qb => finSum (fun qc =>
              coeffN n qa qb qc * monomVal n qa (x / 3) * monomVal n qb (y / 3) * monomVal n qc (z / 3))
                (3 ^ n)) (3 ^ n)) % 3 := by
          intro qa _
          rw [finSum_mod3_base3]
          have hstep_rb : ∀ rb, rb < 3 →
              finSum (fun qb => finSum (fun c =>
                coeffN (n + 1) (ra + 3 * qa) (rb + 3 * qb) c * monomVal (n + 1) (ra + 3 * qa) x *
                monomVal (n + 1) (rb + 3 * qb) y * monomVal (n + 1) c z) (3 * 3 ^ n)) (3 ^ n) % 3 =
              (finSum (fun rc => C1 ra rb rc * pow3Trit x ra * pow3Trit y rb * pow3Trit z rc) 3 *
               finSum (fun qb => finSum (fun qc =>
                coeffN n qa qb qc * monomVal n qa (x / 3) * monomVal n qb (y / 3) * monomVal n qc (z / 3))
                  (3 ^ n)) (3 ^ n)) % 3 := by
            intro rb hrb
            have hstep_qb : ∀ qb, qb < 3 ^ n →
                finSum (fun c =>
                  coeffN (n + 1) (ra + 3 * qa) (rb + 3 * qb) c * monomVal (n + 1) (ra + 3 * qa) x *
                  monomVal (n + 1) (rb + 3 * qb) y * monomVal (n + 1) c z) (3 * 3 ^ n) % 3 =
                (finSum (fun rc => C1 ra rb rc * pow3Trit x ra * pow3Trit y rb * pow3Trit z rc) 3 *
                 finSum (fun qc => coeffN n qa qb qc * monomVal n qa (x / 3) *
                  monomVal n qb (y / 3) * monomVal n qc (z / 3)) (3 ^ n)) % 3 := by
              intro qb _
              rw [finSum_mod3_base3, ← finSum_mul_right]
              apply finSum_mod3_congr 3
              intro rc hrc
              rw [← finSum_mul_left]
              apply finSum_mod3_congr (3 ^ n)
              intro qc _
              simp only [coeffN, monomVal]
              have hma : (ra + 3 * qa) % 3 = ra := by omega
              have hda : (ra + 3 * qa) / 3 = qa := by omega
              have hmb : (rb + 3 * qb) % 3 = rb := by omega
              have hdb : (rb + 3 * qb) / 3 = qb := by omega
              have hmc : (rc + 3 * qc) % 3 = rc := by omega
              have hdc : (rc + 3 * qc) / 3 = qc := by omega
              rw [hma, hda, hmb, hdb, hmc, hdc]
              have hmod_strip : ∀ a1 a2 a3 a4 : Nat,
                  ((a1 % 3) * (a2 % 3) * (a3 % 3) * (a4 % 3)) % 3 = (a1 * a2 * a3 * a4) % 3 := by
                intro a1 a2 a3 a4
                rw [Nat.mul_mod, Nat.mul_mod ((a1 % 3) * (a2 % 3)), Nat.mul_mod (a1 % 3),
                    Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod,
                    ← Nat.mul_mod a1 a2, ← Nat.mul_mod (a1 * a2) a3, ← Nat.mul_mod (a1 * a2 * a3) a4]
              rw [hmod_strip]
              congr 1
              grind
            rw [finSum_mod3_congr (3 ^ n) hstep_qb, ← finSum_mul_left]
          rw [finSum_mod3_congr 3 hstep_rb, ← finSum_mul_right]
        rw [finSum_mod3_congr (3 ^ n) hstep_b, ← finSum_mul_left]
      rw [finSum_mod3_congr 3 hmid, ← finSum_mul_right]
    rw [hfac, Nat.mul_mod, C1_sum_eq_delta x y z, prod_indicator_eq_monom_sum n (x / 3) (y / 3) (z / 3)]
    have hm : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by omega
    have hd : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) / 3 = f3Add n (x / 3) (y / 3) := by omega
    simp only [f3Add, hm, hd]
    by_cases hlow : (x + y + z) % 3 = 0
    · by_cases hhi : f3Add n (f3Add n (x / 3) (y / 3)) (z / 3) = 0
      · simp [hlow, hhi]
      · have hne : ((x % 3 + y % 3) % 3 + z % 3) % 3 +
            3 * f3Add n (f3Add n (x / 3) (y / 3)) (z / 3) ≠ 0 := by omega
        simp only [hlow, hhi, hne, ite_true, ite_false]
    · have hne : ((x % 3 + y % 3) % 3 + z % 3) % 3 +
          3 * f3Add n (f3Add n (x / 3) (y / 3)) (z / 3) ≠ 0 := by omega
      simp only [hlow, hne, ite_false, Nat.zero_mul]

/-- Exact trinomial count `m(n) = #{α < 3^n : tritDeg n α <= 2*n/3}` and its explicit list `lowDegList n`. -/
def lowDegList (n : Nat) : List Nat :=
  (List.range (3 ^ n)).filter (fun a => decide (tritDeg n a <= (2 * n) / 3))

def trinomialLowCard (n : Nat) : Nat :=
  (lowDegList n).length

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
      have hlast : (Lm ++ [m]).getD Lm.length 0 = m := by
        simp [List.getD_eq_getElem?_getD]
      have hpre : finSum (fun idx => F ((Lm ++ [m]).getD idx 0)) Lm.length =
                  finSum (fun idx => F (Lm.getD idx 0)) Lm.length := by
        apply finSum_congr Lm.length
        intro idx hidx
        have hg : (Lm ++ [m]).getD idx 0 = Lm.getD idx 0 := by
          simp [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_left hidx]
        rw [hg]
      rw [hpre, hlast, ihm]

/-- **MAIN THEOREM 1 (EXACT ELLENBERG-GIJSWIJT TRINOMIAL CAP-SET BOUND ON `F_3^n`)**:
    For EVERY `n : Nat` and EVERY cap set `A ⊆ F_3^n`:
      `setCard (3 ^ n) A <= 3 * trinomialLowCard n`! -/
theorem ellenberg_gijswijt_trinomial_bound (n : Nat) (A : Nat → Bool) (hcap : IsCapSet n A) :
    setCard (3 ^ n) A <= 3 * trinomialLowCard n := by
  let capL := (List.range (3 ^ n)).filter A
  have hcapL_len : capL.length = setCard (3 ^ n) A := by
    dsimp only [capL]
    unfold setCard
    have h := finSum_filter_eq (3 ^ n) A (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ q ihq => simp [finSum, ihq]
    rw [h1] at h
    exact h
  have hcapL_mem : ∀ i, i < capL.length → capL.getD i 0 < 3 ^ n ∧ A (capL.getD i 0) = true := by
    intro i hi
    have hget : capL.getD i 0 = capL[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hm := List.getElem_mem hi
    simp only [capL, List.mem_filter, List.mem_range] at hm
    exact hm
  have hcapL_inj : ∀ i j, i < capL.length → j < capL.length → capL.getD i 0 = capL.getD j 0 → i = j :=
    range_filter_getD_inj (3 ^ n) A
  let L := lowDegList n
  let r := L.length
  let isLow : Nat → Bool := fun a => decide (tritDeg n a <= (2 * n) / 3)
  let pt : Nat → Nat := fun i => capL.getD i 0
  let T : Nat → Nat → Nat → Nat := fun i j k =>
    if f3Add n (f3Add n (pt i) (pt j)) (pt k) = 0 then 1 else 0
  let f1 : Nat → Nat → Nat := fun idx i => monomVal n (L.getD idx 0) (pt i)
  let g1 : Nat → Nat → Nat → Nat := fun idx j k =>
    finSum (fun b => finSum (fun c =>
      coeffN n (L.getD idx 0) b c * monomVal n b (pt j) * monomVal n c (pt k)) (3 ^ n)) (3 ^ n)
  let f2 : Nat → Nat → Nat := fun idx j => monomVal n (L.getD idx 0) (pt j)
  let g2 : Nat → Nat → Nat → Nat := fun idx i k =>
    finSum (fun a => finSum (fun c =>
      if !isLow a then coeffN n a (L.getD idx 0) c * monomVal n a (pt i) * monomVal n c (pt k)
      else 0) (3 ^ n)) (3 ^ n)
  let f3 : Nat → Nat → Nat := fun idx k => monomVal n (L.getD idx 0) (pt k)
  let g3 : Nat → Nat → Nat → Nat := fun idx i j =>
    finSum (fun a => finSum (fun b =>
      if !isLow a && !isLow b then coeffN n a b (L.getD idx 0) * monomVal n a (pt i) * monomVal n b (pt j)
      else 0) (3 ^ n)) (3 ^ n)
  have hsr := diagonal_tensor_slice_rank_lb capL.length r r r T f1 g1 f2 g2 f3 g3
    (fun i j k hi hj hk => by
      dsimp only [T]
      have hmi := hcapL_mem i hi
      have hmj := hcapL_mem j hj
      have hmk := hcapL_mem k hk
      by_cases hsum : f3Add n (f3Add n (pt i) (pt j)) (pt k) = 0
      · have heq := hcap (pt i) (pt j) (pt k) hmi.1 hmj.1 hmk.1 hmi.2 hmj.2 hmk.2 hsum
        have hij := hcapL_inj i j hi hj heq.1
        have hjk := hcapL_inj j k hj hk heq.2
        subst hij
        subst hjk
        simp only [hsum, and_self, ite_true]
      · have hnot : ¬ (i = j ∧ j = k) := by
          intro ⟨h1, h2⟩
          subst h1
          subst h2
          have hself : ∀ m u, f3Add m (f3Add m u u) u = 0 := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ q ihq =>
              intro u
              simp only [f3Add]
              have hm : ((u % 3 + u % 3) % 3 + 3 * f3Add q (u / 3) (u / 3)) % 3 =
                  (u % 3 + u % 3) % 3 := by omega
              have hd : ((u % 3 + u % 3) % 3 + 3 * f3Add q (u / 3) (u / 3)) / 3 =
                  f3Add q (u / 3) (u / 3) := by omega
              rw [hm, hd, ihq]
              omega
          exact hsum (hself n (pt i))
        simp only [hsum, hnot, ite_false])
    (fun i j k _ _ _ => by
      let F : Nat → Nat → Nat → Nat := fun a b c =>
        coeffN n a b c * monomVal n a (pt i) * monomVal n b (pt j) * monomVal n c (pt k)
      have hS1 : finSum (fun idx => f1 idx i * g1 idx j k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if isLow a then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
        have h1 := finSum_filter_eq (3 ^ n) isLow (fun a => monomVal n a (pt i) *
          finSum (fun b => finSum (fun c =>
            coeffN n a b c * monomVal n b (pt j) * monomVal n c (pt k)) (3 ^ n)) (3 ^ n))
        dsimp only at h1
        dsimp only [f1, g1, r, L, lowDegList]
        rw [h1]
        apply finSum_congr (3 ^ n)
        intro a _
        cases isLow a
        · simp [finSum_zero]
        · simp only [ite_true]
          rw [← finSum_mul_left]
          apply finSum_congr (3 ^ n)
          intro b _
          rw [← finSum_mul_left]
          apply finSum_congr (3 ^ n)
          intro c _
          dsimp only [F]
          grind
      have hS2 : finSum (fun idx => f2 idx j * g2 idx i k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && isLow b then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
        have h2 := finSum_filter_eq (3 ^ n) isLow (fun b => monomVal n b (pt j) *
          finSum (fun a => finSum (fun c =>
            if !isLow a then coeffN n a b c * monomVal n a (pt i) * monomVal n c (pt k)
            else 0) (3 ^ n)) (3 ^ n))
        dsimp only at h2
        dsimp only [f2, g2, r, L, lowDegList]
        rw [h2]
        have hre : finSum (fun b => if isLow b then monomVal n b (pt j) *
            finSum (fun a => finSum (fun c =>
              if !isLow a then coeffN n a b c * monomVal n a (pt i) * monomVal n c (pt k)
              else 0) (3 ^ n)) (3 ^ n) else 0) (3 ^ n) =
            finSum (fun b => finSum (fun a => finSum (fun c =>
              if !isLow a && isLow b then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
          apply finSum_congr (3 ^ n)
          intro b _
          cases isLow b
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (3 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (3 ^ n)
            intro c _
            cases !isLow a
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
      have hS3 : finSum (fun idx => f3 idx k * g3 idx i j) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && !isLow b && isLow c then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
        have h3 := finSum_filter_eq (3 ^ n) isLow (fun c => monomVal n c (pt k) *
          finSum (fun a => finSum (fun b =>
            if !isLow a && !isLow b then coeffN n a b c * monomVal n a (pt i) * monomVal n b (pt j)
            else 0) (3 ^ n)) (3 ^ n))
        dsimp only at h3
        dsimp only [f3, g3, r, L, lowDegList]
        rw [h3]
        have hre : finSum (fun c => if isLow c then monomVal n c (pt k) *
            finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b then coeffN n a b c * monomVal n a (pt i) * monomVal n b (pt j)
              else 0) (3 ^ n)) (3 ^ n) else 0) (3 ^ n) =
            finSum (fun c => finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b && isLow c then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
          apply finSum_congr (3 ^ n)
          intro c _
          cases isLow c
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (3 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (3 ^ n)
            intro b _
            cases (!isLow a && !isLow b)
            · simp
            · simp only [ite_true]
              dsimp only [F]
              grind
        rw [hre, finSum_swap]
        apply finSum_congr (3 ^ n)
        intro a _
        rw [finSum_swap]
      rw [hS1, hS2, hS3, ← finSum_add, ← finSum_add]
      have hmerge :
          finSum (fun a =>
            finSum (fun b => finSum (fun c => if isLow a then F a b c else 0) (3 ^ n)) (3 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (3 ^ n)) (3 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && !isLow b && isLow c then F a b c else 0) (3 ^ n)) (3 ^ n)) (3 ^ n) =
          finSum (fun a => finSum (fun b => finSum (fun c => F a b c) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
        apply finSum_congr (3 ^ n)
        intro a _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (3 ^ n)
        intro b _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (3 ^ n)
        intro c _
        cases ha : isLow a
        · cases hb : isLow b
          · cases hc : isLow c
            · dsimp only [isLow] at ha hb hc
              have hda : (2 * n) / 3 < tritDeg n a := by simp at ha; exact ha
              have hdb : (2 * n) / 3 < tritDeg n b := by simp at hb; exact hb
              have hdc : (2 * n) / 3 < tritDeg n c := by simp at hc; exact hc
              have hgt : 2 * n < tritDeg n a + tritDeg n b + tritDeg n c := by omega
              simp [F, coeffN_eq_zero_of_deg_gt n a b c hgt]
            · simp
          · simp
        · simp
      rw [hmerge, prod_indicator_eq_monom_sum n (pt i) (pt j) (pt k)]
      dsimp only [T]
      split <;> simp)
  rw [hcapL_len] at hsr
  dsimp only [r, L] at hsr
  unfold trinomialLowCard
  omega

/-! ### Part 5: Exact Rational Chernoff Exponential Bound (`5625^n * |A|^3 <= 27 * 117649^n`) -/

/-- Exact generating-function identity over `Nat`:
    `∑_{a < 3^n} p^(tritDeg n a) * q^(2*n - tritDeg n a) = (q^2 + p*q + p^2)^n`. -/
theorem tritDeg_le_2n : ∀ n a, tritDeg n a <= 2 * n
  | 0, _ => by simp [tritDeg]
  | n + 1, a => by
    simp only [tritDeg]
    have ih := tritDeg_le_2n n (a / 3)
    omega

theorem chernoff_gen_sum (p q : Nat) :
    ∀ n, finSum (fun a => p ^ tritDeg n a * q ^ (2 * n - tritDeg n a)) (3 ^ n) =
         (q * q + p * q + p * p) ^ n
  | 0 => by simp [finSum, tritDeg]
  | n + 1 => by
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; omega
    rw [h3, finSum_mod3_base3]
    simp only [finSum]
    rw [Nat.zero_add]
    have hbranch : ∀ r, r < 3 →
        finSum (fun qa => p ^ tritDeg (n + 1) (r + 3 * qa) *
          q ^ (2 * (n + 1) - tritDeg (n + 1) (r + 3 * qa))) (3 ^ n) =
        (p ^ r * q ^ (2 - r)) *
          finSum (fun qa => p ^ tritDeg n qa * q ^ (2 * n - tritDeg n qa)) (3 ^ n) := by
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_congr (3 ^ n)
      intro qa _
      simp only [tritDeg]
      have hm : (r + 3 * qa) % 3 = r := by omega
      have hd : (r + 3 * qa) / 3 = qa := by omega
      rw [hm, hd, Nat.pow_add]
      have hle := tritDeg_le_2n n qa
      have hexp : 2 * (n + 1) - (r + tritDeg n qa) = (2 - r) + (2 * n - tritDeg n qa) := by omega
      rw [hexp, Nat.pow_add]
      grind
    rw [hbranch 0 (by omega), hbranch 1 (by omega), hbranch 2 (by omega), chernoff_gen_sum p q n]
    rw [Nat.pow_succ]
    grind

/-- Exact Chernoff tail bound on `trinomialLowCard n` for any `0 < p <= q`:
    `trinomialLowCard n * p^(2*n/3) * q^(2*n - 2*n/3) <= (q^2 + p*q + p^2)^n`. -/
theorem trinomialLowCard_chernoff (n p q : Nat) (hpq : p <= q) :
    trinomialLowCard n * (p ^ ((2 * n) / 3) * q ^ (2 * n - (2 * n) / 3)) <=
      (q * q + p * q + p * p) ^ n := by
  let d := (2 * n) / 3
  have hd_le : d <= 2 * n := by omega
  have hcard_eq : trinomialLowCard n = finSum (fun a => if tritDeg n a <= d then 1 else 0) (3 ^ n) := by
    unfold trinomialLowCard lowDegList
    have h := finSum_filter_eq (3 ^ n) (fun a => decide (tritDeg n a <= d)) (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => simp [finSum, ihr]
    rw [h1] at h
    rw [h]
    apply finSum_congr (3 ^ n)
    intro a _
    by_cases hle : tritDeg n a <= d
    · simp [hle]
    · simp [hle]
  rw [hcard_eq, ← finSum_mul_right, ← chernoff_gen_sum p q n]
  apply finSum_mono (3 ^ n)
  intro a _
  by_cases hle : tritDeg n a <= d
  · simp only [hle, ite_true, Nat.one_mul]
    let k := tritDeg n a
    have hdiff : d = k + (d - k) := by omega
    have hdiff2 : 2 * n - k = (d - k) + (2 * n - d) := by omega
    have hpow_le : p ^ (d - k) <= q ^ (d - k) := Nat.pow_le_pow_left hpq (d - k)
    have hlhs : p ^ d * q ^ (2 * n - d) = p ^ k * q ^ (2 * n - d) * p ^ (d - k) := by
      have hp : p ^ d = p ^ k * p ^ (d - k) := by rw [← Nat.pow_add, ← hdiff]
      rw [hp]
      grind
    have hrhs : p ^ k * q ^ (2 * n - k) = p ^ k * q ^ (2 * n - d) * q ^ (d - k) := by
      have hq : q ^ (2 * n - k) = q ^ (d - k) * q ^ (2 * n - d) := by rw [← Nat.pow_add, ← hdiff2]
      rw [hq]
      grind
    change p ^ d * q ^ (2 * n - d) <= p ^ k * q ^ (2 * n - k)
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left _ hpow_le
  · simp [hle]

/-- **MAIN THEOREM 2 (EXPLICIT EXPONENTIAL ELLENBERG-GIJSWIJT CAP-SET BOUND ON `F_3^n`)**:
    For EVERY dimension `n : Nat` and EVERY 3-AP-free cap set `A ⊆ F_3^n`:
      `5625 ^ n * (setCard (3 ^ n) A) ^ 3 <= 27 * 117649 ^ n`
    (equivalently `|A| <= 3 * (117649 / 5625)^(n/3) < 3 * (2.75522)^n`, beating `3^n` exponentially)! -/
theorem ellenberg_gijswijt_exponential_bound (n : Nat) (A : Nat → Bool) (hcap : IsCapSet n A) :
    5625 ^ n * (setCard (3 ^ n) A) ^ 3 <= 27 * 117649 ^ n := by
  have htr := ellenberg_gijswijt_trinomial_bound n A hcap
  have hch := trinomialLowCard_chernoff n 3 5 (by omega)
  have h49 : 5 * 5 + 3 * 5 + 3 * 3 = 49 := by decide
  rw [h49] at hch
  have hcube := Nat.pow_le_pow_left hch 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
  have h117649 : 49 ^ (n * 3) = 117649 ^ n := by
    have h49_3 : 49 ^ 3 = 117649 := by decide
    rw [Nat.mul_comm, Nat.pow_mul, h49_3]
  rw [h117649] at hcube
  let d := (2 * n) / 3
  have h35_le : 5625 ^ n <= 3 ^ (d * 3) * 5 ^ ((2 * n - d) * 3) := by
    have h5625 : 5625 ^ n = 3 ^ (2 * n) * 5 ^ (4 * n) := by
      have h1 : 5625 = 3 ^ 2 * 5 ^ 4 := by decide
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [h5625]
    let rem := 2 * n - d * 3
    have he1 : 2 * n = d * 3 + rem := by omega
    have he2 : (2 * n - d) * 3 = rem + 4 * n := by omega
    have hpow35 : 3 ^ rem <= 5 ^ rem := Nat.pow_le_pow_left (by omega) rem
    rw [he2, he1, Nat.pow_add, Nat.pow_add]
    have hr1 : 3 ^ (d * 3) * 3 ^ rem * 5 ^ (4 * n) = 3 ^ (d * 3) * 5 ^ (4 * n) * 3 ^ rem := by grind
    have hr2 : 3 ^ (d * 3) * (5 ^ rem * 5 ^ (4 * n)) = 3 ^ (d * 3) * 5 ^ (4 * n) * 5 ^ rem := by grind
    rw [hr1, hr2]
    exact Nat.mul_le_mul_left _ hpow35
  have hm3 : 5625 ^ n * (trinomialLowCard n) ^ 3 <= 117649 ^ n := by
    have h1 := Nat.mul_le_mul_left ((trinomialLowCard n) ^ 3) h35_le
    rw [Nat.mul_comm ((trinomialLowCard n) ^ 3) (5625 ^ n)] at h1
    exact Nat.le_trans h1 hcube
  have hA3 : (setCard (3 ^ n) A) ^ 3 <= 27 * (trinomialLowCard n) ^ 3 := by
    have h1 := Nat.pow_le_pow_left htr 3
    rw [Nat.mul_pow] at h1
    exact h1
  calc
    5625 ^ n * (setCard (3 ^ n) A) ^ 3
        <= 5625 ^ n * (27 * (trinomialLowCard n) ^ 3) := Nat.mul_le_mul_left _ hA3
    _   = 27 * (5625 ^ n * (trinomialLowCard n) ^ 3) := by grind
    _   <= 27 * 117649 ^ n := Nat.mul_le_mul_left 27 hm3

/-! ### Part 6: Nonvacuity, Tightness, and Strict Sub-3 Base Checks -/

/-- The proved exponential base `(117649 / 5625)^(1/3)` is strictly below `3`
    (in fact `117649 / 5625 < 21 < 27 = 3^3`, giving base `< 2.75522`). -/
theorem ellenberg_gijswijt_base_lt_three : 117649 < 5625 * 3 ^ 3 := by
  decide

/-- The binary cube `{0, 1}^n ⊆ F_3^n` (all base-3 digits in `{0, 1}`). -/
def isBinTrit : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => decide (x % 3 < 2) && isBinTrit n (x / 3)

/-- Nonvacuity of `IsCapSet`: for every `n : Nat`, the binary cube `{0, 1}^n` is
    a cap set in `F_3^n` of exact cardinality `2^n`. -/
theorem nonvacuity_capSet_binary_cube (n : Nat) :
    IsCapSet n (isBinTrit n) ∧ setCard (3 ^ n) (isBinTrit n) = 2 ^ n := by
  constructor
  · intro x y z hx hy hz hAx hAy hAz hsum
    have haux : ∀ m u v w, u < 3 ^ m → v < 3 ^ m → w < 3 ^ m →
        isBinTrit m u = true → isBinTrit m v = true → isBinTrit m w = true →
        f3Add m (f3Add m u v) w = 0 → u = v ∧ v = w := by
      intro m
      induction m with
      | zero =>
        intro u v w hu hv hw _ _ _ _
        simp at hu hv hw
        omega
      | succ q ihq =>
        intro u v w hu hv hw hbu hbv hbw hs
        simp only [isBinTrit, Bool.and_eq_true, decide_eq_true_eq] at hbu hbv hbw
        simp only [f3Add] at hs
        have h3q : 3 ^ (q + 1) = 3 * 3 ^ q := by rw [Nat.pow_succ]; omega
        have hm : ((u % 3 + v % 3) % 3 + 3 * f3Add q (u / 3) (v / 3)) % 3 =
            (u % 3 + v % 3) % 3 := by omega
        have hd : ((u % 3 + v % 3) % 3 + 3 * f3Add q (u / 3) (v / 3)) / 3 =
            f3Add q (u / 3) (v / 3) := by omega
        rw [hm, hd] at hs
        have hlow0 : ((u % 3 + v % 3) % 3 + w % 3) % 3 = 0 := by omega
        have hhi0 : f3Add q (f3Add q (u / 3) (v / 3)) (w / 3) = 0 := by omega
        have hdig : u % 3 = v % 3 ∧ v % 3 = w % 3 := by omega
        have hrec := ihq (u / 3) (v / 3) (w / 3) (by omega) (by omega) (by omega)
          hbu.2 hbv.2 hbw.2 hhi0
        omega
    exact haux n x y z hx hy hz hAx hAy hAz hsum
  · unfold setCard
    induction n with
    | zero => simp [finSum, isBinTrit]
    | succ q ihq =>
      have h3 : 3 ^ (q + 1) = 3 * 3 ^ q := by rw [Nat.pow_succ]; omega
      rw [h3, finSum_mod3_base3]
      simp only [finSum]
      rw [Nat.zero_add]
      have hbr0 : finSum (fun t => if isBinTrit (q + 1) (0 + 3 * t) = true then 1 else 0) (3 ^ q) =
          finSum (fun t => if isBinTrit q t = true then 1 else 0) (3 ^ q) := by
        apply finSum_congr (3 ^ q)
        intro t _
        simp [isBinTrit]
      have hbr1 : finSum (fun t => if isBinTrit (q + 1) (1 + 3 * t) = true then 1 else 0) (3 ^ q) =
          finSum (fun t => if isBinTrit q t = true then 1 else 0) (3 ^ q) := by
        apply finSum_congr (3 ^ q)
        intro t _
        have hm : (1 + 3 * t) % 3 = 1 := by omega
        have hd : (1 + 3 * t) / 3 = t := by omega
        simp [isBinTrit, hm, hd]
      have hbr2 : finSum (fun t => if isBinTrit (q + 1) (2 + 3 * t) = true then 1 else 0) (3 ^ q) = 0 := by
        calc finSum (fun t => if isBinTrit (q + 1) (2 + 3 * t) = true then 1 else 0) (3 ^ q)
            = finSum (fun _ => 0) (3 ^ q) := finSum_congr (3 ^ q) (fun t _ => by
                have hm : (2 + 3 * t) % 3 = 2 := by omega
                simp [isBinTrit, hm])
          _ = 0 := finSum_zero (3 ^ q)
      rw [hbr0, hbr1, hbr2, ihq, Nat.pow_succ]
      omega

/-- Nonvacuity and tightness of `diagonal_tensor_slice_rank_lb`: for every `M : Nat`,
    the identity diagonal 3-tensor satisfies both `hdiag` and `hdecomp` with `(r1, r2, r3) = (M, 0, 0)`. -/
theorem nonvacuity_diagonal_tensor_slice_rank_lb (M : Nat) :
    ∃ (T : Nat → Nat → Nat → Nat)
      (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
      (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
      (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat),
      (∀ x y z, x < M → y < M → z < M → T x y z % 3 = if x = y ∧ y = z then 1 else 0) ∧
      (∀ x y z, x < M → y < M → z < M →
        T x y z % 3 = (finSum (fun i => f1 i x * g1 i y z) M +
                       finSum (fun j => f2 j y * g2 j x z) 0 +
                       finSum (fun k => f3 k z * g3 k x y) 0) % 3) := by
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

end Erdos142.EllenbergGijswijt
