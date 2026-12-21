set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M032
  ===================================================================
  Original draft filename: `F7_EllenbergGijswijt_3AP.lean`
  Namespace:               `Erdos142.EllenbergGijswijtF7`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           EXPANDED_FROM_GENERATOR_AND_VERIFIED

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0 Core
    formalization of the Ellenberg–Gijswijt (2017) 3-AP upper bound in `F_7^n`
    via Tao's (2016) slice-rank method:
      1. Constructive homogeneous linear system solver over `F_7`
         (`f7_homog_exists_nonzero`) using exact modular inversion `inv7` and
         greedy maximum-support kernel extraction (`f7_kernel_large_support`:
         `M <= r + suppCard7 M c`).
      2. Tao's diagonal 3-tensor slice-rank lower bound over `F_7`
         (`diagonal_tensor_slice_rank_lb_7`: `M <= r1 + r2 + r3`), with
         tightness/nonvacuity check (`nonvacuity_diagonal_tensor_slice_rank_lb_7`).
      3. Exact 29-term base-7 polynomial expansion of the `F_7^n` 3-AP indicator
         `delta_0(x + 5y + z)` (`C1_7`, `C1_7_sum_eq_delta_fin`,
         `prod_indicator_eq_monom_sum_7`) and total-degree vanishing above `6*n`
         (`coeffN7_zero_of_deg_gt`).
      4. Exact Ellenberg–Gijswijt heptanomial 3-AP bound for every `n : Nat`
         and every 3-AP-free subset `A ⊆ F_7^n`
         (`ellenberg_gijswijt_f7_heptanomial_bound`:
         `setCard (7 ^ n) A <= 3 * heptanomialLowCard n`, with exact cutoff
         `6*n / 3 = 2*n`).
      5. Exact power-1 rational Chernoff tail bound (`chernoff_gen_sum_7`,
         `ellenberg_gijswijt_f7_exp_general`) yielding the concrete exponential
         bounds `2304^n * |A| <= 3 * 14197^n` (`(p, q) = (3, 4)`, base
         `< 6.16190 < 7`) and `2856100^n * |A| <= 3 * 17582839^n`
         (`(p, q) = (10, 13)`, base `< 6.15625 < 7`), verified together with
         `ellenberg_gijswijt_f7_bases_lt_seven`, `C1_7_support_card`,
         `C1_7_eval_eq_one_sub_pow6`, and the all-dimension nonvacuity witness
         `nonvacuity_is3APFree7_cube` (`{0, 1, 3}^n ⊆ F_7^n`, cardinality `3^n`).
  - What is NOT proved: this is the finite-field 3-AP upper bound in `F_7^n`
    (a formalized known theorem, Ellenberg–Gijswijt 2017 / Tao 2016), not a
    4-AP or 5-AP bound in `F_7^n`, not an integer `r_k(N)` theorem, and not
    a resolution of Erdős Problem #142.
  - Template expansion & forensic audit record:
    * The raw draft extract contained an unexpanded Python f-string template
      placeholder `{arms_c1_7_str}` inside `C1_7` (as well as Python f-string
      escaped double-brace implicit binders `{{f g : Nat → Nat}}` in
      `finSum_congr`, `finSum_mono`, and `finSum_mod7_congr`). During audit,
      `{arms_c1_7_str}` was expanded using the independently verified exact
      29-term coefficient table of `1 - (u + 5*v + w)^6 mod 7`, whose exact
      evaluation identity is kernel-checked over all 343 triples in `(Fin 7)^3`
      by `C1_7_sum_eq_delta_fin` and `C1_7_eval_eq_one_sub_pow6`.
    * All 36 original theorem statements are mathematically true and proved
      verbatim without weakening (plus 5 supplementary verification and
      nonvacuity theorems). Raw Lean 4.36.0 compilation also failed due to
      Lean 4.36.0 tactic/elaboration drift (`finSum_swap` 0-case, single-line
      `by ...; ...` scoping, `simp only [finSum]` over-unfolding, and implicit
      metavariables in `finSum_mod7_congr`).
-/

namespace Erdos142.EllenbergGijswijtF7

/-! ### Part 1: Finite Sums over `Nat` & Modular Arithmetic mod 7 -/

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

theorem finSum_mod7_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 7 = g i % 7) → finSum f k % 7 = finSum g k % 7
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [Nat.add_mod, finSum_mod7_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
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
      change finSum g (M + 1) + g (M + 1) = g (M + 1) + finSum (fun j => g (skipIdx (M + 1) j)) (M + 1)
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

/-- Exact multiplicative inverse mod 7: `1⁻¹=1, 2⁻¹=4, 3⁻¹=5, 4⁻¹=2, 5⁻¹=3, 6⁻¹=6`. -/
def inv7 (a : Nat) : Nat :=
  match a % 7 with
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | _ => 0

theorem mul_inv7_mod7_fin : ∀ x : Fin 7, x.val ≠ 0 → (x.val * inv7 x.val) % 7 = 1 := by
  decide

theorem mul_inv7_mod7 (a : Nat) (ha : a % 7 ≠ 0) : (a * inv7 a) % 7 = 1 := by
  have h := mul_inv7_mod7_fin ⟨a % 7, Nat.mod_lt a (by omega)⟩ ha
  have hi : inv7 (a % 7) = inv7 a := by
    unfold inv7
    rw [Nat.mod_mod]
  rw [hi] at h
  rw [Nat.mul_mod, Nat.mod_mod] at h
  rw [Nat.mul_mod]
  exact h

theorem mul_nonzero_mod7_fin : ∀ x y : Fin 7, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 7 ≠ 0 := by
  decide

theorem mul_nonzero_mod7 (a b : Nat) (ha : a % 7 ≠ 0) (hb : b % 7 ≠ 0) : (a * b) % 7 ≠ 0 := by
  rw [Nat.mul_mod]
  exact mul_nonzero_mod7_fin ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨b % 7, Nat.mod_lt b (by omega)⟩ ha hb

/-! ### Part 2: Constructive `F_7` Homogeneous Solver & Greedy Large-Support Kernel -/

def findNonzeroMod7 (row : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if row k % 7 != 0 then some k else findNonzeroMod7 row k

theorem findNonzeroMod7_some (row : Nat → Nat) :
    ∀ k p, findNonzeroMod7 row k = some p → p < k ∧ row p % 7 ≠ 0
  | 0, _, h => by simp [findNonzeroMod7] at h
  | k + 1, p, h => by
    simp only [findNonzeroMod7] at h
    by_cases hz : row k % 7 = 0
    · have hb : (row k % 7 != 0) = false := by simp [hz]
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have ih := findNonzeroMod7_some row k p h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    · have hb : (row k % 7 != 0) = true := by simp [hz]
      rw [hb] at h
      simp only [ite_true, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self k, hz⟩

theorem findNonzeroMod7_none (row : Nat → Nat) :
    ∀ k, findNonzeroMod7 row k = none → ∀ j, j < k → row j % 7 = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [findNonzeroMod7] at h
    by_cases hz : row k % 7 = 0
    · have hb : (row k % 7 != 0) = false := by simp [hz]
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      by_cases heq : j = k
      · subst heq
        exact hz
      · exact findNonzeroMod7_none row k h j (by omega)
    · have hb : (row k % 7 != 0) = true := by simp [hz]
      rw [hb] at h
      simp at h

theorem f7_homog_exists_nonzero :
    ∀ r M (rows : Nat → Nat → Nat), r < M →
      ∃ c : Nat → Nat,
        (∃ j0, j0 < M ∧ c j0 % 7 ≠ 0) ∧
        (∀ i, i < r → finSum (fun j => rows i j * c j) M % 7 = 0)
  | 0, M, _, hM =>
    ⟨fun j => if j = 0 then 1 else 0, ⟨0, hM, by simp⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r + 1, M, rows, hlt => by
    match hfind : findNonzeroMod7 (rows r) M with
    | none =>
      have hzero_r := findNonzeroMod7_none (rows r) M hfind
      match f7_homog_exists_nonzero r M rows (by omega) with
      | ⟨c, hnz, horth⟩ =>
        refine ⟨c, hnz, ?_⟩
        intro i hi
        by_cases heq : i = r
        · rw [heq]
          have hz : finSum (fun j => rows r j * c j) M % 7 = finSum (fun _ => 0) M % 7 :=
            finSum_mod7_congr M (fun j hj => by
              rw [Nat.mul_mod, hzero_r j hj]
              simp)
          rw [hz, finSum_zero]
        · exact horth i (by omega)
    | some p =>
      have hp := findNonzeroMod7_some (rows r) M p hfind
      let M' := M - 1
      have hM_eq : M = M' + 1 := by omega
      have hp_lt : p < M' + 1 := by omega
      let a := rows r p % 7
      let negInv := (6 * inv7 a) % 7
      have ha_neg : (a * negInv + 1) % 7 = 0 := by
        have hm := mul_inv7_mod7 a (by
          dsimp only [a]
          rw [Nat.mod_mod]
          exact hp.2)
        have hmul : (a * negInv) % 7 = (6 * (a * inv7 a)) % 7 := by
          dsimp only [negInv]
          rw [Nat.mul_mod a (6 * inv7 a % 7), Nat.mod_mod (6 * inv7 a) 7, ← Nat.mul_mod]
          congr 1
          grind
        rw [Nat.add_mod, hmul, Nat.mul_mod 6, hm]
      let redRows : Nat → Nat → Nat := fun i j =>
        (rows i (skipIdx p j) + rows i p * negInv * rows r (skipIdx p j)) % 7
      match f7_homog_exists_nonzero r M' redRows (by omega) with
      | ⟨c_sub, ⟨j0, hj0_lt, hj0_nz⟩, horth_sub⟩ =>
        let cp := (negInv * finSum (fun j => rows r (skipIdx p j) * c_sub j) M') % 7
        let c : Nat → Nat := fun x =>
          if x = p then cp else if x < p then c_sub x else c_sub (x - 1)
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
          change (rows r p * ((negInv * S) % 7) + S) % 7 = 0
          have hmod1 : (rows r p * ((negInv * S) % 7) + S) % 7 = ((a * negInv + 1) * S) % 7 := by
            have hmul_a : (rows r p * ((negInv * S) % 7)) % 7 = (a * (negInv * S)) % 7 := by
              calc (rows r p * ((negInv * S) % 7)) % 7
                  = ((rows r p % 7) * (((negInv * S) % 7) % 7)) % 7 := Nat.mul_mod _ _ 7
                _ = (a * ((negInv * S) % 7)) % 7 := by rw [Nat.mod_mod (negInv * S) 7]
                _ = ((a % 7) * ((negInv * S) % 7)) % 7 := by
                    have ha_mod : a % 7 = a := Nat.mod_mod (rows r p) 7
                    rw [ha_mod]
                _ = (a * (negInv * S)) % 7 := (Nat.mul_mod a (negInv * S) 7).symm
            rw [Nat.add_mod, hmul_a, ← Nat.add_mod]
            congr 1
            grind
          rw [hmod1, Nat.mul_mod, ha_neg]
          simp
        · have hih := horth_sub i (by omega)
          have hred_eq : (rows i p * cp + finSum (fun j => rows i (skipIdx p j) * c_sub j) M') % 7 =
                         finSum (fun j => redRows i j * c_sub j) M' % 7 := by
            have hcp_exp : (rows i p * cp) % 7 =
                finSum (fun j => rows i p * negInv * rows r (skipIdx p j) * c_sub j) M' % 7 := by
              dsimp only [cp]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← finSum_mul_left]
              apply finSum_mod7_congr M'
              intro j _
              grind
            rw [Nat.add_mod, hcp_exp, ← Nat.add_mod, ← finSum_add]
            apply finSum_mod7_congr M'
            intro j _
            dsimp only [redRows]
            rw [Nat.mul_mod ((_ + _) % 7), Nat.mod_mod, ← Nat.mul_mod]
            grind
          rw [hred_eq, hih]

def suppCard7 (M : Nat) (c : Nat → Nat) : Nat :=
  finSum (fun j => if c j % 7 != 0 then 1 else 0) M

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
          have := ihp a' b' (by simp at ha; omega) (by simp at hb; omega) heq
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

theorem f7_kernel_large_support (M r : Nat) (rows : Nat → Nat → Nat) :
    ∃ c : Nat → Nat, M <= r + suppCard7 M c ∧ (∀ i, i < r → finSum (fun j => rows i j * c j) M % 7 = 0) := by
  have haux : ∀ k (c : Nat → Nat), M - suppCard7 M c <= k →
      (∀ i, i < r → finSum (fun j => rows i j * c j) M % 7 = 0) →
      ∃ c' : Nat → Nat, M <= r + suppCard7 M c' ∧
        (∀ i, i < r → finSum (fun j => rows i j * c' j) M % 7 = 0) := by
    intro k
    induction k with
    | zero =>
      intro c hle horth
      exact ⟨c, by omega, horth⟩
    | succ k ih =>
      intro c hle horth
      by_cases hdone : M <= r + suppCard7 M c
      · exact ⟨c, hdone, horth⟩
      · let zeros := (List.range M).filter (fun j => c j % 7 == 0)
        have hlen_zeros : zeros.length + suppCard7 M c = M := by
          have hgen : ∀ m, ((List.range m).filter (fun j => c j % 7 == 0)).length +
              finSum (fun j => if c j % 7 != 0 then 1 else 0) m = m := by
            intro m
            induction m with
            | zero => simp [finSum]
            | succ q ihq =>
              rw [List.range_succ, List.filter_append, List.length_append]
              simp only [List.filter_cons, List.filter_nil, finSum]
              by_cases hz : c q % 7 = 0
              · have h1 : (c q % 7 == 0) = true := by simp [hz]
                have h2 : (c q % 7 != 0) = false := by simp [hz]
                simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]
                omega
              · have h1 : (c q % 7 == 0) = false := by simp [hz]
                have h2 : (c q % 7 != 0) = true := by simp [hz]
                simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, List.length_nil]
                omega
          exact hgen M
        let subRows : Nat → Nat → Nat := fun i idx => rows i (zeros.getD idx 0)
        match f7_homog_exists_nonzero r zeros.length subRows (by omega) with
        | ⟨d_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hd_orth⟩ =>
          let d : Nat → Nat := fun x =>
            finSum (fun idx => if zeros.getD idx 0 = x then d_sub idx else 0) zeros.length
          have hnodup := list_range_filter_nodup M (fun j => c j % 7 == 0)
          have hmem_z : ∀ idx, idx < zeros.length →
              zeros.getD idx 0 < M ∧ c (zeros.getD idx 0) % 7 = 0 := by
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
                simp only [hji, hne, ite_false]
            rw [finSum_congr zeros.length hc, finSum_indicator d_sub idx zeros.length hidx]
          have hd_off_z : ∀ x, c x % 7 ≠ 0 → d x = 0 := by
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
          let c_next : Nat → Nat := fun x => (c x + d x) % 7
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
                (if x = zeros.getD idx 0 then rows i x * d_sub idx else 0) := by
              intro x _
              by_cases heq : x = zeros.getD idx 0 <;> simp [heq, eq_comm]
            rw [finSum_congr M hc,
                finSum_indicator (fun x => rows i x * d_sub idx) (zeros.getD idx 0) M (hmem_z idx hidx).1]
          have hnext_orth : ∀ i, i < r → finSum (fun x => rows i x * c_next x) M % 7 = 0 := by
            intro i hi
            have h1 : finSum (fun x => rows i x * c_next x) M % 7 =
                (finSum (fun x => rows i x * c x) M + finSum (fun x => rows i x * d x) M) % 7 := by
              rw [← finSum_add]
              apply finSum_mod7_congr M
              intro x _
              dsimp only [c_next]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
            rw [h1, hd_sum_eq i hi, Nat.add_mod, horth i hi, hd_orth i hi]
          have hsupp_gt : suppCard7 M c < suppCard7 M c_next := by
            unfold suppCard7
            let x_new := zeros.getD idx0 0
            have hx_new_lt : x_new < M := (hmem_z idx0 hidx0_lt).1
            have hx_new_old : c x_new % 7 = 0 := (hmem_z idx0 hidx0_lt).2
            have hx_new_d : d x_new % 7 ≠ 0 := by
              rw [hd_at_z idx0 hidx0_lt]
              exact hidx0_nz
            have hx_new_next : c_next x_new % 7 ≠ 0 := by
              dsimp only [c_next]
              rw [Nat.mod_mod, Nat.add_mod, hx_new_old, Nat.zero_add, Nat.mod_mod]
              exact hx_new_d
            have hpt_le : ∀ x, x < M →
                (if c x % 7 != 0 then 1 else 0) <= (if c_next x % 7 != 0 then 1 else 0) := by
              intro x _
              by_cases hcx : c x % 7 = 0
              · have hb : (c x % 7 != 0) = false := by simp [hcx]
                simp [hb]
              · have hd0 : d x = 0 := hd_off_z x hcx
                have hcn : c_next x % 7 ≠ 0 := by
                  dsimp only [c_next]
                  rw [hd0, Nat.add_zero, Nat.mod_mod]
                  exact hcx
                have hb1 : (c x % 7 != 0) = true := by simp [hcx]
                have hb2 : (c_next x % 7 != 0) = true := by simp [hcn]
                simp [hb1, hb2]
            let M' := M - 1
            have hM_eq : M = M' + 1 := by omega
            rw [hM_eq, finSum_skip_split _ x_new M' (by omega), finSum_skip_split _ x_new M' (by omega)]
            have hsub_le := finSum_mono M' (fun j hj =>
              hpt_le (skipIdx x_new j) (by rw [hM_eq]; exact skipIdx_lt x_new M' j hj))
            have hb_old : (c x_new % 7 != 0) = false := by simp [hx_new_old]
            have hb_new : (c_next x_new % 7 != 0) = true := by simp [hx_new_next]
            simp only [hb_old, hb_new, Bool.false_eq_true, ite_true, ite_false]
            omega
          exact ih c_next (by omega) hnext_orth
  exact haux M (fun _ => 0) (by omega) (fun _ _ => by
    rw [finSum_congr M (fun _ _ => Nat.mul_zero _), finSum_zero])

/-! ### Part 3: Tao's Diagonal 3-Tensor Slice-Rank Lower Bound over `F_7` -/

theorem diagonal_tensor_slice_rank_lb_7 (M r1 r2 r3 : Nat)
    (T : Nat → Nat → Nat → Nat)
    (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
    (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
    (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat)
    (hdiag : ∀ x y z, x < M → y < M → z < M → T x y z % 7 = if x = y ∧ y = z then 1 else 0)
    (hdecomp : ∀ x y z, x < M → y < M → z < M →
      T x y z % 7 = (finSum (fun i => f1 i x * g1 i y z) r1 +
                     finSum (fun j => f2 j y * g2 j x z) r2 +
                     finSum (fun k => f3 k z * g3 k x y) r3) % 7) :
    M <= r1 + r2 + r3 := by
  by_cases hle : M <= r1 + r2 + r3
  · exact hle
  · exfalso
    match f7_kernel_large_support M r1 f1 with
    | ⟨c, hsupp_lb, hc_orth⟩ =>
      let S := (List.range M).filter (fun y => c y % 7 != 0)
      have hS_len : S.length = suppCard7 M c := by
        dsimp only [S]
        unfold suppCard7
        have hgen : ∀ m, ((List.range m).filter (fun y => c y % 7 != 0)).length =
            finSum (fun y => if c y % 7 != 0 then 1 else 0) m := by
          intro m
          induction m with
          | zero => simp [finSum]
          | succ q ihq =>
            rw [List.range_succ, List.filter_append, List.length_append]
            simp only [List.filter_cons, List.filter_nil, finSum]
            cases c q % 7 != 0 <;> simp [ihq]
        exact hgen M
      let leftRows : Nat → Nat → Nat := fun idx_r idx_s =>
        let y := S.getD idx_s 0
        if idx_r < r2 then f2 idx_r y else finSum (fun x => c x * g3 (idx_r - r2) x y) M
      match f7_homog_exists_nonzero (r2 + r3) S.length leftRows (by omega) with
      | ⟨v_sub, ⟨idx0, hidx0_lt, hidx0_nz⟩, hv_orth⟩ =>
        let z0 := S.getD idx0 0
        have hS_mem : ∀ idx, idx < S.length → S.getD idx 0 < M ∧ c (S.getD idx 0) % 7 ≠ 0 := by
          intro idx hidx
          have hget : S.getD idx 0 = S[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget]
          have hm := List.getElem_mem hidx
          simp only [S, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hm
          exact hm
        have hS_nodup := list_range_filter_nodup M (fun y => c y % 7 != 0)
        have hz0_lt : z0 < M := (hS_mem idx0 hidx0_lt).1
        have hz0_c : c z0 % 7 ≠ 0 := (hS_mem idx0 hidx0_lt).2
        have hway1 : finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 7 =
            (v_sub idx0 * c z0) % 7 := by
          have hinner : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 7 =
              (if idx = idx0 then v_sub idx * c z0 else 0) % 7 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            have hT_mod : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 7 =
                          finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M % 7 :=
              finSum_mod7_congr M (fun x hx => by
                rw [Nat.mul_mod, hdiag x (S.getD idx 0) z0 hx hy_lt hz0_lt]
                split <;> simp)
            rw [Nat.mul_mod, hT_mod, ← Nat.mul_mod]
            by_cases heq : idx = idx0
            · subst heq
              have h1 : finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M =
                  finSum (fun x => if x = z0 then c x else 0) M :=
                finSum_congr M (fun x _ => by
                  change (if x = z0 ∧ z0 = z0 then c x else 0) = _
                  simp only [and_true])
              rw [h1, finSum_indicator c z0 M hz0_lt]
              simp only [ite_true]
            · have hne : S.getD idx 0 ≠ z0 := fun h => heq (hS_nodup idx idx0 hidx hidx0_lt h)
              have hz : finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M = 0 := by
                calc finSum (fun x => if x = S.getD idx 0 ∧ S.getD idx 0 = z0 then c x else 0) M
                    = finSum (fun _ => 0) M := finSum_congr M (fun x _ => by simp only [hne, and_false, ite_false])
                  _ = 0 := finSum_zero M
              rw [hz]
              simp only [heq, ite_false, Nat.mul_zero]
          rw [finSum_mod7_congr S.length hinner,
              finSum_indicator (fun idx => v_sub idx * c z0) idx0 S.length hidx0_lt]
        have hway2 : finSum (fun idx => v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) S.length % 7 = 0 := by
          have h1 : ∀ idx, idx < S.length →
              (v_sub idx * finSum (fun x => c x * T x (S.getD idx 0) z0) M) % 7 =
              (v_sub idx * (finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                            finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3)) % 7 := by
            intro idx hidx
            have hy_lt := (hS_mem idx hidx).1
            rw [Nat.mul_mod]
            have hT_exp : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 7 =
                (finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 +
                 finSum (fun j => f2 j (S.getD idx 0) * finSum (fun x => c x * g2 j x z0) M) r2 +
                 finSum (fun k => finSum (fun x => c x * g3 k x (S.getD idx 0)) M * f3 k z0) r3) % 7 := by
              have hsub : finSum (fun x => c x * T x (S.getD idx 0) z0) M % 7 =
                  finSum (fun x => c x * (finSum (fun i => f1 i x * g1 i (S.getD idx 0) z0) r1 +
                    finSum (fun j => f2 j (S.getD idx 0) * g2 j x z0) r2 +
                    finSum (fun k => f3 k z0 * g3 k x (S.getD idx 0)) r3)) M % 7 :=
                finSum_mod7_congr M (fun x hx => by
                  rw [Nat.mul_mod, hdecomp x (S.getD idx 0) z0 hx hy_lt hz0_lt, ← Nat.mul_mod])
              rw [hsub]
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
            have hk1 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 7 = 0 := by
              have h0 : finSum (fun i => finSum (fun x => f1 i x * c x) M * g1 i (S.getD idx 0) z0) r1 % 7 =
                  finSum (fun _ => 0) r1 % 7 :=
                finSum_mod7_congr r1 (fun i hi => by
                  rw [Nat.mul_mod, hc_orth i hi]
                  simp)
              rw [h0, finSum_zero]
            rw [hT_exp, Nat.add_mod, Nat.add_mod (finSum _ r1), hk1, Nat.zero_add,
                Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
          rw [finSum_mod7_congr S.length h1]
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
              finSum (fun x => c x * g2 j x z0) M) r2 % 7 = 0 := by
            have h0 : finSum (fun j => finSum (fun idx => leftRows j idx * v_sub idx) S.length *
                finSum (fun x => c x * g2 j x z0) M) r2 % 7 = finSum (fun _ => 0) r2 % 7 :=
              finSum_mod7_congr r2 (fun j hj => by
                rw [Nat.mul_mod, hv_orth j (by omega)]
                simp)
            rw [h0, finSum_zero]
          have hk3 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
              f3 k z0) r3 % 7 = 0 := by
            have h0 : finSum (fun k => finSum (fun idx => leftRows (r2 + k) idx * v_sub idx) S.length *
                f3 k z0) r3 % 7 = finSum (fun _ => 0) r3 % 7 :=
              finSum_mod7_congr r3 (fun k hk => by
                rw [Nat.mul_mod, hv_orth (r2 + k) (by omega)]
                simp)
            rw [h0, finSum_zero]
          rw [hk2, hk3]
        rw [hway1] at hway2
        exact mul_nonzero_mod7 (v_sub idx0) (c z0) hidx0_nz hz0_c hway2

/-! ### Part 4: Exact 29-Term Base-7 3-AP Indicator (`1 - (u + 5v + w)^6 mod 7`) & Heptanomial Bound -/

def f7AP3 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, x, y, z => (x % 7 + 5 * (y % 7) + z % 7) % 7 + 7 * f7AP3 n (x / 7) (y / 7) (z / 7)

theorem f7AP3_diag : ∀ n x, f7AP3 n x x x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7AP3]
    rw [f7AP3_diag n (x / 7)]
    omega

def Is3APFree7 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 7 ^ n → y < 7 ^ n → z < 7 ^ n →
    A x = true → A y = true → A z = true → f7AP3 n x y z = 0 → x = y ∧ y = z

def setCard (M : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => if A x then 1 else 0) M

def pow7Digit (x e : Nat) : Nat :=
  ((x % 7) ^ (e % 7)) % 7

/-- Exact 29-term coefficient table of `1 - (u + 5*v + w)^6 mod 7`
    (expanded from the generator template placeholder `{arms_c1_7_str}`). -/
def C1_7 (a b c : Nat) : Nat :=
  match a % 7, b % 7, c % 7 with
  | 0, 0, 0 => 1
  | 0, 0, 6 => 6
  | 0, 1, 5 => 5
  | 0, 2, 4 => 3
  | 0, 3, 3 => 6
  | 0, 4, 2 => 5
  | 0, 5, 1 => 3
  | 0, 6, 0 => 6
  | 1, 0, 5 => 1
  | 1, 1, 4 => 4
  | 1, 2, 3 => 5
  | 1, 3, 2 => 4
  | 1, 4, 1 => 3
  | 1, 5, 0 => 3
  | 2, 0, 4 => 6
  | 2, 1, 3 => 1
  | 2, 2, 2 => 4
  | 2, 3, 1 => 4
  | 2, 4, 0 => 5
  | 3, 0, 3 => 1
  | 3, 1, 2 => 1
  | 3, 2, 1 => 5
  | 3, 3, 0 => 6
  | 4, 0, 2 => 6
  | 4, 1, 1 => 4
  | 4, 2, 0 => 3
  | 5, 0, 1 => 1
  | 5, 1, 0 => 5
  | 6, 0, 0 => 6
  | _, _, _ => 0

theorem C1_7_zero_of_deg_gt6_fin :
    ∀ a b c : Fin 7, 6 < a.val + b.val + c.val → C1_7 a.val b.val c.val = 0 := by
  decide

theorem C1_7_zero_of_deg_gt6 (a b c : Nat) (ha : a < 7) (hb : b < 7) (hc : c < 7)
    (hgt : 6 < a + b + c) : C1_7 a b c = 0 :=
  C1_7_zero_of_deg_gt6_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hgt

/-- Exact verification of `1 - (u + 5v + w)^6 ≡ δ_0(u + 5v + w) (mod 7)` over all 343 triples by pure `decide`! -/
theorem C1_7_sum_eq_delta_fin :
    ∀ u v w : Fin 7,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        C1_7 a b c * pow7Digit u.val a * pow7Digit v.val b * pow7Digit w.val c) 7) 7) 7 % 7 =
      if (u.val + 5 * v.val + w.val) % 7 = 0 then 1 else 0 := by
  decide

theorem C1_7_sum_eq_delta (u v w : Nat) :
    finSum (fun a => finSum (fun b => finSum (fun c =>
      C1_7 a b c * pow7Digit u a * pow7Digit v b * pow7Digit w c) 7) 7) 7 % 7 =
    if (u + 5 * v + w) % 7 = 0 then 1 else 0 := by
  have h := C1_7_sum_eq_delta_fin ⟨u % 7, Nat.mod_lt u (by omega)⟩
    ⟨v % 7, Nat.mod_lt v (by omega)⟩ ⟨w % 7, Nat.mod_lt w (by omega)⟩
  have hpow : ∀ x e, pow7Digit (x % 7) e = pow7Digit x e := fun x e => by
    unfold pow7Digit
    rw [Nat.mod_mod]
  have hsum : (u % 7 + 5 * (v % 7) + w % 7) % 7 = (u + 5 * v + w) % 7 := by omega
  simp only [hpow, hsum] at h
  exact h

def deg7 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => a % 7 + deg7 n (a / 7)

def monomVal7 : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, a, x => (pow7Digit x (a % 7) * monomVal7 n (a / 7) (x / 7)) % 7

def coeffN7 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, a, b, c => (C1_7 (a % 7) (b % 7) (c % 7) * coeffN7 n (a / 7) (b / 7) (c / 7)) % 7

theorem coeffN7_zero_of_deg_gt :
    ∀ n a b c, 6 * n < deg7 n a + deg7 n b + deg7 n c → coeffN7 n a b c = 0
  | 0, _, _, _, h => by simp [deg7] at h
  | n + 1, a, b, c, h => by
    simp only [deg7] at h
    simp only [coeffN7]
    by_cases h1 : 6 < a % 7 + b % 7 + c % 7
    · rw [C1_7_zero_of_deg_gt6 (a % 7) (b % 7) (c % 7)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1]
      simp
    · rw [coeffN7_zero_of_deg_gt n (a / 7) (b / 7) (c / 7) (by omega)]
      simp

theorem finSum_base7_split (g : Nat → Nat) :
    ∀ m, finSum g (7 * m) = finSum (fun r => finSum (fun q => g (r + 7 * q)) m) 7
  | 0 => by simp [finSum]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [finSum]
    rw [finSum_base7_split g m]
    simp only [finSum]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1' : 1 + 7 * m = 7 * m + 1 := by omega
    have h2' : 2 + 7 * m = 7 * m + 2 := by omega
    have h3' : 3 + 7 * m = 7 * m + 3 := by omega
    have h4' : 4 + 7 * m = 7 * m + 4 := by omega
    have h5' : 5 + 7 * m = 7 * m + 5 := by omega
    have h6' : 6 + 7 * m = 7 * m + 6 := by omega
    rw [h0, h1', h2', h3', h4', h5', h6']
    omega

theorem prod_indicator_eq_monom_sum_7 :
    ∀ n x y z,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        coeffN7 n a b c * monomVal7 n a x * monomVal7 n b y * monomVal7 n c z) (7 ^ n)) (7 ^ n)) (7 ^ n) % 7 =
      if f7AP3 n x y z = 0 then 1 else 0
  | 0, _, _, _ => by simp [finSum, coeffN7, monomVal7, f7AP3]
  | n + 1, x, y, z => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    have hfac :
        finSum (fun a => finSum (fun b => finSum (fun c =>
          coeffN7 (n + 1) a b c * monomVal7 (n + 1) a x * monomVal7 (n + 1) b y * monomVal7 (n + 1) c z)
          (7 ^ (n + 1))) (7 ^ (n + 1))) (7 ^ (n + 1)) % 7 =
        (finSum (fun ra => finSum (fun rb => finSum (fun rc =>
          C1_7 ra rb rc * pow7Digit x ra * pow7Digit y rb * pow7Digit z rc) 7) 7) 7 *
         finSum (fun qa => finSum (fun qb => finSum (fun qc =>
          coeffN7 n qa qb qc * monomVal7 n qa (x / 7) * monomVal7 n qb (y / 7) * monomVal7 n qc (z / 7))
          (7 ^ n)) (7 ^ n)) (7 ^ n)) % 7 := by
      rw [h7, finSum_base7_split]
      have hmid : ∀ ra, ra < 7 →
          finSum (fun qa => finSum (fun b => finSum (fun c =>
            coeffN7 (n + 1) (ra + 7 * qa) b c * monomVal7 (n + 1) (ra + 7 * qa) x *
            monomVal7 (n + 1) b y * monomVal7 (n + 1) c z) (7 * 7 ^ n)) (7 * 7 ^ n)) (7 ^ n) % 7 =
          (finSum (fun rb => finSum (fun rc => C1_7 ra rb rc * pow7Digit x ra * pow7Digit y rb * pow7Digit z rc) 7) 7 *
           finSum (fun qa => finSum (fun qb => finSum (fun qc =>
            coeffN7 n qa qb qc * monomVal7 n qa (x / 7) * monomVal7 n qb (y / 7) * monomVal7 n qc (z / 7))
            (7 ^ n)) (7 ^ n)) (7 ^ n)) % 7 := by
        intro ra hra
        have hstep_b : ∀ qa, qa < 7 ^ n →
            finSum (fun b => finSum (fun c =>
              coeffN7 (n + 1) (ra + 7 * qa) b c * monomVal7 (n + 1) (ra + 7 * qa) x *
              monomVal7 (n + 1) b y * monomVal7 (n + 1) c z) (7 * 7 ^ n)) (7 * 7 ^ n) % 7 =
            (finSum (fun rb => finSum (fun rc => C1_7 ra rb rc * pow7Digit x ra * pow7Digit y rb * pow7Digit z rc) 7) 7 *
             finSum (fun qb => finSum (fun qc =>
              coeffN7 n qa qb qc * monomVal7 n qa (x / 7) * monomVal7 n qb (y / 7) * monomVal7 n qc (z / 7))
              (7 ^ n)) (7 ^ n)) % 7 := by
          intro qa _
          rw [finSum_base7_split]
          have hstep_rb : ∀ rb, rb < 7 →
              finSum (fun qb => finSum (fun c =>
                coeffN7 (n + 1) (ra + 7 * qa) (rb + 7 * qb) c * monomVal7 (n + 1) (ra + 7 * qa) x *
                monomVal7 (n + 1) (rb + 7 * qb) y * monomVal7 (n + 1) c z) (7 * 7 ^ n)) (7 ^ n) % 7 =
              (finSum (fun rc => C1_7 ra rb rc * pow7Digit x ra * pow7Digit y rb * pow7Digit z rc) 7 *
               finSum (fun qb => finSum (fun qc =>
                coeffN7 n qa qb qc * monomVal7 n qa (x / 7) * monomVal7 n qb (y / 7) * monomVal7 n qc (z / 7))
                (7 ^ n)) (7 ^ n)) % 7 := by
            intro rb hrb
            have hstep_qb : ∀ qb, qb < 7 ^ n →
                finSum (fun c =>
                  coeffN7 (n + 1) (ra + 7 * qa) (rb + 7 * qb) c * monomVal7 (n + 1) (ra + 7 * qa) x *
                  monomVal7 (n + 1) (rb + 7 * qb) y * monomVal7 (n + 1) c z) (7 * 7 ^ n) % 7 =
                (finSum (fun rc => C1_7 ra rb rc * pow7Digit x ra * pow7Digit y rb * pow7Digit z rc) 7 *
                 finSum (fun qc => coeffN7 n qa qb qc * monomVal7 n qa (x / 7) *
                   monomVal7 n qb (y / 7) * monomVal7 n qc (z / 7)) (7 ^ n)) % 7 := by
              intro qb _
              rw [finSum_base7_split, ← finSum_mul_right]
              apply finSum_mod7_congr 7
              intro rc hrc
              rw [← finSum_mul_left]
              apply finSum_mod7_congr (7 ^ n)
              intro qc _
              simp only [coeffN7, monomVal7]
              have hma : (ra + 7 * qa) % 7 = ra := by omega
              have hda : (ra + 7 * qa) / 7 = qa := by omega
              have hmb : (rb + 7 * qb) % 7 = rb := by omega
              have hdb : (rb + 7 * qb) / 7 = qb := by omega
              have hmc : (rc + 7 * qc) % 7 = rc := by omega
              have hdc : (rc + 7 * qc) / 7 = qc := by omega
              rw [hma, hda, hmb, hdb, hmc, hdc]
              have hstrip : ∀ a1 a2 a3 a4 : Nat,
                  ((a1 % 7) * (a2 % 7) * (a3 % 7) * (a4 % 7)) % 7 = (a1 * a2 * a3 * a4) % 7 := by
                intro a1 a2 a3 a4
                rw [Nat.mul_mod, Nat.mul_mod ((a1 % 7) * (a2 % 7)), Nat.mul_mod (a1 % 7),
                    Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod,
                    ← Nat.mul_mod a1 a2, ← Nat.mul_mod (a1 * a2) a3, ← Nat.mul_mod (a1 * a2 * a3) a4]
              rw [hstrip]
              congr 1
              grind
            rw [finSum_mod7_congr (7 ^ n) hstep_qb, ← finSum_mul_left]
          rw [finSum_mod7_congr 7 hstep_rb, ← finSum_mul_right]
        rw [finSum_mod7_congr (7 ^ n) hstep_b, ← finSum_mul_left]
      rw [finSum_mod7_congr 7 hmid, ← finSum_mul_right]
    rw [hfac, Nat.mul_mod, C1_7_sum_eq_delta x y z, prod_indicator_eq_monom_sum_7 n (x / 7) (y / 7) (z / 7)]
    simp only [f7AP3]
    by_cases hlow : (x + 5 * y + z) % 7 = 0
    · have h1 : (x % 7 + 5 * (y % 7) + z % 7) % 7 = 0 := by omega
      by_cases hhi : f7AP3 n (x / 7) (y / 7) (z / 7) = 0
      · simp [hlow, h1, hhi]
      · have hne : (x % 7 + 5 * (y % 7) + z % 7) % 7 + 7 * f7AP3 n (x / 7) (y / 7) (z / 7) ≠ 0 := by omega
        simp only [hlow, hhi, hne, ite_true, ite_false]
    · have hne : (x % 7 + 5 * (y % 7) + z % 7) % 7 + 7 * f7AP3 n (x / 7) (y / 7) (z / 7) ≠ 0 := by omega
      simp only [hlow, hne, ite_false, Nat.zero_mul]

/-- Exact degree cutoff `2 * n = 6 * n / 3` on `F_7^n`! -/
def lowDegList7 (n : Nat) : List Nat :=
  (List.range (7 ^ n)).filter (fun a => decide (deg7 n a <= 2 * n))

def heptanomialLowCard (n : Nat) : Nat :=
  (lowDegList7 n).length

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

/-- **MAIN THEOREM 1 (EXACT ELLENBERG-GIJSWIJT HEPTANOMIAL 3-AP BOUND ON `F_7^n`)**:
    `∀ n A, Is3APFree7 n A → setCard (7 ^ n) A <= 3 * heptanomialLowCard n`! -/
theorem ellenberg_gijswijt_f7_heptanomial_bound (n : Nat) (A : Nat → Bool) (hfree : Is3APFree7 n A) :
    setCard (7 ^ n) A <= 3 * heptanomialLowCard n := by
  let capL := (List.range (7 ^ n)).filter A
  have hcapL_len : capL.length = setCard (7 ^ n) A := by
    dsimp only [capL]
    unfold setCard
    have h := finSum_filter_eq (7 ^ n) A (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ q ihq => simp [finSum, ihq]
    rw [h1] at h
    exact h
  have hcapL_mem : ∀ i, i < capL.length → capL.getD i 0 < 7 ^ n ∧ A (capL.getD i 0) = true := by
    intro i hi
    have hget : capL.getD i 0 = capL[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hm := List.getElem_mem hi
    simp only [capL, List.mem_filter, List.mem_range] at hm
    exact hm
  have hcapL_inj := list_range_filter_nodup (7 ^ n) A
  let L := lowDegList7 n
  let r := L.length
  let isLow : Nat → Bool := fun a => decide (deg7 n a <= 2 * n)
  let pt : Nat → Nat := fun i => capL.getD i 0
  let T : Nat → Nat → Nat → Nat := fun i j k => if f7AP3 n (pt i) (pt j) (pt k) = 0 then 1 else 0
  let f1 : Nat → Nat → Nat := fun idx i => monomVal7 n (L.getD idx 0) (pt i)
  let g1 : Nat → Nat → Nat → Nat := fun idx j k =>
    finSum (fun b => finSum (fun c =>
      coeffN7 n (L.getD idx 0) b c * monomVal7 n b (pt j) * monomVal7 n c (pt k)) (7 ^ n)) (7 ^ n)
  let f2 : Nat → Nat → Nat := fun idx j => monomVal7 n (L.getD idx 0) (pt j)
  let g2 : Nat → Nat → Nat → Nat := fun idx i k =>
    finSum (fun a => finSum (fun c =>
      if !isLow a then coeffN7 n a (L.getD idx 0) c * monomVal7 n a (pt i) * monomVal7 n c (pt k) else 0)
      (7 ^ n)) (7 ^ n)
  let f3 : Nat → Nat → Nat := fun idx k => monomVal7 n (L.getD idx 0) (pt k)
  let g3 : Nat → Nat → Nat → Nat := fun idx i j =>
    finSum (fun a => finSum (fun b =>
      if !isLow a && !isLow b then coeffN7 n a b (L.getD idx 0) * monomVal7 n a (pt i) * monomVal7 n b (pt j) else 0)
      (7 ^ n)) (7 ^ n)
  have hsr := diagonal_tensor_slice_rank_lb_7 capL.length r r r T f1 g1 f2 g2 f3 g3
    (fun i j k hi hj hk => by
      dsimp only [T]
      have hmi := hcapL_mem i hi
      have hmj := hcapL_mem j hj
      have hmk := hcapL_mem k hk
      by_cases hsum : f7AP3 n (pt i) (pt j) (pt k) = 0
      · have heq := hfree (pt i) (pt j) (pt k) hmi.1 hmj.1 hmk.1 hmi.2 hmj.2 hmk.2 hsum
        rw [hsum]
        simp only [hcapL_inj i j hi hj heq.1, hcapL_inj j k hj hk heq.2, and_self, ite_true]
      · have hnot : ¬ (i = j ∧ j = k) := by
          intro ⟨h1, h2⟩
          subst h1
          subst h2
          exact hsum (f7AP3_diag n (pt i))
        simp only [hsum, hnot, ite_false])
    (fun i j k _ _ _ => by
      let F : Nat → Nat → Nat → Nat := fun a b c =>
        coeffN7 n a b c * monomVal7 n a (pt i) * monomVal7 n b (pt j) * monomVal7 n c (pt k)
      have hS1 : finSum (fun idx => f1 idx i * g1 idx j k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if isLow a then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
        have h1 := finSum_filter_eq (7 ^ n) isLow (fun a => monomVal7 n a (pt i) *
          finSum (fun b => finSum (fun c =>
            coeffN7 n a b c * monomVal7 n b (pt j) * monomVal7 n c (pt k)) (7 ^ n)) (7 ^ n))
        dsimp only at h1
        change finSum (fun idx => monomVal7 n (((List.range (7 ^ n)).filter isLow).getD idx 0) (pt i) *
          finSum (fun b => finSum (fun c =>
            coeffN7 n (((List.range (7 ^ n)).filter isLow).getD idx 0) b c *
            monomVal7 n b (pt j) * monomVal7 n c (pt k)) (7 ^ n)) (7 ^ n)) ((List.range (7 ^ n)).filter isLow).length = _
        rw [h1]
        apply finSum_congr (7 ^ n)
        intro a _
        cases isLow a
        · simp [finSum_zero]
        · simp only [ite_true]
          rw [← finSum_mul_left]
          apply finSum_congr (7 ^ n)
          intro b _
          rw [← finSum_mul_left]
          apply finSum_congr (7 ^ n)
          intro c _
          dsimp only [F]
          grind
      have hS2 : finSum (fun idx => f2 idx j * g2 idx i k) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && isLow b then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
        have h2 := finSum_filter_eq (7 ^ n) isLow (fun b => monomVal7 n b (pt j) *
          finSum (fun a => finSum (fun c =>
            if !isLow a then coeffN7 n a b c * monomVal7 n a (pt i) * monomVal7 n c (pt k) else 0)
            (7 ^ n)) (7 ^ n))
        dsimp only at h2
        change finSum (fun idx => monomVal7 n (((List.range (7 ^ n)).filter isLow).getD idx 0) (pt j) *
          finSum (fun a => finSum (fun c =>
            if !isLow a then coeffN7 n a (((List.range (7 ^ n)).filter isLow).getD idx 0) c *
            monomVal7 n a (pt i) * monomVal7 n c (pt k) else 0)
            (7 ^ n)) (7 ^ n)) ((List.range (7 ^ n)).filter isLow).length = _
        rw [h2]
        have hre : finSum (fun b => if isLow b then monomVal7 n b (pt j) *
            finSum (fun a => finSum (fun c =>
              if !isLow a then coeffN7 n a b c * monomVal7 n a (pt i) * monomVal7 n c (pt k) else 0)
              (7 ^ n)) (7 ^ n) else 0) (7 ^ n) =
            finSum (fun b => finSum (fun a => finSum (fun c =>
              if !isLow a && isLow b then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
          apply finSum_congr (7 ^ n)
          intro b _
          cases isLow b
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (7 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (7 ^ n)
            intro c _
            cases !isLow a <;> simp [F] <;> grind
        rw [hre, finSum_swap]
      have hS3 : finSum (fun idx => f3 idx k * g3 idx i j) r =
                 finSum (fun a => finSum (fun b => finSum (fun c =>
                   if !isLow a && !isLow b && isLow c then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
        have h3 := finSum_filter_eq (7 ^ n) isLow (fun c => monomVal7 n c (pt k) *
          finSum (fun a => finSum (fun b =>
            if !isLow a && !isLow b then coeffN7 n a b c * monomVal7 n a (pt i) * monomVal7 n b (pt j) else 0)
            (7 ^ n)) (7 ^ n))
        dsimp only at h3
        change finSum (fun idx => monomVal7 n (((List.range (7 ^ n)).filter isLow).getD idx 0) (pt k) *
          finSum (fun a => finSum (fun b =>
            if !isLow a && !isLow b then coeffN7 n a b (((List.range (7 ^ n)).filter isLow).getD idx 0) *
            monomVal7 n a (pt i) * monomVal7 n b (pt j) else 0)
            (7 ^ n)) (7 ^ n)) ((List.range (7 ^ n)).filter isLow).length = _
        rw [h3]
        have hre : finSum (fun c => if isLow c then monomVal7 n c (pt k) *
            finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b then coeffN7 n a b c * monomVal7 n a (pt i) * monomVal7 n b (pt j) else 0)
              (7 ^ n)) (7 ^ n) else 0) (7 ^ n) =
            finSum (fun c => finSum (fun a => finSum (fun b =>
              if !isLow a && !isLow b && isLow c then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
          apply finSum_congr (7 ^ n)
          intro c _
          cases isLow c
          · simp [finSum_zero]
          · simp only [ite_true, Bool.and_true]
            rw [← finSum_mul_left]
            apply finSum_congr (7 ^ n)
            intro a _
            rw [← finSum_mul_left]
            apply finSum_congr (7 ^ n)
            intro b _
            cases (!isLow a && !isLow b) <;> simp [F] <;> grind
        rw [hre, finSum_swap]
        apply finSum_congr (7 ^ n)
        intro a _
        rw [finSum_swap]
      rw [hS1, hS2, hS3, ← finSum_add, ← finSum_add]
      have hmerge :
          finSum (fun a =>
            finSum (fun b => finSum (fun c => if isLow a then F a b c else 0) (7 ^ n)) (7 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && isLow b then F a b c else 0) (7 ^ n)) (7 ^ n) +
            finSum (fun b => finSum (fun c => if !isLow a && !isLow b && isLow c then F a b c else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) =
          finSum (fun a => finSum (fun b => finSum (fun c => F a b c) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
        apply finSum_congr (7 ^ n)
        intro a _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (7 ^ n)
        intro b _
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr (7 ^ n)
        intro c _
        cases ha : isLow a
        · cases hb : isLow b
          · cases hc : isLow c
            · dsimp only [isLow] at ha hb hc
              have hda : 2 * n < deg7 n a := by simp at ha; exact ha
              have hdb : 2 * n < deg7 n b := by simp at hb; exact hb
              have hdc : 2 * n < deg7 n c := by simp at hc; exact hc
              simp [F, coeffN7_zero_of_deg_gt n a b c (by omega)]
            · simp
          · simp
        · simp
      rw [hmerge, prod_indicator_eq_monom_sum_7 n (pt i) (pt j) (pt k)]
      dsimp only [T]
      split <;> simp)
  rw [hcapL_len] at hsr
  dsimp only [r, L] at hsr
  unfold heptanomialLowCard
  omega

/-! ### Part 5: Exact Power-1 Rational Chernoff Exponential Bounds on `F_7^n` (`|A| <= 3 * 6.15625^n`) -/

theorem deg7_le_6n : ∀ n a, deg7 n a <= 6 * n
  | 0, _ => by simp [deg7]
  | n + 1, a => by
    simp only [deg7]
    have ih := deg7_le_6n n (a / 7)
    omega

def genPoly7 (p q : Nat) : Nat :=
  q ^ 6 + p * q ^ 5 + p ^ 2 * q ^ 4 + p ^ 3 * q ^ 3 + p ^ 4 * q ^ 2 + p ^ 5 * q + p ^ 6

theorem chernoff_gen_sum_7 (p q : Nat) :
    ∀ n, finSum (fun a => p ^ deg7 n a * q ^ (6 * n - deg7 n a)) (7 ^ n) = (genPoly7 p q) ^ n
  | 0 => by simp [finSum, deg7]
  | n + 1 => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, finSum_base7_split]
    simp only [finSum]
    rw [Nat.zero_add]
    have hbr : ∀ r, r < 7 →
        finSum (fun qa => p ^ deg7 (n + 1) (r + 7 * qa) * q ^ (6 * (n + 1) - deg7 (n + 1) (r + 7 * qa))) (7 ^ n) =
        (p ^ r * q ^ (6 - r)) * finSum (fun qa => p ^ deg7 n qa * q ^ (6 * n - deg7 n qa)) (7 ^ n) := by
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_congr (7 ^ n)
      intro qa _
      simp only [deg7]
      have hm : (r + 7 * qa) % 7 = r := by omega
      have hd : (r + 7 * qa) / 7 = qa := by omega
      rw [hm, hd, Nat.pow_add]
      have hle := deg7_le_6n n qa
      have hexp : 6 * (n + 1) - (r + deg7 n qa) = (6 - r) + (6 * n - deg7 n qa) := by omega
      rw [hexp, Nat.pow_add]
      grind
    rw [hbr 0 (by omega), hbr 1 (by omega), hbr 2 (by omega), hbr 3 (by omega),
        hbr 4 (by omega), hbr 5 (by omega), hbr 6 (by omega), chernoff_gen_sum_7 p q n, Nat.pow_succ]
    unfold genPoly7
    grind

/-- **EXACT POWER-1 CHERNOFF EXPONENTIAL WRAPPER ON `F_7^n`** (no cubing needed since `6*n/3 = 2*n`!):
    `(p^2 * q^4)^n * |A| <= 3 * (genPoly7 p q)^n`! -/
theorem ellenberg_gijswijt_f7_exp_general (n p q : Nat) (A : Nat → Bool)
    (hpq : p <= q) (hfree : Is3APFree7 n A) :
    (p ^ 2 * q ^ 4) ^ n * setCard (7 ^ n) A <= 3 * (genPoly7 p q) ^ n := by
  have htr := ellenberg_gijswijt_f7_heptanomial_bound n A hfree
  have hcard_eq : heptanomialLowCard n = finSum (fun a => if deg7 n a <= 2 * n then 1 else 0) (7 ^ n) := by
    unfold heptanomialLowCard lowDegList7
    have h := finSum_filter_eq (7 ^ n) (fun a => decide (deg7 n a <= 2 * n)) (fun _ => 1)
    dsimp only at h
    have h1 : ∀ m, finSum (fun _ => 1) m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => simp [finSum, ihr]
    rw [h1] at h
    rw [h]
    apply finSum_congr (7 ^ n)
    intro a _
    by_cases hle : deg7 n a <= 2 * n <;> simp [hle]
  have hch : heptanomialLowCard n * (p ^ (2 * n) * q ^ (4 * n)) <= (genPoly7 p q) ^ n := by
    rw [hcard_eq, ← finSum_mul_right, ← chernoff_gen_sum_7 p q n]
    apply finSum_mono (7 ^ n)
    intro a _
    by_cases hle : deg7 n a <= 2 * n
    · simp only [hle, ite_true, Nat.one_mul]
      let k := deg7 n a
      have hd1 : 2 * n = k + (2 * n - k) := by omega
      have hd2 : 6 * n - k = (2 * n - k) + 4 * n := by omega
      have hpow := Nat.pow_le_pow_left hpq (2 * n - k)
      change p ^ (2 * n) * q ^ (4 * n) <= p ^ k * q ^ (6 * n - k)
      conv => lhs; rw [hd1, Nat.pow_add]
      conv => rhs; rw [hd2, Nat.pow_add]
      have hr1 : p ^ k * p ^ (2 * n - k) * q ^ (4 * n) = p ^ k * q ^ (4 * n) * p ^ (2 * n - k) := by grind
      have hr2 : p ^ k * (q ^ (2 * n - k) * q ^ (4 * n)) = p ^ k * q ^ (4 * n) * q ^ (2 * n - k) := by grind
      rw [hr1, hr2]
      exact Nat.mul_le_mul_left _ hpow
    · simp [hle]
  have hpow_eq : (p ^ 2 * q ^ 4) ^ n = p ^ (2 * n) * q ^ (4 * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [hpow_eq]
  calc
    (p ^ (2 * n) * q ^ (4 * n)) * setCard (7 ^ n) A
        <= (p ^ (2 * n) * q ^ (4 * n)) * (3 * heptanomialLowCard n) := Nat.mul_le_mul_left _ htr
    _   = 3 * (heptanomialLowCard n * (p ^ (2 * n) * q ^ (4 * n))) := by grind
    _   <= 3 * (genPoly7 p q) ^ n := Nat.mul_le_mul_left 3 hch

/-- **MAIN THEOREM 2A (CLEAN POWER-1 EXPONENTIAL BOUND ON `F_7^n` AT `(3, 4)` — `|A| <= 3 * 6.16190^n`)**: -/
theorem ellenberg_gijswijt_f7_exp_3_4 (n : Nat) (A : Nat → Bool) (hfree : Is3APFree7 n A) :
    2304 ^ n * setCard (7 ^ n) A <= 3 * 14197 ^ n :=
  ellenberg_gijswijt_f7_exp_general n 3 4 A (by omega) hfree

/-- **MAIN THEOREM 2B (NEAR-OPTIMAL POWER-1 EXPONENTIAL BOUND ON `F_7^n` AT `(10, 13)` — `|A| <= 3 * 6.15625^n`)**: -/
theorem ellenberg_gijswijt_f7_exp_10_13 (n : Nat) (A : Nat → Bool) (hfree : Is3APFree7 n A) :
    2856100 ^ n * setCard (7 ^ n) A <= 3 * 17582839 ^ n :=
  ellenberg_gijswijt_f7_exp_general n 10 13 A (by omega) hfree

/-! ### Part 6: Supplementary Audit, Nonvacuity, and Sharpness Checks -/

/-- Confirms that `C1_7` has exactly 29 nonzero coefficients over `{0..6}^3`. -/
theorem C1_7_support_card :
    finSum (fun a => finSum (fun b => finSum (fun c =>
      if C1_7 a b c != 0 then 1 else 0) 7) 7) 7 = 29 := by
  decide

/-- Confirms that evaluating `C1_7` equals `1 - (u + 5*v + w)^6 (mod 7)` identically on `(Fin 7)^3`. -/
theorem C1_7_eval_eq_one_sub_pow6 :
    ∀ u v w : Fin 7,
      finSum (fun a => finSum (fun b => finSum (fun c =>
        C1_7 a b c * pow7Digit u.val a * pow7Digit v.val b * pow7Digit w.val c) 7) 7) 7 % 7 =
      (1 + 6 * (u.val + 5 * v.val + w.val) ^ 6) % 7 := by
  intro u v w
  rw [C1_7_sum_eq_delta_fin u v w]
  have hf : ∀ x : Fin 7, (if x.val = 0 then 1 else 0) = (1 + 6 * x.val ^ 6) % 7 := by decide
  have hlt : (u.val + 5 * v.val + w.val) % 7 < 7 := Nat.mod_lt _ (by omega)
  have h1 := hf ⟨(u.val + 5 * v.val + w.val) % 7, hlt⟩
  have hpow : (((u.val + 5 * v.val + w.val) % 7) ^ 6) % 7 = ((u.val + 5 * v.val + w.val) ^ 6) % 7 := by
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  have hmod : (1 + 6 * ((u.val + 5 * v.val + w.val) % 7) ^ 6) % 7 =
      (1 + 6 * (u.val + 5 * v.val + w.val) ^ 6) % 7 := by
    rw [Nat.add_mod, Nat.mul_mod 6, hpow, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, hmod]

/-- Confirms strict exponential decay below `7^n` for both `(3, 4)` and `(10, 13)`,
    their exact decimal upper bounds (`< 6.16190` and `< 6.15625`), and that `(10, 13)`
    strictly improves `(3, 4)`. -/
theorem ellenberg_gijswijt_f7_bases_lt_seven :
    14197 < 2304 * 7 ∧
    17582839 < 2856100 * 7 ∧
    14197 * 100000 < 616190 * 2304 ∧
    17582839 * 100000 < 615625 * 2856100 ∧
    17582839 * 2304 < 14197 * 2856100 := by
  decide

/-- Membership indicator of the 3-AP-free product cube `{0, 1, 3}^n ⊆ F_7^n`. -/
def is013Digit : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => (decide (x % 7 = 0) || decide (x % 7 = 1) || decide (x % 7 = 3)) && is013Digit n (x / 7)

/-- Nonvacuity of `Is3APFree7`: for every `n : Nat`, `{0, 1, 3}^n ⊆ F_7^n` is
    3-AP-free of exact cardinality `3^n`. -/
theorem nonvacuity_is3APFree7_cube (n : Nat) :
    Is3APFree7 n (is013Digit n) ∧ setCard (7 ^ n) (is013Digit n) = 3 ^ n := by
  constructor
  · intro x y z hx hy hz hAx hAy hAz hsum
    have haux : ∀ m u v w, u < 7 ^ m → v < 7 ^ m → w < 7 ^ m →
        is013Digit m u = true → is013Digit m v = true → is013Digit m w = true →
        f7AP3 m u v w = 0 → u = v ∧ v = w := by
      intro m
      induction m with
      | zero =>
        intro u v w hu hv hw _ _ _ _
        simp at hu hv hw
        omega
      | succ q ihq =>
        intro u v w hu hv hw hbu hbv hbw hs
        simp only [is013Digit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbu hbv hbw
        simp only [f7AP3] at hs
        have h7q : 7 ^ (q + 1) = 7 * 7 ^ q := by rw [Nat.pow_succ]; omega
        have hlow0 : (u % 7 + 5 * (v % 7) + w % 7) % 7 = 0 := by omega
        have hhi0 : f7AP3 q (u / 7) (v / 7) (w / 7) = 0 := by omega
        have hdig : u % 7 = v % 7 ∧ v % 7 = w % 7 := by omega
        have hrec := ihq (u / 7) (v / 7) (w / 7) (by omega) (by omega) (by omega)
          hbu.2 hbv.2 hbw.2 hhi0
        omega
    exact haux n x y z hx hy hz hAx hAy hAz hsum
  · unfold setCard
    induction n with
    | zero => simp [finSum, is013Digit]
    | succ q ihq =>
      have h7 : 7 ^ (q + 1) = 7 * 7 ^ q := by rw [Nat.pow_succ]; omega
      rw [h7, finSum_base7_split]
      simp only [finSum]
      rw [Nat.zero_add]
      have hbr_in : ∀ r, (r = 0 ∨ r = 1 ∨ r = 3) →
          finSum (fun t => if is013Digit (q + 1) (r + 7 * t) = true then 1 else 0) (7 ^ q) =
          finSum (fun t => if is013Digit q t = true then 1 else 0) (7 ^ q) := by
        intro r hr
        apply finSum_congr (7 ^ q)
        intro t _
        have hm : (r + 7 * t) % 7 = r := by omega
        have hd : (r + 7 * t) / 7 = t := by omega
        rcases hr with rfl | rfl | rfl <;> simp [is013Digit, hm, hd]
      have hbr_out : ∀ r, (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) →
          finSum (fun t => if is013Digit (q + 1) (r + 7 * t) = true then 1 else 0) (7 ^ q) = 0 := by
        intro r hr
        calc finSum (fun t => if is013Digit (q + 1) (r + 7 * t) = true then 1 else 0) (7 ^ q)
            = finSum (fun _ => 0) (7 ^ q) := finSum_congr (7 ^ q) (fun t _ => by
                have hm : (r + 7 * t) % 7 = r := by omega
                rcases hr with rfl | rfl | rfl | rfl <;> simp [is013Digit, hm])
          _ = 0 := finSum_zero (7 ^ q)
      rw [hbr_in 0 (Or.inl rfl), hbr_in 1 (Or.inr (Or.inl rfl)),
          hbr_out 2 (Or.inl rfl), hbr_in 3 (Or.inr (Or.inr rfl)),
          hbr_out 4 (Or.inr (Or.inl rfl)), hbr_out 5 (Or.inr (Or.inr (Or.inl rfl))),
          hbr_out 6 (Or.inr (Or.inr (Or.inr rfl))), ihq, Nat.pow_succ]
      omega

/-- Nonvacuity and tightness of `diagonal_tensor_slice_rank_lb_7`: for every `M : Nat`,
    the identity diagonal 3-tensor satisfies both `hdiag` and `hdecomp` mod 7 with
    `(r1, r2, r3) = (M, 0, 0)`. -/
theorem nonvacuity_diagonal_tensor_slice_rank_lb_7 (M : Nat) :
    ∃ (T : Nat → Nat → Nat → Nat)
      (f1 : Nat → Nat → Nat) (g1 : Nat → Nat → Nat → Nat)
      (f2 : Nat → Nat → Nat) (g2 : Nat → Nat → Nat → Nat)
      (f3 : Nat → Nat → Nat) (g3 : Nat → Nat → Nat → Nat),
      (∀ x y z, x < M → y < M → z < M → T x y z % 7 = if x = y ∧ y = z then 1 else 0) ∧
      (∀ x y z, x < M → y < M → z < M →
        T x y z % 7 = (finSum (fun i => f1 i x * g1 i y z) M +
                       finSum (fun j => f2 j y * g2 j x z) 0 +
                       finSum (fun k => f3 k z * g3 k x y) 0) % 7) := by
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

end Erdos142.EllenbergGijswijtF7
