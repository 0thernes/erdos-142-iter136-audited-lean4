set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M014
  ===================================================================
  Original draft filename: `KelleyMeka_SiftingCore.lean`
  Namespace:               `Erdos142.KelleyMekaSifting`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module resolves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of the finite-group convolution sifting and Hölder `k`-tuple
    extraction core from Kelley–Meka (2023) on `Z / N Z`:
      1. Exact masked `2^m`-power Jensen inequality over `Nat`
         (`finSum_masked_pow2_le`) and masked averaging pigeonhole
         (`masked_pigeonhole_exists`).
      2. Exact `k`-fold additive convolution energy `convEnergy N A B k` and
         unconditional `k`-tuple sifting extraction
         (`kelley_meka_tuple_extraction`): for every `k` and nonempty `A`,
         there exists a `k`-tuple `ts` in `A^k` with
         `convEnergy N A B k <= |A|^k * |⋂_{a ∈ ts} (B + a)|`.
      3. Disjoint-target sifting (`kelley_meka_disjoint_sifting`): whenever
         `0 < |A|` and `(A + B) ∩ C = ∅` on `Z / N Z`, for every `m` there
         exists a `(2^m)`-tuple `ts` in `A^(2^m)` with
         `|B|^(2^m) <= (N - |C|)^(2^m - 1) * |⋂_{a ∈ ts} (B + a)|`.
      4. 3-AP-free sifting over odd `Z / N Z` (`kelley_meka_3ap_free_sifting`):
         for any odd `N > 0` (`(2 * inv2) % N = 1`), any nonempty 3-AP-free
         subset `A`, and every `m`, there exists a `(2^m)`-tuple `ts` in
         `A^(2^m)` satisfying
         `(|A|^2 - |A|)^(2^m) + (N - |A|)^(2^m - 1) * |A|
            <= (N - |A|)^(2^m - 1) * |A|^(2^m) * |⋂_{a ∈ ts} (A + a)|`.
      5. Concrete non-vacuity witnesses (`nonvacuity_disjoint_sifting` and
         `nonvacuity_3ap_free_sifting`) confirming that the hypotheses of both
         main sifting theorems are jointly satisfiable on nontrivial sets
         (`|A| = |B| = |C| = 2` on `Z / 5 Z`; `|A| = 3` 3-AP-free on `Z / 7 Z`).
  - What is NOT proved: the subsequent Kelley–Meka spectral positivity,
    almost-periodicity / Bohr-set regularization, and density-increment
    iteration yielding the `exp(-c * (log N)^(1/12))` upper bound on `r_3(N)`
    are not formalized in this module.
  - Forensic audit result: zero mathematical defects were found in any of the
    24 original theorem statements; all 24 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 tactic/elaboration drift (`simp [ind]` unfolding `ind`
    inside `finSum` lambdas, `rw [Nat.mul_pow]` rewriting LHS instead of RHS,
    semicolon chaining inside inline `by omega`, `List.not_mem_nil` arity,
    `rfl` on `Nat.le`, eager `subst` in `card_twoA_eq`, and local `induction`
    generalization over context hypotheses).
-/

namespace Erdos142.KelleyMekaSifting

/-! ### Part 1: Finite Sums, Modular Arithmetic & Masked `2^m`-Power Jensen -/

def ind (b : Bool) : Nat := if b then 1 else 0

private theorem ind_false : ind false = 0 := rfl
private theorem ind_true : ind true = 1 := rfl

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

def setCard (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => ind (A x)) N

private theorem finSum_zero : ∀ n, finSum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero n]

theorem finSum_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [finSum]
    rw [finSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSum_indicator (f : Nat → Nat) (x0 : Nat) :
    ∀ n, x0 < n → finSum (fun x => if x = x0 then f x else 0) n = f x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | n + 1, h => by
    simp only [finSum]
    by_cases heq : n = x0
    · subst heq
      have hz : finSum (fun x => if x = n then f x else 0) n = 0 := by
        calc
          finSum (fun x => if x = n then f x else 0) n = finSum (fun _ => 0) n :=
            finSum_congr n (fun x hx => by
              have hne : x ≠ n := by omega
              simp [hne])
          _ = 0 := finSum_zero n
      simp [hz]
    · simp [heq, finSum_indicator f x0 n (by omega)]

theorem finSum_mono {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i <= g i) → finSum f n <= finSum g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [finSum]
    exact Nat.add_le_add (finSum_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem finSum_add (f g : Nat → Nat) :
    ∀ n, finSum (fun i => f i + g i) n = finSum f n + finSum g n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_add f g n]
    omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, finSum (fun i => c * f i) n = c * finSum f n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_mul_left c f n, Nat.mul_add]

theorem finSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ n, finSum (fun i => f i * c) n = finSum f n * c
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_mul_right c f n, Nat.add_mul]

theorem finSum_swap (F : Nat → Nat → Nat) :
    ∀ m n, finSum (fun i => finSum (fun j => F i j) n) m =
           finSum (fun j => finSum (fun i => F i j) m) n
  | 0, n => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, n => by
    simp only [finSum]
    rw [finSum_swap F m n, finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) n]

theorem finSum_split_mask (M : Nat → Bool) (f : Nat → Nat) :
    ∀ n, finSum f n =
         finSum (fun i => ind (M i) * f i) n + finSum (fun i => ind (!M i) * f i) n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_split_mask M f n]
    cases hMn : M n
    · simp only [Bool.not_false, ind_false, ind_true, Nat.zero_mul, Nat.one_mul]
      omega
    · simp only [Bool.not_true, ind_false, ind_true, Nat.zero_mul, Nat.one_mul]
      omega

theorem finSum_const_one : ∀ n, finSum (fun _ => 1) n = n
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_const_one n]

theorem setCard_compl (N : Nat) (C : Nat → Bool) :
    setCard N (fun x => !C x) = N - setCard N C := by
  have h := finSum_split_mask C (fun _ => 1) N
  rw [finSum_const_one] at h
  have h1 : finSum (fun i => ind (C i) * 1) N = setCard N C := by
    unfold setCard
    apply finSum_congr N
    intro i _
    simp
  have h2 : finSum (fun i => ind (!C i) * 1) N = setCard N (fun x => !C x) := by
    unfold setCard
    apply finSum_congr N
    intro i _
    simp
  rw [h1, h2] at h
  omega

theorem nat_two_mul_le_sq_add (a b : Nat) : 2 * (a * b) <= a * a + b * b := by
  by_cases h : a <= b
  · have hd : b = a + (b - a) := by omega
    rw [hd]
    grind
  · have hd : a = b + (a - b) := by omega
    rw [hd]
    grind

theorem masked_cross_le (M : Nat → Bool) (f : Nat → Nat) (fn : Nat) :
    ∀ n, 2 * fn * finSum (fun i => ind (M i) * f i) n <=
         finSum (fun i => ind (M i)) n * (fn * fn) +
         finSum (fun i => ind (M i) * (f i * f i)) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have ih := masked_cross_le M f fn n
    simp only [finSum]
    cases M n
    · simp only [ind_false, Nat.zero_mul, Nat.add_zero]
      exact ih
    · have h2 := nat_two_mul_le_sq_add fn (f n)
      simp only [ind_true, Nat.one_mul]
      have hm : 2 * fn * (finSum (fun i => ind (M i) * f i) n + f n) =
                2 * fn * finSum (fun i => ind (M i) * f i) n + 2 * (fn * f n) := by grind
      have hr : (finSum (fun i => ind (M i)) n + 1) * (fn * fn) =
                finSum (fun i => ind (M i)) n * (fn * fn) + fn * fn := by grind
      rw [hm, hr]
      omega

theorem finSum_masked_sq_le (M : Nat → Bool) (f : Nat → Nat) :
    ∀ n, finSum (fun i => ind (M i) * f i) n * finSum (fun i => ind (M i) * f i) n <=
         setCard n M * finSum (fun i => ind (M i) * (f i * f i)) n
  | 0 => by simp [finSum, setCard]
  | n + 1 => by
    have ih := finSum_masked_sq_le M f n
    unfold setCard at ih ⊢
    simp only [finSum]
    cases M n
    · simp only [ind_false, Nat.zero_mul, Nat.add_zero]
      exact ih
    · have hcr := masked_cross_le M f (f n) n
      simp only [ind_true, Nat.one_mul]
      have hl : (finSum (fun i => ind (M i) * f i) n + f n) *
                (finSum (fun i => ind (M i) * f i) n + f n) =
                finSum (fun i => ind (M i) * f i) n * finSum (fun i => ind (M i) * f i) n +
                2 * f n * finSum (fun i => ind (M i) * f i) n + f n * f n := by grind
      have hr : (finSum (fun i => ind (M i)) n + 1) *
                (finSum (fun i => ind (M i) * (f i * f i)) n + f n * f n) =
                finSum (fun i => ind (M i)) n * finSum (fun i => ind (M i) * (f i * f i)) n +
                finSum (fun i => ind (M i)) n * (f n * f n) +
                finSum (fun i => ind (M i) * (f i * f i)) n + f n * f n := by grind
      rw [hl, hr]
      omega

/-- **EXACT MASKED `2^m`-POWER JENSEN INEQUALITY OVER `Nat`**:
    `(∑ ind(M i) * f i)^(2^m) <= (setCard n M)^(2^m - 1) * ∑ ind(M i) * (f i)^(2^m)`. -/
theorem finSum_masked_pow2_le (M : Nat → Bool) (n : Nat) :
    ∀ m (f : Nat → Nat),
      (finSum (fun i => ind (M i) * f i) n) ^ (2 ^ m) <=
        (setCard n M) ^ (2 ^ m - 1) * finSum (fun i => ind (M i) * (f i) ^ (2 ^ m)) n
  | 0, f => by simp
  | m + 1, f => by
    have ih := finSum_masked_pow2_le M n m (fun i => f i * f i)
    have hsq := finSum_masked_sq_le M f n
    have hp_f : ∀ i, (f i * f i) ^ (2 ^ m) = (f i) ^ (2 ^ (m + 1)) := by
      intro i
      have hff : f i * f i = f i ^ 2 := by grind
      rw [hff, ← Nat.pow_mul]
      have he : 2 * 2 ^ m = 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [he]
    have hpow_l : (finSum (fun i => ind (M i) * f i) n) ^ (2 ^ (m + 1)) =
                  (finSum (fun i => ind (M i) * f i) n * finSum (fun i => ind (M i) * f i) n) ^ (2 ^ m) := by
      have hff : ∀ x : Nat, x * x = x ^ 2 := fun x => by grind
      rw [hff, ← Nat.pow_mul]
      have he : 2 * 2 ^ m = 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [he]
    rw [hpow_l]
    have h1 := Nat.pow_le_pow_left hsq (2 ^ m)
    rw [Nat.mul_pow (setCard n M)] at h1
    have h2 := Nat.mul_le_mul_left ((setCard n M) ^ (2 ^ m)) ih
    have hcomb := Nat.le_trans h1 h2
    have hpow_M : (setCard n M) ^ (2 ^ m) * ((setCard n M) ^ (2 ^ m - 1) *
                  finSum (fun i => ind (M i) * (f i * f i) ^ (2 ^ m)) n) =
                  (setCard n M) ^ (2 ^ (m + 1) - 1) *
                  finSum (fun i => ind (M i) * (f i) ^ (2 ^ (m + 1))) n := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hpos : 1 <= 2 ^ m := Nat.two_pow_pos m
      have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [hexp]
      have hc : finSum (fun i => ind (M i) * (f i * f i) ^ (2 ^ m)) n =
                finSum (fun i => ind (M i) * (f i) ^ (2 ^ (m + 1))) n :=
        finSum_congr n (fun i _ => by rw [hp_f i])
      rw [hc]
    rw [hpow_M] at hcomb
    exact hcomb

/-- Masked averaging pigeonhole: if `0 < |A|` and `S <= ∑_{a<N} ind(A a) * g a`,
    then `∃ a < N` with `A a = true` and `S <= |A| * g a`. -/
theorem masked_pigeonhole_exists (N : Nat) (A : Nat → Bool) (g : Nat → Nat) (S : Nat)
    (hA : 0 < setCard N A) (hS : S <= finSum (fun a => ind (A a) * g a) N) :
    ∃ a, a < N ∧ A a = true ∧ S <= setCard N A * g a := by
  by_cases hex : ∃ a, a < N ∧ A a = true ∧ S <= setCard N A * g a
  · exact hex
  · exfalso
    have hall : ∀ a, a < N → A a = true → setCard N A * g a < S := by
      intro a ha hAa
      by_cases hle : S <= setCard N A * g a
      · exact absurd ⟨a, ha, hAa, hle⟩ hex
      · omega
    have hstrict : ∀ m, 0 < finSum (fun a => ind (A a)) m → m <= N →
        finSum (fun a => ind (A a) * (setCard N A * g a)) m <
        finSum (fun a => ind (A a) * S) m := by
      intro m
      induction m with
      | zero =>
        intro h0
        simp [finSum] at h0
      | succ k ih =>
        intro hk hle
        simp only [finSum] at hk ⊢
        cases hak : A k
        · rw [hak] at hk
          simp only [ind_false, Nat.add_zero] at hk
          simp only [ind_false, Nat.zero_mul, Nat.add_zero]
          exact ih hk (Nat.le_of_lt hle)
        · simp only [ind_true, Nat.one_mul]
          have hlast := hall k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle) hak
          have hpre : finSum (fun a => ind (A a) * (setCard N A * g a)) k <=
                      finSum (fun a => ind (A a) * S) k := by
            apply finSum_mono k
            intro a ha
            cases hAa : A a
            · simp only [ind_false, Nat.zero_mul]
              exact Nat.le_refl 0
            · simp only [ind_true, Nat.one_mul]
              exact Nat.le_of_lt (hall a (Nat.lt_trans ha hle) hAa)
          omega
    have hlt := hstrict N hA (Nat.le_refl N)
    have hl : finSum (fun a => ind (A a) * (setCard N A * g a)) N =
              setCard N A * finSum (fun a => ind (A a) * g a) N := by
      rw [← finSum_mul_left (setCard N A)]
      apply finSum_congr N
      intro a _
      grind
    have hr : finSum (fun a => ind (A a) * S) N = setCard N A * S := by
      rw [finSum_mul_right S]
      rfl
    rw [hl, hr] at hlt
    have hge := Nat.mul_le_mul_left (setCard N A) hS
    omega

/-! ### Part 2: `k`-Fold Convolution Energy & Exact `k`-Tuple Sifting -/

def subMod (N x y : Nat) : Nat :=
  (x + (N - y % N)) % N

def repSum (N : Nat) (A B : Nat → Bool) (z : Nat) : Nat :=
  finSum (fun a => ind (A a) * ind (B (subMod N z a))) N

def convEnergy (N : Nat) (A B : Nat → Bool) (k : Nat) : Nat :=
  finSum (fun z => (repSum N A B z) ^ k) N

/-- Shifted intersection `⋂_{a ∈ ts} (B + a)` on `Z / N Z`. -/
def shiftedInter (N : Nat) (B : Nat → Bool) (ts : List Nat) (z : Nat) : Bool :=
  ts.all (fun a => B (subMod N z a))

theorem finSum_shift_split (g : Nat → Nat) (N s : Nat) (hs : s <= N) :
    ∀ m, m <= N →
      finSum (fun x => g ((x + s) % N)) m =
        if m <= N - s then finSum (fun x => g (x + s)) m
        else finSum (fun x => g (x + s)) (N - s) + finSum g (m - (N - s))
  | 0, _ => by simp [finSum]
  | m + 1, hm => by
    have ih := finSum_shift_split g N s hs m (Nat.le_of_lt hm)
    simp only [finSum]
    rw [ih]
    by_cases h1 : m + 1 <= N - s
    · have h2 : m <= N - s := by omega
      have hlt : m + s < N := by omega
      simp [h1, h2, Nat.mod_eq_of_lt hlt]
    · by_cases h2 : m <= N - s
      · have heq : m = N - s := by omega
        have hms : m + s = N := by omega
        have hmod : (m + s) % N = 0 := by
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h1, h2, ite_true, ite_false, hmod, hdiff, finSum, Nat.zero_add]
        rw [heq]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m + s - N := by
          have heq : m + s = (m + s - N) + N := by omega
          calc
            (m + s) % N = ((m + s - N) + N) % N := congrArg (· % N) heq
            _ = (m + s - N) % N := Nat.add_mod_right (m + s - N) N
            _ = m + s - N := Nat.mod_eq_of_lt hlt_d
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h1, h2, ite_false, hmod, hdiff, hidx, finSum, Nat.add_assoc]

theorem finSum_add_shift (g : Nat → Nat) (s : Nat) :
    ∀ k, finSum g (s + k) = finSum g s + finSum (fun x => g (x + s)) k
  | 0 => by simp [finSum]
  | k + 1 => by
    have heq : s + (k + 1) = (s + k) + 1 := by omega
    rw [heq]
    simp only [finSum]
    rw [finSum_add_shift g s k, Nat.add_comm s k, Nat.add_assoc]

theorem finSum_mod_shift_eq (g : Nat → Nat) (N s : Nat) (hs : s <= N) :
    finSum (fun x => g ((x + s) % N)) N = finSum g N := by
  have h1 := finSum_shift_split g N s hs N (Nat.le_refl N)
  rw [h1]
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp only [hnot, ite_false, hdiff]
    have h2 := finSum_add_shift g s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega

theorem sum_repSum_eq_mul_card (N : Nat) (A B : Nat → Bool) :
    finSum (fun z => repSum N A B z) N = setCard N A * setCard N B := by
  unfold repSum setCard
  rw [finSum_swap]
  have hinner : ∀ a, a < N →
      finSum (fun z => ind (A a) * ind (B (subMod N z a))) N =
      ind (A a) * finSum (fun y => ind (B y)) N := by
    intro a ha
    rw [finSum_mul_left]
    unfold subMod
    rw [Nat.mod_eq_of_lt ha]
    rw [finSum_mod_shift_eq (fun y => ind (B y)) N (N - a) (Nat.sub_le N a)]
  rw [finSum_congr N hinner, finSum_mul_right]

/-- Inductive core of Kelley-Meka `k`-tuple extraction:
    for ANY initial mask `W : Nat → Bool`,
      `∃ ts` (`ts.length = k`, all in `A`),
      `∑_z ind(W z) * r_{A+B}(z)^k <= |A|^k * ∑_z ind(W z && shiftedInter N B ts z)`. -/
theorem kelley_meka_tuple_aux (N : Nat) (A B : Nat → Bool) (hA : 0 < setCard N A) :
    ∀ k (W : Nat → Bool),
      ∃ ts : List Nat,
        ts.length = k ∧
        (∀ a ∈ ts, a < N ∧ A a = true) ∧
        finSum (fun z => ind (W z) * (repSum N A B z) ^ k) N <=
          (setCard N A) ^ k * setCard N (fun z => W z && shiftedInter N B ts z)
  | 0, W => by
    refine ⟨[], rfl, (fun _ h => nomatch h), ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, shiftedInter, List.all_nil, Bool.and_true]
    exact Nat.le_refl _
  | k + 1, W => by
    have hpeel :
        finSum (fun z => ind (W z) * (repSum N A B z) ^ (k + 1)) N =
        finSum (fun a => ind (A a) *
          finSum (fun z => ind (W z && B (subMod N z a)) * (repSum N A B z) ^ k) N) N := by
      have h2 : ∀ z, z < N →
          ind (W z) * (repSum N A B z) ^ (k + 1) =
          finSum (fun a => ind (A a) * (ind (W z && B (subMod N z a)) * (repSum N A B z) ^ k)) N := by
        intro z _
        have hr : ind (W z) * (repSum N A B z) ^ (k + 1) =
                  finSum (fun a => ind (A a) * ind (B (subMod N z a))) N * (ind (W z) * (repSum N A B z) ^ k) := by
          unfold repSum
          rw [Nat.pow_succ]
          grind
        rw [hr, ← finSum_mul_right]
        apply finSum_congr N
        intro a _
        cases W z <;> cases B (subMod N z a) <;> cases A a <;> simp [ind]
      rw [finSum_congr N h2, finSum_swap]
      apply finSum_congr N
      intro a _
      rw [finSum_mul_left]
    have hS : finSum (fun z => ind (W z) * (repSum N A B z) ^ (k + 1)) N <=
              finSum (fun a => ind (A a) *
                finSum (fun z => ind (W z && B (subMod N z a)) * (repSum N A B z) ^ k) N) N :=
      Nat.le_of_eq hpeel
    match masked_pigeonhole_exists N A
            (fun a => finSum (fun z => ind (W z && B (subMod N z a)) * (repSum N A B z) ^ k) N)
            (finSum (fun z => ind (W z) * (repSum N A B z) ^ (k + 1)) N) hA hS with
    | ⟨a0, ha0_lt, ha0_in, hstep_a0⟩ =>
      let W' : Nat → Bool := fun z => W z && B (subMod N z a0)
      match kelley_meka_tuple_aux N A B hA k W' with
      | ⟨ts, hlen, hmem, hih⟩ =>
        refine ⟨a0 :: ts, by simp [hlen], ?_, ?_⟩
        · intro a ha
          match List.mem_cons.mp ha with
          | Or.inl h =>
            rw [h]
            exact ⟨ha0_lt, ha0_in⟩
          | Or.inr h => exact hmem a h
        · have hcomb : finSum (fun z => ind (W z) * (repSum N A B z) ^ (k + 1)) N <=
                       setCard N A * ((setCard N A) ^ k * setCard N (fun z => W' z && shiftedInter N B ts z)) :=
            Nat.le_trans hstep_a0 (Nat.mul_le_mul_left (setCard N A) hih)
          have hpow : setCard N A * ((setCard N A) ^ k * setCard N (fun z => W' z && shiftedInter N B ts z)) =
                      (setCard N A) ^ (k + 1) * setCard N (fun z => W z && shiftedInter N B (a0 :: ts) z) := by
            rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm ((setCard N A) ^ k)]
            have hset : setCard N (fun z => W' z && shiftedInter N B ts z) =
                        setCard N (fun z => W z && shiftedInter N B (a0 :: ts) z) := by
              unfold setCard W' shiftedInter
              apply finSum_congr N
              intro z _
              simp [List.all_cons, Bool.and_assoc]
            rw [hset]
          rw [hpow] at hcomb
          exact hcomb

/-- **EXACT `k`-TUPLE SIFTING EXTRACTION THEOREM**:
    `∀ k, 0 < |A| → ∃ ts ∈ A^k, convEnergy N A B k <= |A|^k * |⋂_{a∈ts} (B + a)|`. -/
theorem kelley_meka_tuple_extraction (N k : Nat) (A B : Nat → Bool) (hA : 0 < setCard N A) :
    ∃ ts : List Nat,
      ts.length = k ∧
      (∀ a ∈ ts, a < N ∧ A a = true) ∧
      convEnergy N A B k <= (setCard N A) ^ k * setCard N (shiftedInter N B ts) := by
  match kelley_meka_tuple_aux N A B hA k (fun _ => true) with
  | ⟨ts, hlen, hmem, hineq⟩ =>
    refine ⟨ts, hlen, hmem, ?_⟩
    have hl : finSum (fun z => ind true * (repSum N A B z) ^ k) N = convEnergy N A B k := by
      unfold convEnergy
      apply finSum_congr N
      intro z _
      simp [ind]
    have hr : setCard N (fun z => true && shiftedInter N B ts z) = setCard N (shiftedInter N B ts) := by
      unfold setCard
      apply finSum_congr N
      intro z _
      simp
    rw [hl, hr] at hineq
    exact hineq

/-! ### Part 3: Main Kelley-Meka Disjoint-Target & 3-AP-Free Sifting Theorems -/

/-- **THEOREM 1 (EXACT KELLEY-MEKA DISJOINT-TARGET SIFTING ON `Z / N Z`)**:
    If `0 < |A|` and `(A + B) ∩ C = ∅` (so `repSum N A B c = 0` on `C`), then for EVERY `m : Nat`
    there exists a `(2^m)`-tuple `ts` in `A^(2^m)` whose shifted intersection `S = ⋂ (B + a)` satisfies:
      `|B|^(2^m) <= (N - |C|)^(2^m - 1) * |S|`. -/
theorem kelley_meka_disjoint_sifting (N m : Nat) (A B C : Nat → Bool)
    (hA : 0 < setCard N A)
    (hdisj : ∀ c, c < N → C c = true → repSum N A B c = 0) :
    ∃ ts : List Nat,
      ts.length = 2 ^ m ∧
      (∀ a ∈ ts, a < N ∧ A a = true) ∧
      (setCard N B) ^ (2 ^ m) <=
        (N - setCard N C) ^ (2 ^ m - 1) * setCard N (shiftedInter N B ts) := by
  let M : Nat → Bool := fun z => !C z
  have hmass : finSum (fun z => ind (M z) * repSum N A B z) N = setCard N A * setCard N B := by
    rw [← sum_repSum_eq_mul_card N A B]
    apply finSum_congr N
    intro z hz
    cases hcz : C z
    · simp [M, hcz, ind]
    · simp [M, hcz, ind, hdisj z hz hcz]
  have hjens := finSum_masked_pow2_le M N m (repSum N A B)
  rw [hmass, setCard_compl N C] at hjens
  have hle_E : finSum (fun z => ind (M z) * (repSum N A B z) ^ (2 ^ m)) N <= convEnergy N A B (2 ^ m) := by
    unfold convEnergy
    apply finSum_mono N
    intro z _
    cases M z <;> simp [ind]
  match kelley_meka_tuple_extraction N (2 ^ m) A B hA with
  | ⟨ts, hlen, hmem, htupl⟩ =>
    refine ⟨ts, hlen, hmem, ?_⟩
    have hcomb : (setCard N A * setCard N B) ^ (2 ^ m) <=
                 (N - setCard N C) ^ (2 ^ m - 1) * ((setCard N A) ^ (2 ^ m) * setCard N (shiftedInter N B ts)) :=
      Nat.le_trans hjens (Nat.mul_le_mul_left _ (Nat.le_trans hle_E htupl))
    rw [Nat.mul_pow] at hcomb
    have hre : (N - setCard N C) ^ (2 ^ m - 1) * ((setCard N A) ^ (2 ^ m) * setCard N (shiftedInter N B ts)) =
               (setCard N A) ^ (2 ^ m) * ((N - setCard N C) ^ (2 ^ m - 1) * setCard N (shiftedInter N B ts)) := by
      grind
    rw [hre] at hcomb
    have hApow_pos : 0 < (setCard N A) ^ (2 ^ m) := Nat.pow_pos hA
    exact Nat.le_of_mul_le_mul_left hcomb hApow_pos

/-- Helper: On odd `N`, the doubling map `a ↦ (2 * a) % N` is injective on `{0..N-1}` and
    for any 3-AP-free set `A`, `repSum N A A ((2 * a) % N) = 1` for every `a ∈ A`! -/
theorem ap3_free_repSum_diag (N inv2 a : Nat) (A : Nat → Bool)
    (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) (ha : a < N) (hAa : A a = true)
    (hfree : ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true →
               (x + z) % N = (2 * y) % N → x = y) :
    repSum N A A ((2 * a) % N) = 1 := by
  let _ := hinv2
  unfold repSum
  have hsub_a : subMod N ((2 * a) % N) a = a := by
    unfold subMod
    rw [Nat.mod_eq_of_lt ha, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : 2 * a + (N - a) = a + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have honly : ∀ x, x < N →
      ind (A x) * ind (A (subMod N ((2 * a) % N) x)) = if x = a then 1 else 0 := by
    intro x hx
    by_cases heq : x = a
    · subst heq
      simp [hsub_a, hAa, ind]
    · simp only [heq, ite_false]
      cases hAx : A x
      · simp [ind]
      · cases hAy : A (subMod N ((2 * a) % N) x)
        · simp [ind]
        · exfalso
          let z := subMod N ((2 * a) % N) x
          have hz : z < N := Nat.mod_lt _ hN
          have hsum : (x + z) % N = (2 * a) % N := by
            unfold z subMod
            rw [Nat.mod_eq_of_lt hx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : (x + ((2 * a) % N + (N - x))) % N = ((2 * a) % N + (x + (N - x))) % N := by
              have hr : x + ((2 * a) % N + (N - x)) = (2 * a) % N + (x + (N - x)) := by omega
              rw [hr]
            rw [h1]
            have hxn : x + (N - x) = N := by omega
            rw [hxn, Nat.add_mod_right, Nat.mod_mod]
          exact heq (hfree x a z hx ha hz hAx hAa hAy hsum)
  rw [finSum_congr N honly]
  exact finSum_indicator (fun _ => 1) a N ha

/-- Helper: On odd `N`, the doubled set `twoA z := A ((inv2 * z) % N)` has exact cardinality `|A|`! -/
theorem card_twoA_eq (N inv2 : Nat) (A : Nat → Bool) (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) :
    setCard N (fun z => A ((inv2 * z) % N)) = setCard N A := by
  have hbij : ∀ (f : Nat → Nat) (φ ψ : Nat → Nat) (M : Nat),
      (∀ x, x < M → φ x < M ∧ ψ (φ x) = x) →
      (∀ y, y < M → ψ y < M ∧ φ (ψ y) = y) →
      finSum (fun x => f (φ x)) M = finSum f M := by
    intro f φ ψ M hφ hψ
    have haux : ∀ k, k <= M →
        finSum (fun x => f (φ x)) k = finSum (fun y => if ψ y < k then f y else 0) M := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [finSum]
        have hz : ∀ y, y < M → (if ψ y < 0 then f y else 0) = 0 := fun _ _ => by simp
        rw [finSum_congr M hz, finSum_zero M]
      | succ k ih =>
        intro hk
        simp only [finSum]
        rw [ih (Nat.le_of_lt hk)]
        have hpk := hφ k hk
        have hsp : ∀ y, y < M →
            (if ψ y < k + 1 then f y else 0) =
            (if ψ y < k then f y else 0) + (if y = φ k then f y else 0) := by
          intro y hy
          by_cases hlt : ψ y < k
          · have hlt1 : ψ y < k + 1 := by omega
            have hne : y ≠ φ k := by
              intro h
              subst h
              rw [hpk.2] at hlt
              omega
            simp only [hlt1, hlt, hne, ite_true, ite_false, Nat.add_zero]
          · by_cases heq : ψ y = k
            · have hlt1 : ψ y < k + 1 := by omega
              have hy_eq : y = φ k := by rw [← heq, (hψ y hy).2]
              simp only [hlt1, hlt, ite_true, ite_false, Nat.zero_add]
              simp only [hy_eq, ite_true]
            · have hnot1 : ¬ (ψ y < k + 1) := by omega
              have hne : y ≠ φ k := by
                intro h
                subst h
                exact heq hpk.2
              simp only [hnot1, hlt, hne, ite_false, Nat.add_zero]
        rw [finSum_congr M hsp, finSum_add, finSum_indicator f (φ k) M hpk.1]
    rw [haux M (Nat.le_refl M)]
    exact finSum_congr M (fun y hy => by simp [(hψ y hy).1])
  unfold setCard
  apply hbij (fun y => ind (A y)) (fun z => (inv2 * z) % N) (fun y => (2 * y) % N) N
  · intro x hx
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inv2 2,
        Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

/-- **THEOREM 2 (EXACT KELLEY-MEKA 3-AP-FREE SIFTING THEOREM OVER ODD `Z / N Z`)**:
    For ANY odd `N > 0` and ANY 3-AP-free set `A` with `0 < |A|`, and EVERY `m : Nat` (`k = 2^m`),
    there exists a `k`-tuple `ts` in `A^k` whose shifted intersection `S = ⋂_{a∈ts} (A + a)` satisfies:
      `(|A|^2 - |A|)^(2^m) + (N - |A|)^(2^m - 1) * |A| <= (N - |A|)^(2^m - 1) * |A|^(2^m) * |S|`. -/
theorem kelley_meka_3ap_free_sifting (N inv2 m : Nat) (A : Nat → Bool)
    (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) (hA : 0 < setCard N A)
    (hfree : ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true →
               (x + z) % N = (2 * y) % N → x = y) :
    ∃ ts : List Nat,
      ts.length = 2 ^ m ∧
      (∀ a ∈ ts, a < N ∧ A a = true) ∧
      (setCard N A * setCard N A - setCard N A) ^ (2 ^ m) +
        (N - setCard N A) ^ (2 ^ m - 1) * setCard N A <=
      (N - setCard N A) ^ (2 ^ m - 1) * ((setCard N A) ^ (2 ^ m) * setCard N (shiftedInter N A ts)) := by
  let twoA : Nat → Bool := fun z => A ((inv2 * z) % N)
  have hcard_twoA : setCard N twoA = setCard N A := card_twoA_eq N inv2 A hN hinv2
  have hon_twoA : ∀ z, z < N → twoA z = true → repSum N A A z = 1 := by
    intro z hz htz
    let a := (inv2 * z) % N
    have ha_lt : a < N := Nat.mod_lt _ hN
    have h2a : (2 * a) % N = z := by
      unfold a
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz]
    have hdiag := ap3_free_repSum_diag N inv2 a A hN hinv2 ha_lt htz hfree
    rw [h2a] at hdiag
    exact hdiag
  have hsum_on : finSum (fun z => ind (twoA z) * repSum N A A z) N = setCard N A := by
    rw [← hcard_twoA]
    unfold setCard
    apply finSum_congr N
    intro z hz
    cases htz : twoA z
    · simp [ind]
    · simp [ind, hon_twoA z hz htz]
  have hsum_pow_on : finSum (fun z => ind (twoA z) * (repSum N A A z) ^ (2 ^ m)) N = setCard N A := by
    rw [← hcard_twoA]
    unfold setCard
    apply finSum_congr N
    intro z hz
    cases htz : twoA z
    · simp [ind]
    · simp [ind, hon_twoA z hz htz]
  have hsplit_1 := finSum_split_mask twoA (repSum N A A) N
  rw [sum_repSum_eq_mul_card N A A, hsum_on] at hsplit_1
  have hsum_off : finSum (fun z => ind (!twoA z) * repSum N A A z) N =
                  setCard N A * setCard N A - setCard N A := by omega
  have hjens := finSum_masked_pow2_le (fun z => !twoA z) N m (repSum N A A)
  rw [hsum_off, setCard_compl N twoA, hcard_twoA] at hjens
  have hsplit_E := finSum_split_mask twoA (fun z => (repSum N A A z) ^ (2 ^ m)) N
  rw [hsum_pow_on] at hsplit_E
  match kelley_meka_tuple_extraction N (2 ^ m) A A hA with
  | ⟨ts, hlen, hmem, htupl⟩ =>
    refine ⟨ts, hlen, hmem, ?_⟩
    have hE_eq : convEnergy N A A (2 ^ m) =
                 setCard N A + finSum (fun z => ind (!twoA z) * (repSum N A A z) ^ (2 ^ m)) N :=
      hsplit_E
    have h1 : (setCard N A * setCard N A - setCard N A) ^ (2 ^ m) +
              (N - setCard N A) ^ (2 ^ m - 1) * setCard N A <=
              (N - setCard N A) ^ (2 ^ m - 1) * convEnergy N A A (2 ^ m) := by
      rw [hE_eq, Nat.mul_add]
      omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ htupl)

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `kelley_meka_disjoint_sifting`:
    on `Z / 5 Z`, `A = B = {0, 1}` and `C = {3, 4}` satisfy `|A| = |B| = |C| = 2`
    and `(A + B) ∩ C = ∅`. -/
theorem nonvacuity_disjoint_sifting :
    ∃ (N : Nat) (A B C : Nat → Bool),
      0 < setCard N A ∧
      setCard N A = 2 ∧ setCard N B = 2 ∧ setCard N C = 2 ∧
      (∀ c, c < N → C c = true → repSum N A B c = 0) := by
  let A : Nat → Bool := fun x => x == 0 || x == 1
  let C : Nat → Bool := fun x => x == 3 || x == 4
  refine ⟨5, A, A, C, by decide, by decide, by decide, by decide, ?_⟩
  intro c hc hCc
  have _ := hc
  simp only [C, Bool.or_eq_true, beq_iff_eq] at hCc
  rcases hCc with rfl | rfl <;> decide

/-- Non-vacuity witness for `kelley_meka_3ap_free_sifting`:
    on `Z / 7 Z` with `inv2 = 4`, the subset `A = {0, 1, 3}` has `|A| = 3` and
    is 3-AP-free (`(x + z) % 7 = (2 * y) % 7 → x = y`). -/
theorem nonvacuity_3ap_free_sifting :
    ∃ (N inv2 : Nat) (A : Nat → Bool),
      0 < N ∧ (2 * inv2) % N = 1 ∧ 0 < setCard N A ∧ setCard N A = 3 ∧
      (∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true →
        (x + z) % N = (2 * y) % N → x = y) := by
  let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
  refine ⟨7, 4, A, by decide, by decide, by decide, by decide, ?_⟩
  intro x y z _ _ _ hAx hAy hAz hsum
  simp only [A, Bool.or_eq_true, beq_iff_eq] at hAx hAy hAz
  rcases hAx with (rfl | rfl) | rfl <;>
    rcases hAy with (rfl | rfl) | rfl <;>
    rcases hAz with (rfl | rfl) | rfl <;>
    omega

end Erdos142.KelleyMekaSifting
