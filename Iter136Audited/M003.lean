set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M003 — Dyadic Energy Pigeonhole, Finite-Sum Cauchy-Schwarz, and L2-vs-L1 Kit

- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)
- **Original module filename:** `DyadicPigeonhole.lean`
- **Namespace:** `Erdos142.DyadicKit`
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (Zero-Mathlib Lean 4.36.0 standalone)
- **Epistemic class:** `E_FormalizedKnown` (formalized elementary finite-sum, Cauchy-Schwarz, and dyadic pigeonhole inequalities)

## Provenance & Honest Scope
- **Erdős Problem #142 remains OPEN worldwide.** Nothing in this module claims or implies an asymptotic
  formula for `r_k(N)` or resolves any open conjecture.
- **What IS proved:** All 12 original theorems from `DyadicPigeonhole.lean` are preserved verbatim without
  weakening and machine-checked in standalone Lean 4.36.0 Core: finite-sum bounds and averaging pigeonhole
  over `Nat` (`pigeonhole_exists_ge_avg`), Lagrange's cross-term inequality and exact finite-sum
  Cauchy-Schwarz over `Int` (`intFinSum_cauchy_schwarz`), exact finite-sum L2-vs-L1 over `Nat`
  (`finSum_sq_le_mul_sum_sq`), and exact dyadic scale partitioning and the dyadic energy pigeonhole
  principle (`dyadic_pigeonhole_exists`).
- **Audit findings & repairs:** No mathematical defects were found in any of the 12 theorem statements.
  The original raw extract failed to compile under Lean 4.36.0 solely due to four core-Lean tactic and
  elaboration issues: (1) use of the non-core `set` tactic in `intFinSum_cauchy_schwarz` (replaced with
  `let`/`change`), (2–3) eager `simp` rewriting inside `h1` and `h3` of `finSum_sq_le_mul_sum_sq` that
  prevented matching `ih` (repaired with `simp only` + `rw [ih]`), and (4) un-unfolded `ih` before `omega`
  in `dyadicBucketSum_le_card` (repaired by unfolding at `ih` and goal).
-/

namespace Erdos142.DyadicKit


/-! ### Part 1: Finite Sums & Averaging Pigeonhole over `Nat` -/


def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n


theorem finSum_le_mul_bound (f : Nat → Nat) (M : Nat) :
    ∀ n, (∀ i, i < n → f i ≤ M) → finSum f n ≤ n * M
  | 0, _ => by simp [finSum]
  | n + 1, hle => by
    simp only [finSum, Nat.succ_mul]
    exact Nat.add_le_add (finSum_le_mul_bound f M n (fun i hi => hle i (Nat.lt_succ_of_lt hi)))
                         (hle n (Nat.lt_succ_self n))


theorem finSum_add (f g : Nat → Nat) :
    ∀ n, finSum (fun i => f i + g i) n = finSum f n + finSum g n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_add f g n]
    omega


theorem finSum_mono {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i ≤ g i) → finSum f n ≤ finSum g n
  | 0, _ => Nat.le_refl 0
  | n + 1, hle => by
    simp only [finSum]
    exact Nat.add_le_add (finSum_mono n (fun i hi => hle i (Nat.lt_succ_of_lt hi)))
                         (hle n (Nat.lt_succ_self n))


/-- Exact Averaging Pigeonhole Principle:
    If `0 < n` and `S ≤ finSum f n`, then `∃ i < n, S ≤ n * f i`. -/
theorem pigeonhole_exists_ge_avg (f : Nat → Nat) (n S : Nat)
    (hn : 0 < n) (hS : S ≤ finSum f n) :
    ∃ i, i < n ∧ S ≤ n * f i := by
  by_cases hex : ∃ i, i < n ∧ S ≤ n * f i
  · exact hex
  · exfalso
    have hall : ∀ i, i < n → n * f i < S := by
      intro i hi
      by_cases hge : S ≤ n * f i
      · exact absurd ⟨i, hi, hge⟩ hex
      · omega
    have hstrict : ∀ m, 0 < m → (∀ i, i < m → n * f i < S) → finSum (fun i => n * f i) m < m * S := by
      intro m hm hlt
      induction m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ k ih =>
        simp only [finSum, Nat.succ_mul]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [finSum, Nat.zero_mul, Nat.zero_add]
          exact hlt 0 Nat.zero_lt_one
        · have h1 := ih (Nat.pos_of_ne_zero hk0) (fun i hi => hlt i (Nat.lt_succ_of_lt hi))
          have h2 := hlt k (Nat.lt_succ_self k)
          omega
    have hmul_sum : ∀ m, finSum (fun i => n * f i) m = n * finSum f m := by
      intro m
      induction m with
      | zero => simp [finSum]
      | succ k ih =>
        simp only [finSum]
        rw [ih, Nat.mul_add]
    have hlt_all := hstrict n hn hall
    rw [hmul_sum n] at hlt_all
    have hge_all : n * S ≤ n * finSum f n := Nat.mul_le_mul_left n hS
    omega


/-! ### Part 2: Exact Finite-Sum Cauchy-Schwarz over `Int` & L2-vs-L1 over `Nat` -/


def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intFinSum f n + f n


theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega


/-- Exact cross-term bound: `2 * a_n * b_n * (∑ a_i b_i) ≤ a_n^2 * (∑ b_i^2) + b_n^2 * (∑ a_i^2)`. -/
theorem lagrange_step (a b : Nat → Int) (an bn : Int) :
    ∀ n, 2 * an * bn * intFinSum (fun i => a i * b i) n ≤
         (an * an) * intFinSum (fun i => b i * b i) n +
         (bn * bn) * intFinSum (fun i => a i * a i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := lagrange_step a b an bn n
    simp only [intFinSum]
    have hsq : 0 ≤ (an * b n - bn * a n) * (an * b n - bn * a n) := int_sq_nonneg _
    have hident :
        (an * an) * (b n * b n) + (bn * bn) * (a n * a n) - 2 * an * bn * (a n * b n) =
        (an * b n - bn * a n) * (an * b n - bn * a n) := by
      grind
    have hstep : 2 * an * bn * (a n * b n) ≤
                 (an * an) * (b n * b n) + (bn * bn) * (a n * a n) := by omega
    have hlin :
        2 * an * bn * (intFinSum (fun i => a i * b i) n + a n * b n) =
        2 * an * bn * intFinSum (fun i => a i * b i) n + 2 * an * bn * (a n * b n) := by grind
    have hrhs1 :
        (an * an) * (intFinSum (fun i => b i * b i) n + b n * b n) =
        (an * an) * intFinSum (fun i => b i * b i) n + (an * an) * (b n * b n) := by grind
    have hrhs2 :
        (bn * bn) * (intFinSum (fun i => a i * a i) n + a n * a n) =
        (bn * bn) * intFinSum (fun i => a i * a i) n + (bn * bn) * (a n * a n) := by grind
    omega


/-- **EXACT FINITE-SUM CAUCHY-SCHWARZ INEQUALITY OVER `Int`**:
    `(∑_{i<n} a i * b i)^2 ≤ (∑_{i<n} (a i)^2) * (∑_{i<n} (b i)^2)`. -/
theorem intFinSum_cauchy_schwarz (a b : Nat → Int) :
    ∀ n, (intFinSum (fun i => a i * b i) n) * (intFinSum (fun i => a i * b i) n) ≤
         intFinSum (fun i => a i * a i) n * intFinSum (fun i => b i * b i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := intFinSum_cauchy_schwarz a b n
    have hlag := lagrange_step a b (a n) (b n) n
    simp only [intFinSum]
    let S := intFinSum (fun i => a i * b i) n
    let A := intFinSum (fun i => a i * a i) n
    let B := intFinSum (fun i => b i * b i) n
    change (S + a n * b n) * (S + a n * b n) ≤ (A + a n * a n) * (B + b n * b n)
    have ih' : S * S ≤ A * B := ih
    have hlag' : 2 * a n * b n * S ≤ (a n * a n) * B + (b n * b n) * A := hlag
    have hexp_l : (S + a n * b n) * (S + a n * b n) =
                  S * S + 2 * a n * b n * S + (a n * a n) * (b n * b n) := by grind
    have hexp_r : (A + a n * a n) * (B + b n * b n) =
                  A * B + (a n * a n) * B + (b n * b n) * A + (a n * a n) * (b n * b n) := by grind
    omega


/-- **EXACT JENSEN / L2-vs-L1 INEQUALITY OVER `Nat`**:
    `(∑_{i<n} f i)^2 ≤ n * (∑_{i<n} (f i)^2)`. -/
theorem finSum_sq_le_mul_sum_sq (f : Nat → Nat) :
    ∀ n, (finSum f n) * (finSum f n) ≤ n * finSum (fun i => f i * f i) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have hcs := intFinSum_cauchy_schwarz (fun i => (f i : Int)) (fun _ => (1 : Int)) (n + 1)
    have h1 : ∀ m, intFinSum (fun i => (f i : Int) * (1 : Int)) m = (finSum f m : Int) := by
      intro m
      induction m with
      | zero => simp [intFinSum, finSum]
      | succ k ih =>
        simp only [intFinSum, finSum]
        rw [ih]
        omega
    have h2 : ∀ m, intFinSum (fun i => (f i : Int) * (f i : Int)) m = (finSum (fun i => f i * f i) m : Int) := by
      intro m
      induction m with
      | zero => simp [intFinSum, finSum]
      | succ k ih =>
        simp only [intFinSum, finSum]
        rw [ih, Int.natCast_add, Int.natCast_mul]
    have h3 : ∀ m, intFinSum (fun _ => (1 : Int) * (1 : Int)) m = (m : Int) := by
      intro m
      induction m with
      | zero => simp [intFinSum]
      | succ k ih =>
        simp only [intFinSum]
        rw [ih]
        omega
    rw [h1, h2, h3] at hcs
    have hcast : ((finSum f (n + 1) * finSum f (n + 1) : Nat) : Int) ≤
                 (((n + 1) * finSum (fun i => f i * f i) (n + 1) : Nat) : Int) := by
      simpa [Int.natCast_mul, Int.mul_comm] using hcs
    exact Int.ofNat_le.mp hcast


/-! ### Part 3: Exact Dyadic Energy Pigeonhole Theorem -/


/-- Dyadic bucket membership: `2^k ≤ v < 2^(k+1)`. -/
def inDyadic (k v : Nat) : Bool :=
  decide (2 ^ k ≤ v) && decide (v < 2 ^ (k + 1))


def dyadicBucketSum (f : Nat → Nat) (n k : Nat) : Nat :=
  finSum (fun i => if inDyadic k (f i) then f i else 0) n


def dyadicBucketCard (f : Nat → Nat) (n k : Nat) : Nat :=
  finSum (fun i => if inDyadic k (f i) then 1 else 0) n


/-- Every natural number `v < 2^B` is recovered by summing `v` over dyadic scales `k < B`
    (falling into a unique dyadic scale `k < B` when `0 < v`, and contributing `0` when `v = 0`). -/
theorem dyadic_decomp_single (v : Nat) :
    ∀ B, v < 2 ^ B → finSum (fun k => if inDyadic k v then v else 0) B = v
  | 0, hv => by
    have hv0 : v = 0 := by
      simp at hv
      omega
    subst hv0
    simp [finSum]
  | B + 1, hv => by
    simp only [finSum]
    by_cases hhi : 2 ^ B ≤ v
    · have hin : inDyadic B v = true := by
        unfold inDyadic
        simp [hhi, hv]
      have hlow : ∀ k, k < B → (if inDyadic k v then v else 0) = 0 := by
        intro k hk
        have hpow : 2 ^ (k + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hk
        have hnot : ¬ (v < 2 ^ (k + 1)) := by omega
        unfold inDyadic
        simp [hnot]
      have hz : finSum (fun k => if inDyadic k v then v else 0) B ≤ B * 0 :=
        finSum_le_mul_bound _ 0 B (fun k hk => by rw [hlow k hk]; exact Nat.le_refl 0)
      simp only [hin, ↓reduceIte]
      omega
    · have hlt : v < 2 ^ B := by omega
      have hout : inDyadic B v = false := by
        unfold inDyadic
        simp [hhi]
      simp [hout, dyadic_decomp_single v B hlt]


/-- Exact sum decomposition across all `B` dyadic scales:
    `∑_{k < B} dyadicBucketSum f n k = ∑_{i < n} f i`. -/
theorem dyadic_sum_partition (f : Nat → Nat) (B : Nat) :
    ∀ n, (∀ i, i < n → f i < 2 ^ B) →
      finSum (fun k => dyadicBucketSum f n k) B = finSum f n
  | 0, _ => by
    have hz : finSum (fun _ => 0) B ≤ B * 0 := finSum_le_mul_bound _ 0 B (fun _ _ => Nat.le_refl 0)
    simp only [dyadicBucketSum, finSum]
    omega
  | n + 1, hlt => by
    simp only [finSum]
    have hsplit :
        finSum (fun k => dyadicBucketSum f (n + 1) k) B =
        finSum (fun k => dyadicBucketSum f n k) B +
        finSum (fun k => if inDyadic k (f n) then f n else 0) B := by
      have hfun : (fun k => dyadicBucketSum f (n + 1) k) =
                  (fun k => dyadicBucketSum f n k + if inDyadic k (f n) then f n else 0) := by
        funext k
        simp [dyadicBucketSum, finSum]
      rw [hfun, finSum_add]
    rw [hsplit, dyadic_sum_partition f B n (fun i hi => hlt i (Nat.lt_succ_of_lt hi)),
        dyadic_decomp_single (f n) B (hlt n (Nat.lt_succ_self n))]


/-- Upper bound on bucket mass in terms of bucket cardinality:
    `dyadicBucketSum f n k ≤ 2 ^ (k + 1) * dyadicBucketCard f n k`. -/
theorem dyadicBucketSum_le_card (f : Nat → Nat) (k : Nat) :
    ∀ n, dyadicBucketSum f n k ≤ 2 ^ (k + 1) * dyadicBucketCard f n k
  | 0 => by simp [dyadicBucketSum, dyadicBucketCard, finSum]
  | n + 1 => by
    have ih := dyadicBucketSum_le_card f k n
    simp only [dyadicBucketSum, dyadicBucketCard, finSum] at ih ⊢
    rw [Nat.mul_add]
    cases h : inDyadic k (f n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
      exact ih
    · unfold inDyadic at h
      have hlt : f n < 2 ^ (k + 1) := by
        simp at h
        exact h.2
      simp only [↓reduceIte, Nat.mul_one]
      omega


/-- **MAIN THEOREM (Exact Dyadic Energy Pigeonhole Principle)**:
    If `0 < B`, `∀ i < n, f i < 2 ^ B`, and `S ≤ ∑_{i<n} f i`, then there exists
    a dyadic scale `k < B` capturing at least `S / B` total mass and cardinality:
      (1) `S ≤ B * dyadicBucketSum f n k`
      (2) `S ≤ B * (2 ^ (k + 1) * dyadicBucketCard f n k)`. -/
theorem dyadic_pigeonhole_exists (f : Nat → Nat) (n B S : Nat)
    (hB : 0 < B)
    (hlt : ∀ i, i < n → f i < 2 ^ B)
    (hS : S ≤ finSum f n) :
    ∃ k, k < B ∧
      S ≤ B * dyadicBucketSum f n k ∧
      S ≤ B * (2 ^ (k + 1) * dyadicBucketCard f n k) := by
  have hpart : S ≤ finSum (fun k => dyadicBucketSum f n k) B := by
    rw [dyadic_sum_partition f B n hlt]
    exact hS
  match pigeonhole_exists_ge_avg (fun k => dyadicBucketSum f n k) B S hB hpart with
  | ⟨k, hk, hmass⟩ =>
    have hcard : S ≤ B * (2 ^ (k + 1) * dyadicBucketCard f n k) :=
      Nat.le_trans hmass (Nat.mul_le_mul_left B (dyadicBucketSum_le_card f k n))
    exact ⟨k, hk, hmass, hcard⟩


end Erdos142.DyadicKit
