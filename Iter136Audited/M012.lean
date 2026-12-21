set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M012 — Arbitrary-Order Gowers `U^s` Uniformity Norms Inductive Core

- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`), Independent Researcher,
  Spokane, WA, USA
- **Original atlas filename:** `Gowers_Uk_InductiveCore.lean` (Module 12)
- **Namespace:** `Erdos142.GowersUk`
- **Original raw Lean 4.36.0 compile:** `FAIL` (8 tactic/rewrite errors in the uncompiled draft)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. Nothing in this module establishes any asymptotic bound
for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** No mathematical defects were found in any of the 18 original
theorem statements. All 8 compilation failures in the raw draft were purely Lean 4.36.0
proof-script bugs:
1. `intFinSum_swap` base case (`simp only [intFinSum]` unfolded `intFinSum ... 0` before `rw [ih]`);
2. `intFinSum_shift_split` single-line `by ... := by omega; rw ...` tactic scoping;
3. `intFinSum_shift_split` `simp` rewrite ordering (`heq` rewrote `m` before `h1`/`h2`/`hmod`/`hdiff`);
4. `intFinSum_shift_split` `rw [heq]` rewriting both sides of the equality;
5. `intFinSum_mod_shift_eq` `Nat.mod_mod` pattern mismatch after `Nat.add_mod`;
6. `intFinSum_sq_le_mul_sum_sq` `let`-bound atoms `S`, `Q` not unified with `intFinSum` terms by `omega`;
7. `gowersU_shift_eq` missing beta-reduction (`dsimp only`) after `unfold deriv`;
8. `gowersU_scale_eq` `Nat.pow_succ` rewriting `2 ^ (s + 1)` instead of `2 ^ (s + 2)`.

**Exact formal boundary:** This standalone zero-Mathlib Lean 4.36.0 module unconditionally proves
all 18 original theorem statements verbatim without weakening for all signed integer-valued
functions `f : Nat → Int` on `Z / N Z` (`N > 0` where modular shifts are used):
1. Signed finite-sum algebra, modular cyclic-shift invariance, and exact 1D `L2`-vs-`L1`
   Cauchy–Schwarz `(∑_{i<n} f i)^2 <= n * ∑_{i<n} (f i)^2`.
2. Arbitrary-order unnormalized Gowers uniformity powers `gowersU N s f`
   (representing `N^(s+1) * ‖f‖_{U^s}^{2^s}` for all `s >= 1`), proving exact non-negativity
   (`gowersU_nonneg`), modular shift invariance (`gowersU_shift_eq`), exact `2^s`-power scaling
   homogeneity (`gowersU_scale_eq`), the base correlation identity (`sum_corr_eq_gowersU1`),
   and general all-order Gowers monotonicity `gowersU_mono`:
   `(gowersU N (s + 1) f)^2 <= N^(s + 1) * gowersU N (s + 2) f` for every `s : Nat`.
3. Supplementary fidelity and sharpness checks (Part 3): equivalence with the explicit
   `(s + 1)`-fold iterated discrete-derivative cube sum (`cubeSum_eq_gowersU`), dependence only
   on `{0, ..., N - 1}` (`gowersU_congr`), exact evaluation on constant functions (`gowersU_const`)
   certifying exact tightness of `gowersU_mono` (`gowersU_mono_tight_const`), and sign-flip
   invariance (`gowersU_neg`).

These are classical foundational properties of Gowers uniformity norms (Gowers 2001) on finite
cyclic groups `Z / N Z`; this module does **not** formalize Gowers inverse theorems, generalized
von Neumann inequalities, or density-increment bounds.
-/

namespace Erdos142.GowersUk

/-! ### Part 1: Signed Finite Sums, Shift Invariance & Cauchy-Schwarz -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intFinSum f n + f n

theorem intFinSum_zero : ∀ n, intFinSum (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_zero n]
    rfl

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → f i = g i) → intFinSum f n = intFinSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem intFinSum_add (f g : Nat → Int) :
    ∀ n, intFinSum (fun i => f i + g i) n = intFinSum f n + intFinSum g n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g n]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, intFinSum (fun i => c * f i) n = c * intFinSum f n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f n, Int.mul_add]

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ n, intFinSum (fun i => f i * c) n = intFinSum f n * c
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f n, Int.add_mul]

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m n, intFinSum (fun i => intFinSum (fun j => F i j) n) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) n
  | 0, n => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, n => by
    simp only [intFinSum]
    rw [intFinSum_swap F m n, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) n]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → f i <= g i) → intFinSum f n <= intFinSum g n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem intFinSum_nonneg {f : Nat → Int} :
    ∀ n, (∀ i, i < n → 0 <= f i) → 0 <= intFinSum f n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_nonneg n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega

theorem intFinSum_shift_split (g : Nat → Int) (N s : Nat) (hs : s <= N) :
    ∀ m, m <= N →
      intFinSum (fun x => g ((x + s) % N)) m =
        if m <= N - s then intFinSum (fun x => g (x + s)) m
        else intFinSum (fun x => g (x + s)) (N - s) + intFinSum g (m - (N - s))
  | 0, _ => by simp [intFinSum]
  | m + 1, hm => by
    have ih := intFinSum_shift_split g N s hs m (Nat.le_of_lt hm)
    simp only [intFinSum]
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
        simp only [h1, h2, ite_true, ite_false]
        rw [hmod, hdiff, heq]
        simp [intFinSum]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m + s - N := by
          have heq : m + s = (m + s - N) + N := by omega
          calc
            (m + s) % N = ((m + s - N) + N) % N := by rw [← heq]
            _ = (m + s - N) % N := Nat.add_mod_right (m + s - N) N
            _ = m + s - N := Nat.mod_eq_of_lt hlt_d
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h1, h2, ite_false]
        rw [hmod, hdiff, hidx]
        simp only [intFinSum]
        omega

theorem intFinSum_add_shift (g : Nat → Int) (s : Nat) :
    ∀ k, intFinSum g (s + k) = intFinSum g s + intFinSum (fun x => g (x + s)) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have heq : s + (k + 1) = (s + k) + 1 := by omega
    rw [heq]
    simp only [intFinSum]
    rw [intFinSum_add_shift g s k, Nat.add_comm s k]
    omega

theorem intFinSum_mod_shift_eq (g : Nat → Int) (N s : Nat) (hN : 0 < N) :
    intFinSum (fun x => g ((x + s) % N)) N = intFinSum g N := by
  have hs_mod : ∀ x, x < N → g ((x + s) % N) = g ((x + s % N) % N) := by
    intro x _
    rw [Nat.add_mod x s N, Nat.add_mod x (s % N) N, Nat.mod_mod]
  rw [intFinSum_congr N hs_mod]
  have hs : s % N <= N := Nat.le_of_lt (Nat.mod_lt s hN)
  rw [intFinSum_shift_split g N (s % N) hs N (Nat.le_refl N)]
  by_cases hs0 : s % N = 0
  · simp [hs0]
  · have hnot : ¬ (N <= N - s % N) := by omega
    have hdiff : N - (N - s % N) = s % N := by omega
    simp only [hnot, ite_false]
    rw [hdiff]
    have h2 := intFinSum_add_shift g (s % N) (N - s % N)
    have hsum : s % N + (N - s % N) = N := by omega
    rw [hsum] at h2
    omega

theorem int_cross_le (f : Nat → Int) (fn : Int) :
    ∀ n, 2 * fn * intFinSum f n <= (n : Int) * (fn * fn) + intFinSum (fun i => f i * f i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := int_cross_le f fn n
    simp only [intFinSum]
    have hsq : 0 <= (fn - f n) * (fn - f n) := int_sq_nonneg _
    have hid : fn * fn + f n * f n - 2 * fn * f n = (fn - f n) * (fn - f n) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f n) fn, Int.mul_assoc 2 fn (f n)]
      omega
    have hl : 2 * fn * (intFinSum f n + f n) = 2 * fn * intFinSum f n + 2 * fn * f n := by
      rw [Int.mul_add]
    have hr : ((n + 1 : Nat) : Int) * (fn * fn) = (n : Int) * (fn * fn) + fn * fn := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

/-- Exact Signed Jensen / L2-vs-L1 Inequality: `(∑_{i<n} f i)^2 <= n * ∑_{i<n} (f i)^2`. -/
theorem intFinSum_sq_le_mul_sum_sq (f : Nat → Int) :
    ∀ n, intFinSum f n * intFinSum f n <= (n : Int) * intFinSum (fun i => f i * f i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := intFinSum_sq_le_mul_sum_sq f n
    have hcr := int_cross_le f (f n) n
    simp only [intFinSum]
    have hl : (intFinSum f n + f n) * (intFinSum f n + f n) =
        intFinSum f n * intFinSum f n + 2 * f n * intFinSum f n + f n * f n := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (intFinSum f n) (f n)]
      have h2 : 2 * f n * intFinSum f n = f n * intFinSum f n + f n * intFinSum f n := by
        rw [Int.mul_assoc]
        omega
      omega
    have hr : ((n + 1 : Nat) : Int) * (intFinSum (fun i => f i * f i) n + f n * f n) =
        (n : Int) * intFinSum (fun i => f i * f i) n + intFinSum (fun i => f i * f i) n +
        (n : Int) * (f n * f n) + f n * f n := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    omega

/-! ### Part 2: Arbitrary-Order Gowers `U^s` Norms & Structural Theorems -/

def deriv (N : Nat) (f : Nat → Int) (h x : Nat) : Int :=
  f x * f ((x + h) % N)

/-- Unnormalized signed Gowers `U^s` `2^s`-th power on `Z / N Z` (for `s >= 1`, `gowersU N 0 f := 1`). -/
def gowersU (N : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | 1, f => intFinSum f N * intFinSum f N
  | s + 2, f => intFinSum (fun h => gowersU N (s + 1) (deriv N f h)) N

/-- Exact Non-Negativity for ALL `s : Nat` and ALL signed `f : Nat → Int`. -/
theorem gowersU_nonneg (N : Nat) : ∀ s (f : Nat → Int), 0 <= gowersU N s f
  | 0, _ => by simp [gowersU]
  | 1, f => int_sq_nonneg (intFinSum f N)
  | s + 2, f => intFinSum_nonneg N (fun h _ => gowersU_nonneg N (s + 1) (deriv N f h))

/-- Exact Modular Shift Invariance for ALL `s : Nat`: `U_s(f_shift) = U_s(f)`. -/
theorem gowersU_shift_eq (N : Nat) (hN : 0 < N) :
    ∀ s (f : Nat → Int) (t : Nat),
      gowersU N s (fun x => f ((x + t) % N)) = gowersU N s f
  | 0, _, _ => rfl
  | 1, f, t => by
    simp only [gowersU]
    rw [intFinSum_mod_shift_eq f N t hN]
  | s + 2, f, t => by
    simp only [gowersU]
    apply intFinSum_congr N
    intro h _
    have hderiv : deriv N (fun x => f ((x + t) % N)) h =
                  fun x => deriv N f h ((x + t) % N) := by
      funext x
      dsimp only [deriv]
      have hm : ((x + h) % N + t) % N = ((x + t) % N + h) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : x + h + t = x + t + h := by omega
        rw [heq]
      rw [hm]
    rw [hderiv]
    exact gowersU_shift_eq N hN (s + 1) (deriv N f h) t

/-- Exact Scaling Homogeneity for ALL `s >= 1`: `U_s(c * f) = c^(2^s) * U_s(f)`. -/
theorem gowersU_scale_eq (N : Nat) (c : Int) :
    ∀ s (f : Nat → Int), gowersU N (s + 1) (fun x => c * f x) = c ^ (2 ^ (s + 1)) * gowersU N (s + 1) f
  | 0, f => by
    simp only [gowersU]
    rw [intFinSum_mul_left c f N]
    have h2 : c ^ (2 ^ 1) = c * c := by
      show c ^ 2 = c * c
      rw [Int.pow_succ, Int.pow_one]
    rw [h2, Int.mul_assoc, Int.mul_left_comm (intFinSum f N) c (intFinSum f N), ← Int.mul_assoc]
  | s + 1, f => by
    simp only [gowersU]
    have hinner : ∀ h, h < N →
        gowersU N (s + 1) (deriv N (fun x => c * f x) h) =
        c ^ (2 ^ (s + 2)) * gowersU N (s + 1) (deriv N f h) := by
      intro h _
      have hd : deriv N (fun x => c * f x) h = fun x => (c * c) * deriv N f h x := by
        funext x
        dsimp only [deriv]
        rw [Int.mul_assoc, Int.mul_left_comm (f x) c (f ((x + h) % N)), ← Int.mul_assoc]
      rw [hd, gowersU_scale_eq N (c * c) s (deriv N f h)]
      have hpow : (c * c) ^ (2 ^ (s + 1)) = c ^ (2 ^ (s + 2)) := by
        have hcc : c * c = c ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]
        rw [hcc, ← Int.pow_mul]
        have hexp : 2 * 2 ^ (s + 1) = 2 ^ (s + 2) := by
          rw [Nat.pow_succ 2 (s + 1)]
          omega
        rw [hexp]
      rw [hpow]
    rw [intFinSum_congr N hinner, intFinSum_mul_left]

/-- Base Step (`s = 1`): `∑_{h < N} (∑_{x < N} deriv N f h x) = (∑_{x < N} f x)^2 = gowersU N 1 f`. -/
theorem sum_corr_eq_gowersU1 (N : Nat) (f : Nat → Int) (hN : 0 < N) :
    intFinSum (fun h => intFinSum (deriv N f h) N) N = gowersU N 1 f := by
  simp only [gowersU]
  rw [intFinSum_swap]
  have hinner : ∀ x, x < N →
      intFinSum (fun h => deriv N f h x) N = f x * intFinSum f N := by
    intro x _
    unfold deriv
    rw [intFinSum_mul_left]
    have hcomm : (fun h => f ((x + h) % N)) = (fun h => f ((h + x) % N)) := by
      funext h
      rw [Nat.add_comm x h]
    rw [hcomm, intFinSum_mod_shift_eq f N x hN]
  rw [intFinSum_congr N hinner, intFinSum_mul_right]

/-- **MAIN THEOREM (GENERAL ARBITRARY-ORDER GOWERS `U^s <= U^{s+1}` MONOTONICITY)**:
    For EVERY `s >= 1`, EVERY `N > 0`, and EVERY signed function `f : Nat → Int`:
      `(gowersU N s f)^2 <= (N : Int) ^ s * gowersU N (s + 1) f`. -/
theorem gowersU_mono (N : Nat) (hN : 0 < N) :
    ∀ s (f : Nat → Int),
      gowersU N (s + 1) f * gowersU N (s + 1) f <=
        (N : Int) ^ (s + 1) * gowersU N (s + 2) f
  | 0, f => by
    rw [← sum_corr_eq_gowersU1 N f hN]
    have hcs := intFinSum_sq_le_mul_sum_sq (fun h => intFinSum (deriv N f h) N) N
    rw [Int.pow_one]
    exact hcs
  | s + 1, f => by
    simp only [gowersU]
    have hcs := intFinSum_sq_le_mul_sum_sq (fun h => gowersU N (s + 1) (deriv N f h)) N
    have hsum_le :
        intFinSum (fun h => gowersU N (s + 1) (deriv N f h) * gowersU N (s + 1) (deriv N f h)) N <=
        (N : Int) ^ (s + 1) * intFinSum (fun h => gowersU N (s + 2) (deriv N f h)) N := by
      rw [← intFinSum_mul_left]
      exact intFinSum_mono N (fun h _ => gowersU_mono N hN s (deriv N f h))
    have hN0 : (0 : Int) <= (N : Int) := Int.natCast_nonneg N
    have hmul := Int.mul_le_mul_of_nonneg_left hsum_le hN0
    have hpow : (N : Int) * ((N : Int) ^ (s + 1) * intFinSum (fun h => gowersU N (s + 2) (deriv N f h)) N) =
                (N : Int) ^ (s + 2) * intFinSum (fun h => gowersU N (s + 2) (deriv N f h)) N := by
      have hp : (N : Int) ^ (s + 2) = (N : Int) * (N : Int) ^ (s + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hp, Int.mul_assoc]
    rw [hpow] at hmul
    exact Int.le_trans hcs hmul

/-! ### Part 3: Supplementary Fidelity, Cube-Sum Equivalence & Sharpness Checks -/

theorem intFinSum_const (c : Int) : ∀ n, intFinSum (fun _ => c) n = (n : Int) * c
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c n, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

/-- Explicit `k`-fold iterated multiplicative discrete-derivative cube sum on `Z / N Z`:
    `cubeSum N k f = ∑_{h_1,...,h_k < N} ∑_{x < N} Δ_{h_k} ... Δ_{h_1} f(x)`. -/
def cubeSum (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => intFinSum f N
  | k + 1, f => intFinSum (fun h => cubeSum N k (deriv N f h)) N

/-- Fidelity theorem: for every `s >= 1` and `N > 0`, `gowersU N s f` equals the full
    `s`-dimensional iterated discrete-derivative cube sum `cubeSum N s f`. -/
theorem cubeSum_eq_gowersU (N : Nat) (hN : 0 < N) :
    ∀ s (f : Nat → Int), cubeSum N (s + 1) f = gowersU N (s + 1) f
  | 0, f => sum_corr_eq_gowersU1 N f hN
  | s + 1, f => by
    simp only [cubeSum, gowersU]
    exact intFinSum_congr N (fun h _ => cubeSum_eq_gowersU N hN s (deriv N f h))

/-- Well-definedness on `Z / N Z`: `gowersU N s f` depends only on `f x` for `x < N`. -/
theorem gowersU_congr (N : Nat) (hN : 0 < N) :
    ∀ s (f g : Nat → Int),
      (∀ x, x < N → f x = g x) → gowersU N s f = gowersU N s g
  | 0, _, _, _ => rfl
  | 1, f, g, hfg => by
    simp only [gowersU]
    rw [intFinSum_congr N hfg]
  | s + 2, f, g, hfg => by
    simp only [gowersU]
    apply intFinSum_congr N
    intro h _
    apply gowersU_congr N hN (s + 1) (deriv N f h) (deriv N g h)
    intro x hx
    dsimp only [deriv]
    rw [hfg x hx, hfg ((x + h) % N) (Nat.mod_lt (x + h) hN)]

/-- Exact evaluation on constant functions:
    `gowersU N (s + 1) (fun _ => c) = N^(s + 2) * c^(2^(s + 1))`. -/
theorem gowersU_const (N : Nat) (c : Int) :
    ∀ s, gowersU N (s + 1) (fun _ => c) = (N : Int) ^ (s + 2) * c ^ (2 ^ (s + 1))
  | 0 => by
    simp only [gowersU]
    rw [intFinSum_const c N]
    have hN2 : (N : Int) ^ 2 = (N : Int) * (N : Int) := by
      rw [Int.pow_succ, Int.pow_one]
    have hc2 : c ^ (2 ^ 1) = c * c := by
      show c ^ 2 = c * c
      rw [Int.pow_succ, Int.pow_one]
    rw [hN2, hc2, Int.mul_assoc, Int.mul_left_comm c (N : Int) c, ← Int.mul_assoc]
  | s + 1 => by
    simp only [gowersU]
    have hderiv : ∀ h, deriv N (fun _ => c) h = fun _ => c * c := fun _ => rfl
    have hinner : ∀ h, h < N →
        gowersU N (s + 1) (deriv N (fun _ => c) h) =
        (N : Int) ^ (s + 2) * c ^ (2 ^ (s + 2)) := by
      intro h _
      rw [hderiv h, gowersU_const N (c * c) s]
      have hpow : (c * c) ^ (2 ^ (s + 1)) = c ^ (2 ^ (s + 2)) := by
        have hcc : c * c = c ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]
        rw [hcc, ← Int.pow_mul]
        have hexp : 2 * 2 ^ (s + 1) = 2 ^ (s + 2) := by
          rw [Nat.pow_succ 2 (s + 1)]
          omega
        rw [hexp]
      rw [hpow]
    rw [intFinSum_congr N hinner, intFinSum_const]
    have hNp : (N : Int) ^ (s + 3) = (N : Int) * (N : Int) ^ (s + 2) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hNp, Int.mul_assoc]

/-- Sharpness of `gowersU_mono`: equality holds on every constant function for all `s`, `N`, `c`. -/
theorem gowersU_mono_tight_const (N : Nat) (c : Int) (s : Nat) :
    gowersU N (s + 1) (fun _ => c) * gowersU N (s + 1) (fun _ => c) =
      (N : Int) ^ (s + 1) * gowersU N (s + 2) (fun _ => c) := by
  rw [gowersU_const N c s, gowersU_const N c (s + 1)]
  have hN : (N : Int) ^ (s + 2) * (N : Int) ^ (s + 2) = (N : Int) ^ (s + 1) * (N : Int) ^ (s + 3) := by
    rw [← Int.pow_add, ← Int.pow_add]
    have hexp : (s + 2) + (s + 2) = (s + 1) + (s + 3) := by omega
    rw [hexp]
  have hc : c ^ (2 ^ (s + 1)) * c ^ (2 ^ (s + 1)) = c ^ (2 ^ (s + 2)) := by
    rw [← Int.pow_add]
    have hexp : 2 ^ (s + 1) + 2 ^ (s + 1) = 2 ^ (s + 2) := by
      rw [Nat.pow_succ 2 (s + 1)]
      omega
    rw [hexp]
  calc
    ((N : Int) ^ (s + 2) * c ^ (2 ^ (s + 1))) * ((N : Int) ^ (s + 2) * c ^ (2 ^ (s + 1)))
        = ((N : Int) ^ (s + 2) * (N : Int) ^ (s + 2)) * (c ^ (2 ^ (s + 1)) * c ^ (2 ^ (s + 1))) := by
          rw [Int.mul_assoc, Int.mul_left_comm (c ^ (2 ^ (s + 1))) ((N : Int) ^ (s + 2)),
              ← Int.mul_assoc]
    _ = ((N : Int) ^ (s + 1) * (N : Int) ^ (s + 3)) * c ^ (2 ^ (s + 2)) := by rw [hN, hc]
    _ = (N : Int) ^ (s + 1) * ((N : Int) ^ (s + 3) * c ^ (2 ^ (s + 2))) := by rw [Int.mul_assoc]

/-- Exact sign-flip invariance for all `s >= 1`: `gowersU N (s + 1) (-f) = gowersU N (s + 1) f`. -/
theorem gowersU_neg (N : Nat) (s : Nat) (f : Nat → Int) :
    gowersU N (s + 1) (fun x => - f x) = gowersU N (s + 1) f := by
  have hfn : (fun x => - f x) = (fun x => (-1 : Int) * f x) := by
    funext x
    simp
  rw [hfn, gowersU_scale_eq N (-1) s f]
  have hpow : (-1 : Int) ^ (2 ^ (s + 1)) = 1 := by
    rw [Nat.pow_succ 2 s, Int.pow_mul]
    have hsq : (-1 : Int) ^ 2 = 1 := by decide
    have hcomm : 2 ^ s * 2 = 2 * 2 ^ s := Nat.mul_comm _ _
    rw [← Int.pow_mul, hcomm, Int.pow_mul, hsq, Int.one_pow]
  rw [hpow, Int.one_mul]

end Erdos142.GowersUk
