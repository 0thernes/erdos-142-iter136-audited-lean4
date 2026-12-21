set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M004 — Gowers Uniformity Norms Core (`U^1 ≤ U^2 ≤ U^3`)

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `GowersNormsCore.lean` (Module 4, namespace `Erdos142.GowersCore`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (6 tactic/rewrite errors in the uncompiled draft)
* **Audit Verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 module formalizes
known foundational inequalities in additive combinatorics over `Nat` (cleared of denominators):

1. Self-contained finite-sum algebra and 1D/2D `L2`-vs-`L1` Cauchy–Schwarz inequalities over `Nat`.
2. Modular cyclic-shift invariance of finite sums on `{0, ..., N - 1}`.
3. Exact difference-representation and 2D additive-rectangle identities on `Z/NZ` for arbitrary
   Boolean indicators `A : Nat → Bool`:
   `∑_{d<N} r_{A-A}(d) = |A|^2` and `∑_{h1,h2<N} Q(h1, h2) = E(A)`.
4. Unconditional Gowers uniformity norm monotonicity `U^1 ≤ U^2 ≤ U^3` for Boolean indicators on
   `Z/NZ`:
   `|A|^4 ≤ N * E(A)`, `E(A)^2 ≤ N^2 * U_3(A)`, and `|A|^8 ≤ N^4 * U_3(A)`,
   together with an explicit 8-vertex 3D cube-sum identity (`cube3Sum_eq_gowersU3Pow8`) certifying
   that `gowersU3Pow8 N A` equals the canonical unnormalized Gowers `U^3` 8th power `N^4 ‖1_A‖_{U^3}^8`.

No mathematical defects were found in the original theorem statements; all 6 failures in the raw
draft were purely tactic/proof-script bugs (`finSum_swap` base case, `Nat.succ_mul` over-rewriting
in `nat_cross_sum_le`, `induction m` generalizing `h1` in `finSum2_sq_le`, rewrite ordering in
`finSum_shift_split`, `Nat.mod_mod` direction in `sum_rectCount_eq_addEnergy`, and `Nat.mul_assoc`
direction in `gowers_u1_le_u3`). This module does **not** prove inverse theorems for Gowers norms
or any asymptotic bound for `r_k(N)`.
-/

namespace Erdos142.GowersCore


/-! ### Part 1: Self-Contained Finite Sums & L2-vs-L1 Cauchy-Schwarz -/


def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n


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
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [finSum] at ih ⊢
      rw [← ih]
  | m + 1, n => by
    simp only [finSum]
    rw [finSum_swap F m n]
    rw [finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) n]


theorem finSum_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [finSum]
    rw [finSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]


/-- Exact L2-vs-L1 inequality `2 * (a * b) <= a^2 + b^2` over `Nat`. -/
theorem nat_two_mul_le_sq_add (a b : Nat) : 2 * (a * b) <= a * a + b * b := by
  by_cases h : a <= b
  · have hd : b = a + (b - a) := by omega
    rw [hd]
    have h1 : 2 * (a * (a + (b - a))) = 2 * (a * a) + 2 * (a * (b - a)) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : (a + (b - a)) * (a + (b - a)) =
              a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]
      omega
    rw [h1, h2]
    omega
  · have hd : a = b + (a - b) := by omega
    rw [hd]
    have h1 : 2 * ((b + (a - b)) * b) = 2 * (b * b) + 2 * ((a - b) * b) := by
      rw [Nat.add_mul, Nat.mul_add]
    have h2 : (b + (a - b)) * (b + (a - b)) =
              b * b + 2 * ((a - b) * b) + (a - b) * (a - b) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b (a - b)]
      omega
    rw [h1, h2]
    omega


theorem nat_cross_sum_le (f : Nat → Nat) (fn : Nat) :
    ∀ n, 2 * fn * finSum f n <= n * (fn * fn) + finSum (fun i => f i * f i) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have ih := nat_cross_sum_le f fn n
    have h2 := nat_two_mul_le_sq_add fn (f n)
    simp only [finSum]
    have hl : 2 * fn * (finSum f n + f n) = 2 * fn * finSum f n + 2 * (fn * f n) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 fn (f n)]
    have hr : (n + 1) * (fn * fn) = n * (fn * fn) + fn * fn := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hl, hr]
    omega


theorem finSum_sq_le_mul_sum_sq (f : Nat → Nat) :
    ∀ n, (finSum f n) * (finSum f n) <= n * finSum (fun i => f i * f i) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have ih := finSum_sq_le_mul_sum_sq f n
    have hcr := nat_cross_sum_le f (f n) n
    simp only [finSum]
    have hl : (finSum f n + f n) * (finSum f n + f n) =
              finSum f n * finSum f n + 2 * f n * finSum f n + f n * f n := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (finSum f n) (f n), Nat.mul_assoc 2]
      omega
    have hr : (n + 1) * (finSum (fun i => f i * f i) n + f n * f n) =
              n * finSum (fun i => f i * f i) n + finSum (fun i => f i * f i) n +
              n * (f n * f n) + f n * f n := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    rw [hl, hr]
    omega


/-- Exact 2D L2-vs-L1 inequality over `m * n` grid:
    `(∑_{i<m} ∑_{j<n} F i j)^2 <= (m * n) * (∑_{i<m} ∑_{j<n} (F i j)^2)`. -/
theorem finSum2_sq_le (F : Nat → Nat → Nat) (m n : Nat) :
    (finSum (fun i => finSum (fun j => F i j) n) m) *
    (finSum (fun i => finSum (fun j => F i j) n) m) <=
    (m * n) * finSum (fun i => finSum (fun j => F i j * F i j) n) m := by
  have h2 : finSum (fun i => finSum (fun j => F i j) n * finSum (fun j => F i j) n) m <=
            finSum (fun i => n * finSum (fun j => F i j * F i j) n) m := by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      simp only [finSum]
      exact Nat.add_le_add ih (finSum_sq_le_mul_sum_sq (fun j => F k j) n)
  have h1 := finSum_sq_le_mul_sum_sq (fun i => finSum (fun j => F i j) n) m
  rw [finSum_mul_left n] at h2
  calc
    (finSum (fun i => finSum (fun j => F i j) n) m) *
    (finSum (fun i => finSum (fun j => F i j) n) m)
        <= m * finSum (fun i => finSum (fun j => F i j) n * finSum (fun j => F i j) n) m := h1
    _   <= m * (n * finSum (fun i => finSum (fun j => F i j * F i j) n) m) :=
           Nat.mul_le_mul_left m h2
    _   = (m * n) * finSum (fun i => finSum (fun j => F i j * F i j) n) m := by
           rw [Nat.mul_assoc]


/-! ### Part 2: Exact Modular Shift Preservation & Gowers U^1 <= U^2 <= U^3 Chain -/


/-- Boolean indicator `0/1` helper. -/
def ind (b : Bool) : Nat := if b then 1 else 0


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
        have hmod : (m + s) % N = 0 := by
          have hms : m + s = N := by omega
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [hmod, hdiff, heq]
        simp [finSum]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m + s - N := by
          have heq : m + s = (m + s - N) + N := by omega
          calc
            (m + s) % N = ((m + s - N) + N) % N := congrArg (· % N) heq
            _ = (m + s - N) % N := Nat.add_mod_right (m + s - N) N
            _ = m + s - N := Nat.mod_eq_of_lt hlt_d
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [hmod, hdiff, hidx]
        simp only [finSum, Nat.add_assoc]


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
    simp [Nat.sub_zero]
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp [hnot, hdiff]
    have h2 := finSum_add_shift g s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega


/-- Cardinality `|A|` inside `{0, ..., N - 1}`. -/
def setCard (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => ind (A x)) N


/-- Difference representation count `r_{A-A}(d) = #{x < N : x ∈ A ∧ (x + d) % N ∈ A}`. -/
def repDiff (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun x => ind (A x) * ind (A ((x + d) % N))) N


/-- Exact Additive Energy `E(A) = ∑_{d < N} r_{A-A}(d)^2` (= unnormalized Gowers `U^2` 4th power `N^3 ‖1_A‖_{U^2}^4`). -/
def addEnergy (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun d => repDiff N A d * repDiff N A d) N


/-- Exact 2D additive rectangle count `Q(h1, h2) = #{x < N : x, x+h1, x+h2, x+h1+h2 ∈ A}`. -/
def rectCount (N : Nat) (A : Nat → Bool) (h1 h2 : Nat) : Nat :=
  finSum (fun x =>
    ind (A x) * ind (A ((x + h1) % N)) *
    ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) N


/-- Exact Gowers `U^3` 8th power (unnormalized integer count `N^4 ‖1_A‖_{U^3}^8`):
    `U_3(A) = ∑_{h1 < N} ∑_{h2 < N} Q(h1, h2)^2`. -/
def gowersU3Pow8 (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun h1 => finSum (fun h2 => rectCount N A h1 h2 * rectCount N A h1 h2) N) N


/-- Exact sum of difference representations equals `|A|^2`. -/
theorem sum_repDiff_eq_card_sq (N : Nat) (A : Nat → Bool) :
    finSum (fun d => repDiff N A d) N = setCard N A * setCard N A := by
  unfold repDiff setCard
  rw [finSum_swap]
  have hinner : ∀ x, x < N →
      finSum (fun d => ind (A x) * ind (A ((x + d) % N))) N =
      ind (A x) * finSum (fun y => ind (A y)) N := by
    intro x hx
    rw [finSum_mul_left]
    have hcomm : finSum (fun d => ind (A ((x + d) % N))) N =
                 finSum (fun d => ind (A ((d + x) % N))) N :=
      finSum_congr N (fun d _ => by rw [Nat.add_comm x d])
    rw [hcomm, finSum_mod_shift_eq (fun y => ind (A y)) N x (Nat.le_of_lt hx)]
  rw [finSum_congr N hinner, finSum_mul_right]


/-- **GOWERS U^1 <= U^2 MONOTONICITY**: `|A|^4 <= N * addEnergy N A`. -/
theorem gowers_u1_le_u2 (N : Nat) (A : Nat → Bool) :
    (setCard N A * setCard N A) * (setCard N A * setCard N A) <= N * addEnergy N A := by
  rw [← sum_repDiff_eq_card_sq N A]
  exact finSum_sq_le_mul_sum_sq (fun d => repDiff N A d) N


/-- **EXACT CUBE-ENERGY IDENTITY**: `∑_{h1 < N} ∑_{h2 < N} rectCount N A h1 h2 = addEnergy N A`. -/
theorem sum_rectCount_eq_addEnergy (N : Nat) (A : Nat → Bool) :
    finSum (fun h1 => finSum (fun h2 => rectCount N A h1 h2) N) N = addEnergy N A := by
  unfold addEnergy
  apply finSum_congr N
  intro h1 _
  unfold rectCount repDiff
  rw [finSum_swap]
  have hinner : ∀ x, x < N →
      finSum (fun h2 => ind (A x) * ind (A ((x + h1) % N)) *
                        ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) N =
      (ind (A x) * ind (A ((x + h1) % N))) *
      finSum (fun y => ind (A y) * ind (A ((y + h1) % N))) N := by
    intro x hx
    have hassoc :
        finSum (fun h2 => ind (A x) * ind (A ((x + h1) % N)) *
                   ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) N =
        finSum (fun h2 => (ind (A x) * ind (A ((x + h1) % N))) *
                   (ind (A ((h2 + x) % N)) * ind (A ((((h2 + x) % N) + h1) % N)))) N :=
      finSum_congr N (fun h2 _ => by
        have hm1 : x + h2 = h2 + x := Nat.add_comm x h2
        have hm2 : (x + h1 + h2) % N = (((h2 + x) % N) + h1) % N := by
          have h1e : x + h1 + h2 = (h2 + x) + h1 := by omega
          rw [h1e]
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hm1, hm2, Nat.mul_assoc])
    rw [hassoc, finSum_mul_left]
    rw [finSum_mod_shift_eq (fun y => ind (A y) * ind (A ((y + h1) % N))) N x (Nat.le_of_lt hx)]
  rw [finSum_congr N hinner, finSum_mul_right]


/-- **GOWERS U^2 <= U^3 MONOTONICITY**: `(addEnergy N A)^2 <= N^2 * gowersU3Pow8 N A`. -/
theorem gowers_u2_le_u3 (N : Nat) (A : Nat → Bool) :
    addEnergy N A * addEnergy N A <= (N * N) * gowersU3Pow8 N A := by
  rw [← sum_rectCount_eq_addEnergy N A]
  exact finSum2_sq_le (rectCount N A) N N


/-- **COMBINED GOWERS U^1 <= U^2 <= U^3 CHAIN**: `|A|^8 <= N^4 * gowersU3Pow8 N A`. -/
theorem gowers_u1_le_u3 (N : Nat) (A : Nat → Bool) :
    let c4 := (setCard N A * setCard N A) * (setCard N A * setCard N A)
    c4 * c4 <= (N * N) * (N * N) * gowersU3Pow8 N A := by
  dsimp only
  have h12 := gowers_u1_le_u2 N A
  have h23 := gowers_u2_le_u3 N A
  have hsq : ((setCard N A * setCard N A) * (setCard N A * setCard N A)) *
             ((setCard N A * setCard N A) * (setCard N A * setCard N A)) <=
             (N * addEnergy N A) * (N * addEnergy N A) :=
    Nat.mul_le_mul h12 h12
  have hre : (N * addEnergy N A) * (N * addEnergy N A) =
             (N * N) * (addEnergy N A * addEnergy N A) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (addEnergy N A) N (addEnergy N A),
        Nat.mul_comm (addEnergy N A) N, Nat.mul_assoc N (addEnergy N A) (addEnergy N A),
        ← Nat.mul_assoc]
  rw [hre] at hsq
  calc
    ((setCard N A * setCard N A) * (setCard N A * setCard N A)) *
    ((setCard N A * setCard N A) * (setCard N A * setCard N A))
        <= (N * N) * (addEnergy N A * addEnergy N A) := hsq
    _   <= (N * N) * ((N * N) * gowersU3Pow8 N A) := Nat.mul_le_mul_left (N * N) h23
    _   = (N * N) * (N * N) * gowersU3Pow8 N A := by rw [← Nat.mul_assoc]


/-! ### Part 3: Audit Certification of `gowersU3Pow8` against the 8-Vertex 3D Cube Sum -/


/-- Direct 8-vertex 3D additive cube count over `Z/NZ`:
    `∑_{h1, h2, h3, x < N} ∏_{ω ∈ {0,1}^3} 1_A(x + ω_1 h1 + ω_2 h2 + ω_3 h3)`. -/
def cube3Sum (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun h1 =>
    finSum (fun h2 =>
      finSum (fun h3 =>
        finSum (fun x =>
          (ind (A x) * ind (A ((x + h1) % N)) *
           ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) *
          (ind (A ((x + h3) % N)) * ind (A ((x + h1 + h3) % N)) *
           ind (A ((x + h2 + h3) % N)) * ind (A ((x + h1 + h2 + h3) % N)))) N) N) N) N


/-- **EXACT 3D CUBE-NORM IDENTITY**: `cube3Sum N A = gowersU3Pow8 N A`, certifying that
    `gowersU3Pow8` coincides identically with the canonical unnormalized `N^4 ‖1_A‖_{U^3}^8`. -/
theorem cube3Sum_eq_gowersU3Pow8 (N : Nat) (A : Nat → Bool) :
    cube3Sum N A = gowersU3Pow8 N A := by
  unfold cube3Sum gowersU3Pow8
  apply finSum_congr N
  intro h1 _
  apply finSum_congr N
  intro h2 _
  unfold rectCount
  rw [finSum_swap]
  have hinner : ∀ x, x < N →
      finSum (fun h3 =>
        (ind (A x) * ind (A ((x + h1) % N)) *
         ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) *
        (ind (A ((x + h3) % N)) * ind (A ((x + h1 + h3) % N)) *
         ind (A ((x + h2 + h3) % N)) * ind (A ((x + h1 + h2 + h3) % N)))) N =
      (ind (A x) * ind (A ((x + h1) % N)) *
       ind (A ((x + h2) % N)) * ind (A ((x + h1 + h2) % N))) *
      finSum (fun y =>
        ind (A y) * ind (A ((y + h1) % N)) *
        ind (A ((y + h2) % N)) * ind (A ((y + h1 + h2) % N))) N := by
    intro x hx
    rw [finSum_mul_left]
    have hshift :
        finSum (fun h3 =>
          ind (A ((x + h3) % N)) * ind (A ((x + h1 + h3) % N)) *
          ind (A ((x + h2 + h3) % N)) * ind (A ((x + h1 + h2 + h3) % N))) N =
        finSum (fun h3 =>
          ind (A ((h3 + x) % N)) * ind (A ((((h3 + x) % N) + h1) % N)) *
          ind (A ((((h3 + x) % N) + h2) % N)) * ind (A ((((h3 + x) % N) + h1 + h2) % N))) N :=
      finSum_congr N (fun h3 _ => by
        have m0 : x + h3 = h3 + x := Nat.add_comm x h3
        have m1 : (x + h1 + h3) % N = (((h3 + x) % N) + h1) % N := by
          have e1 : x + h1 + h3 = (h3 + x) + h1 := by omega
          rw [e1]
          simp only [Nat.add_mod, Nat.mod_mod]
        have m2 : (x + h2 + h3) % N = (((h3 + x) % N) + h2) % N := by
          have e2 : x + h2 + h3 = (h3 + x) + h2 := by omega
          rw [e2]
          simp only [Nat.add_mod, Nat.mod_mod]
        have m3 : (x + h1 + h2 + h3) % N = (((h3 + x) % N) + h1 + h2) % N := by
          have e3 : x + h1 + h2 + h3 = (h3 + x) + (h1 + h2) := by omega
          have e4 : ((h3 + x) % N) + h1 + h2 = ((h3 + x) % N) + (h1 + h2) := Nat.add_assoc _ _ _
          rw [e3, e4]
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [m0, m1, m2, m3])
    rw [hshift]
    rw [finSum_mod_shift_eq
          (fun y => ind (A y) * ind (A ((y + h1) % N)) *
                    ind (A ((y + h2) % N)) * ind (A ((y + h1 + h2) % N)))
          N x (Nat.le_of_lt hx)]
  rw [finSum_congr N hinner, finSum_mul_right]


end Erdos142.GowersCore
