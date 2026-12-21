set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M070 — Universal Arbitrary-Degree Polynomial PET Van der Corput Step & All-`r` Gowers `U^{r+1}` Monotonicity / Degree-`r` Sign-Phase Invariance

- **Original atlas filename:** `S3S4_PolySzem_UkInverse_Unify.lean`
- **Namespace:** `Erdos142.S3S4PolySzemUkUnify`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/syntax incompatibilities (e.g., `intFinSum_swap`
0-case unfolding, `;`-chaining parsed inside `by omega` / `by grind`, `Int.le_total 1 S`
edge case at `S = 1` in `int_cs_1d`, `Nat.add_mod` / `conv` rewrite scoping in
`intFinSum_mod_add_eq`, `Int.pow_succ` direction and `Int.ofNat_nonneg` deprecation
in `s4_uk_monotonicity_tower` and `s4_u1_le_uk_tower`, and `simp` not reducing
`x ^ 1 <= x` in the `r = 0` base case). No mathematical defects were found in any
of the 26 original theorem statements. All 26 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
supplementary theorems verifying explicit modular basepoint cancellation, exact
constant-1 sharpness of the PET and all-`r` Gowers towers, non-vacuity via genuine
degree-1 (all even `N = 2k`) and degree-2 / degree-3 (all `N = 4k`) sign polynomials,
exact tightness of the degree-`r` polynomial correlation converse at `f = φ`, and
the exact structural boundary showing that real `{-1, +1}`-valued `HasSignPolyDeg`
phases on odd moduli collapse to constants.

**Exact formal boundary:** This module machine-checks (1) a single-step Van der Corput /
Cauchy–Schwarz PET decoupling inequality for arbitrary function families `P : Nat → Nat → Nat`
on `Z/NZ` with bounded `f0` (`f0 x ^ 2 <= 1`) and unbounded `fs`, modular basepoint
shift invariance eliminating `P_0(y)`, and degree-0..3 discrete finite-difference
identities over `Int`; and (2) the unnormalized Gowers uniformity energies
`Uk1 N r f = N^(r+2) * ||f||_{U^{r+1}}^{2^(r+1)}` on `Z/NZ`, universal all-`r`
monotonicity `Uk1 N r f ^ 2 <= N^(r+1) * Uk1 N (r+1) f`, the iterated `U^1 -> U^{r+1}`
tower `(Uk1 N 0 f)^(2^r) <= N^(2^(r+1) - r - 2) * Uk1 N r f`, universal all-`r`
invariance of `Uk1 N r` under multiplication by real `{-1, +1}`-valued Gowers
degree-`<= r` sign phases `HasSignPolyDeg N r φ`, and the resulting polynomial
correlation converse `(∑ f * φ)^(2^(r+1)) <= N^(2^(r+1) - r - 2) * Uk1 N r f`.
It does NOT formalize iterated PET induction schemes for polynomial Szemerédi
theorems, complex `N`-th root-of-unity phase polynomials or nilsequences, Gowers
`U^{r+1}` inverse theorems (the converse direction is proved here), or any
asymptotic bound for `r_k(N)`.
-/

namespace Erdos142.S3S4PolySzemUkUnify

/-! ### Part 1: Finite Sums, 1D Cauchy–Schwarz & Modular Shift Invariance -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) :
    0 <= intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_pow_nonneg {x : Int} (hx : 0 <= x) : ∀ p, 0 <= x ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx p) hx

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => int_sq_nonneg (t * a i + s * b i))
    have he : intFinSum (fun i => (t * a i + s * b i) * (t * a i + s * b i)) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            (t * a i + s * b i) * (t * a i + s * b i) =
            (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i)),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m <= (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    change (x + t) % N = (x + t % N) % N
    rw [Nat.add_mod, Nat.add_mod x (t % N), Nat.mod_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hsplitL : intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) (a + r) :=
    congrArg (intFinSum (fun x => f ((x + r) % N))) hsplit
  rw [hsplitL, intFinSum_split]
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [h1, h2, Int.add_comm]
  have hsplitR : intFinSum f N = intFinSum f (r + a) :=
    congrArg (intFinSum f) (by omega : N = r + a)
  rw [hsplitR, intFinSum_split]

/-! ### Part 2: Singularity `S3` — Universal Arbitrary-Degree Polynomial PET Van der Corput Step -/

def polyProd (N : Nat) (P : Nat → Nat → Nat) (fs : Nat → Nat → Int) (x y : Nat) : Nat → Int
  | 0 => 1
  | m + 1 => polyProd N P fs x y m * fs m ((x + P m y) % N)

def polyProdPair (N : Nat) (P : Nat → Nat → Nat) (fs : Nat → Nat → Int) (x y h : Nat) : Nat → Int
  | 0 => 1
  | m + 1 => polyProdPair N P fs x y h m * (fs m ((x + P m y) % N) * fs m ((x + P m ((y + h) % N)) % N))

theorem polyProd_mul_eq (N : Nat) (P : Nat → Nat → Nat) (fs : Nat → Nat → Int) (x y h : Nat) :
    ∀ m, polyProd N P fs x y m * polyProd N P fs x ((y + h) % N) m = polyProdPair N P fs x y h m
  | 0 => by simp [polyProd, polyProdPair]
  | m + 1 => by
    simp only [polyProd, polyProdPair]
    rw [← polyProd_mul_eq N P fs x y h m]
    grind

def T_polyZ (N m : Nat) (P : Nat → Nat → Nat) (f0 : Nat → Int) (fs : Nat → Nat → Int) : Int :=
  intFinSum (fun x => f0 x * intFinSum (fun y => polyProd N P fs x y m) N) N

/-- **MAIN OP-19 / S3 THEOREM 1A (UNIVERSAL ARBITRARY-POLYNOMIAL PET VAN DER CORPUT STEP ON `Z/NZ`)**:
    For EVERY `m : Nat`, EVERY family `P_0..P_{m-1} : Nat → Nat`, bounded `f0` (`f0 x^2 <= 1`),
    and UNBOUNDED `fs`:
      `T_polyZ(m, P, f0, fs)^2 <= N * ∑_{h, x, y < N} ∏_{j<m} (fs j (x + P_j(y)) * fs j (x + P_j(y + h)))`! -/
theorem s3_poly_pet_vdc_step (N m : Nat) (hN : 0 < N) (P : Nat → Nat → Nat)
    (f0 : Nat → Int) (fs : Nat → Nat → Int) (hf0 : ∀ x, x < N → f0 x * f0 x <= 1) :
    T_polyZ N m P f0 fs * T_polyZ N m P f0 fs <=
      (N : Int) * intFinSum (fun h => intFinSum (fun x => intFinSum (fun y => polyProdPair N P fs x y h m) N) N) N := by
  let A : Nat → Int := fun x => intFinSum (fun y => polyProd N P fs x y m) N
  have hcs := int_cs_1d f0 A N
  have hL : intFinSum (fun x => f0 x * f0 x) N <= (N : Int) := by
    have hs := intFinSum_mono N hf0
    rw [intFinSum_const, Int.mul_one] at hs
    exact hs
  have hAnn : 0 <= intFinSum (fun x => A x * A x) N := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
  have hstep1 := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL hAnn)
  have hA_eq : intFinSum (fun x => A x * A x) N =
               intFinSum (fun h => intFinSum (fun x => intFinSum (fun y => polyProdPair N P fs x y h m) N) N) N := by
    have hx : ∀ x, x < N → A x * A x = intFinSum (fun h => intFinSum (fun y => polyProdPair N P fs x y h m) N) N := by
      intro x _
      unfold A
      rw [← intFinSum_mul_right]
      have hy : ∀ y, y < N →
          polyProd N P fs x y m * intFinSum (fun y2 => polyProd N P fs x y2 m) N =
          intFinSum (fun h => polyProdPair N P fs x y h m) N := by
        intro y _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_mod_add_eq N hN (fun y2 => polyProd N P fs x y m * polyProd N P fs x y2 m) y]
        apply intFinSum_congr N
        intro h _
        rw [Nat.add_comm h y, polyProd_mul_eq]
      rw [intFinSum_congr N hy, intFinSum_swap]
    rw [intFinSum_congr N hx, intFinSum_swap]
  rw [hA_eq] at hstep1
  exact hstep1

/-- **MAIN OP-19 / S3 THEOREM 1B (EXACT MODULAR BASEPOINT SHIFT ELIMINATING `P_0(y)`)**:
    For fixed `(y, h)`, shifting `x ↦ (x + (N - P_0(y) % N)) % N` preserves the inner `x`-sum identically,
    reducing `P_0(y) ↦ 0` and `P_j(y) ↦ P_j(y) - P_0(y) (mod N)`. -/
theorem s3_poly_pet_shift_elim (N m : Nat) (hN : 0 < N) (P : Nat → Nat → Nat)
    (fs : Nat → Nat → Int) (y h : Nat) :
    intFinSum (fun x => polyProdPair N P fs x y h m) N =
    intFinSum (fun x => polyProdPair N P fs ((x + (N - P 0 y % N)) % N) y h m) N :=
  (intFinSum_mod_add_eq N hN (fun x => polyProdPair N P fs x y h m) (N - P 0 y % N)).symm

/-- Discrete finite-difference operator `Δ_h g (y) = g (y + h) - g y` on `Int`. -/
def finDiff (h : Int) (g : Int → Int) (y : Int) : Int := g (y + h) - g y

/-- **MAIN OP-19 / S3 THEOREM 2 (EXACT POLYNOMIAL FINITE-DIFFERENCE DEGREE-DROP IDENTITIES)**. -/
theorem s3_finDiff_deg_drop_identities (h c y : Int) :
    finDiff h (fun _ => c) y = 0 ∧
    finDiff h (fun t => t) y = h ∧
    finDiff h (finDiff h (fun t => t * t)) y = 2 * h * h ∧
    finDiff h (finDiff h (finDiff h (fun t => t * t * t))) y = 6 * h * h * h ∧
    finDiff h (finDiff h (finDiff h (finDiff h (fun t => t * t * t)))) y = 0 := by
  unfold finDiff
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-! ### Part 3: Singularity `S4` — Universal All-`r` Gowers `U^{r+1}` Monotonicity Tower & Degree-`r` Phase Invariance -/

def derivZ (N : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f ((x + h) % N)

def Uk1 (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => let s := intFinSum f N; s * s
  | r + 1, f => intFinSum (fun h => Uk1 N r (derivZ N f h)) N

theorem Uk1_nonneg (N : Nat) : ∀ r (f : Nat → Int), 0 <= Uk1 N r f
  | 0, _ => int_sq_nonneg _
  | r + 1, f => intFinSum_nonneg N (fun h _ => Uk1_nonneg N r (derivZ N f h))

theorem Uk1_congr (N : Nat) :
    ∀ r (f g : Nat → Int), (∀ x, x < N → f x = g x) → Uk1 N r f = Uk1 N r g
  | 0, f, g, hfg => by
    unfold Uk1
    rw [intFinSum_congr N hfg]
  | r + 1, f, g, hfg => by
    unfold Uk1
    apply intFinSum_congr N
    intro h _
    apply Uk1_congr N r
    intro x hx
    unfold derivZ
    have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
    rw [hfg x hx, hfg ((x + h) % N) (Nat.mod_lt _ hN)]

/-- **MAIN OP-19 / S4 THEOREM 3A (UNIVERSAL ALL-`r` UNBOUNDED GOWERS MONOTONICITY STEP)**:
    For EVERY `r : Nat` and EVERY unbounded `f : Z/NZ → Int` (ZERO boundedness, EXACT at `f ≡ 1`!):
      `Uk1 N r f * Uk1 N r f <= (N : Int) ^ (r + 1) * Uk1 N (r + 1) f`! -/
theorem s4_uk_monotonicity_tower (N : Nat) (hN : 0 < N) :
    ∀ r (f : Nat → Int), Uk1 N r f * Uk1 N r f <= ((N : Int) ^ (r + 1)) * Uk1 N (r + 1) f
  | 0, f => by
    have hU1 : Uk1 N 0 f = intFinSum (fun h => intFinSum (fun x => derivZ N f h x) N) N := by
      unfold Uk1 derivZ
      rw [intFinSum_swap, ← intFinSum_mul_right]
      apply intFinSum_congr N
      intro x _
      have hcomm : intFinSum (fun h => f ((x + h) % N)) N = intFinSum (fun h => f ((h + x) % N)) N := by
        apply intFinSum_congr N
        intro h _
        rw [Nat.add_comm x h]
      rw [intFinSum_mul_left, hcomm, intFinSum_mod_add_eq N hN f x]
    rw [hU1]
    have hpow1 : ((N : Int) ^ (0 + 1)) = (N : Int) := Int.pow_one (N : Int)
    rw [hpow1]
    unfold Uk1
    exact int_cs_1d_const (fun h => intFinSum (fun x => derivZ N f h x) N) N
  | r + 1, f => by
    unfold Uk1
    have hcs := int_cs_1d_const (fun h => Uk1 N r (derivZ N f h)) N
    have hih : intFinSum (fun h => Uk1 N r (derivZ N f h) * Uk1 N r (derivZ N f h)) N <=
               ((N : Int) ^ (r + 1)) * intFinSum (fun h => Uk1 N (r + 1) (derivZ N f h)) N := by
      rw [← intFinSum_mul_left]
      exact intFinSum_mono N (fun h _ => s4_uk_monotonicity_tower N hN r (derivZ N f h))
    have hcomb := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hih (Int.natCast_nonneg N))
    have hpow : (N : Int) * (((N : Int) ^ (r + 1)) * intFinSum (fun h => Uk1 N (r + 1) (derivZ N f h)) N) =
                ((N : Int) ^ (r + 2)) * intFinSum (fun h => Uk1 N (r + 1) (derivZ N f h)) N := by
      rw [← Int.mul_assoc]
      congr 1
      rw [Int.mul_comm, ← Int.pow_succ]
    rw [hpow] at hcomb
    exact hcomb

/-- **MAIN OP-19 / S4 THEOREM 3B (UNIVERSAL ALL-`r` TOWER FROM `U^1` TO `U^{r+1}` — EXACT AT `f ≡ 1`!)**:
    For EVERY `r : Nat` and EVERY unbounded `f : Z/NZ → Int`:
      `(Uk1 N 0 f) ^ (2 ^ r) <= (N : Int) ^ (2 ^ (r + 1) - r - 2) * Uk1 N r f`! -/
theorem s4_u1_le_uk_tower (N : Nat) (hN : 0 < N) :
    ∀ r (f : Nat → Int), (Uk1 N 0 f) ^ (2 ^ r) <= ((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r f
  | 0, f => by
    have h1 : 2 ^ 0 = 1 := rfl
    have h2 : 2 ^ (0 + 1) - 0 - 2 = 0 := rfl
    rw [h1, h2, Int.pow_one, Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | r + 1, f => by
    have ih := s4_u1_le_uk_tower N hN r f
    have hnn : 0 <= (Uk1 N 0 f) ^ (2 ^ r) := int_pow_nonneg (Uk1_nonneg N 0 f) _
    have hsq := int_sq_le_sq hnn ih
    have hstep := s4_uk_monotonicity_tower N hN r f
    have hL : (Uk1 N 0 f) ^ (2 ^ (r + 1)) = (Uk1 N 0 f) ^ (2 ^ r) * (Uk1 N 0 f) ^ (2 ^ r) := by
      have he : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_add]
    rw [← hL] at hsq
    have hR1 : (((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r f) * (((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r f) =
               ((N : Int) ^ (2 * (2 ^ (r + 1) - r - 2))) * (Uk1 N r f * Uk1 N r f) := by
      rw [show 2 * (2 ^ (r + 1) - r - 2) = (2 ^ (r + 1) - r - 2) + (2 ^ (r + 1) - r - 2) by omega, Int.pow_add]
      grind
    rw [hR1] at hsq
    have hcomb := Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hstep (int_pow_nonneg (Int.natCast_nonneg N) _))
    have hexp : ((N : Int) ^ (2 * (2 ^ (r + 1) - r - 2))) * (((N : Int) ^ (r + 1)) * Uk1 N (r + 1) f) =
                ((N : Int) ^ (2 ^ (r + 2) - (r + 1) - 2)) * Uk1 N (r + 1) f := by
      rw [← Int.mul_assoc, ← Int.pow_add]
      congr 2
      have hge : r + 2 <= 2 ^ (r + 1) := by
        clear hcomb hsq hstep hR1 hL hnn ih
        induction r with
        | zero => omega
        | succ q ihq =>
          rw [Nat.pow_succ]
          omega
      have hp : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
        rw [Nat.pow_succ]
        omega
      omega
    rw [hexp] at hcomb
    exact hcomb

/-- A sign function `φ : Z/NZ → {-1, +1}` has **Gowers degree `<= r`** iff its `(r+1)`-th derivative is `1` (`r=0`: constant `±1`). -/
def HasSignPolyDeg (N : Nat) : Nat → (Nat → Int) → Prop
  | 0, φ => (∀ x, x < N → φ x * φ x = 1) ∧ (∀ x y, x < N → y < N → φ x = φ y)
  | r + 1, φ => (∀ x, x < N → φ x * φ x = 1) ∧ (∀ h, h < N → HasSignPolyDeg N r (derivZ N φ h))

/-- **MAIN OP-19 / S4 THEOREM 4A (UNIVERSAL ALL-`r` DEGREE-`r` SIGN-POLYNOMIAL PHASE INVARIANCE OF `U^{r+1}`)**:
    For EVERY `r : Nat` and EVERY degree-`r` sign polynomial `φ`, `Uk1 N r (f * φ) = Uk1 N r f`! -/
theorem s4_uk_degree_r_sign_phase_invariance (N : Nat) (hN : 0 < N) :
    ∀ r (f φ : Nat → Int), HasSignPolyDeg N r φ → Uk1 N r (fun x => f x * φ x) = Uk1 N r f
  | 0, f, φ, ⟨hsq, hconst⟩ => by
    unfold Uk1
    have hc : intFinSum (fun x => f x * φ x) N = φ 0 * intFinSum f N := by
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro x hx
      rw [hconst x 0 hx hN]
      grind
    rw [hc]
    have h0 : φ 0 * φ 0 = 1 := hsq 0 hN
    have hre : (φ 0 * intFinSum f N) * (φ 0 * intFinSum f N) = (φ 0 * φ 0) * (intFinSum f N * intFinSum f N) := by grind
    rw [hre, h0, Int.one_mul]
  | r + 1, f, φ, ⟨_, hder⟩ => by
    unfold Uk1
    apply intFinSum_congr N
    intro h hh
    have hmul : Uk1 N r (derivZ N (fun x => f x * φ x) h) = Uk1 N r (fun x => derivZ N f h x * derivZ N φ h x) := by
      apply Uk1_congr N r
      intro x _
      unfold derivZ
      grind
    rw [hmul]
    exact s4_uk_degree_r_sign_phase_invariance N hN r (derivZ N f h) (derivZ N φ h) (hder h hh)

/-- **MAIN OP-19 / S4 THEOREM 4B (UNIVERSAL ALL-`r` POLYNOMIAL-CORRELATION CONVERSE TO THE `U^{r+1}` INVERSE THEOREM)**:
    For EVERY `r : Nat`, EVERY degree-`r` sign polynomial `φ`, and EVERY unbounded `f : Z/NZ → Int`:
      `(∑_{x < N} f x * φ x) ^ (2^(r + 1)) <= (N : Int) ^ (2^(r + 1) - r - 2) * Uk1 N r f`! -/
theorem s4_poly_correlation_converse (N : Nat) (hN : 0 < N) (r : Nat) (f φ : Nat → Int)
    (hdeg : HasSignPolyDeg N r φ) :
    (intFinSum (fun x => f x * φ x) N) ^ (2 ^ (r + 1)) <= ((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r f := by
  have htw := s4_u1_le_uk_tower N hN r (fun x => f x * φ x)
  rw [s4_uk_degree_r_sign_phase_invariance N hN r f φ hdeg] at htw
  have hpow : (intFinSum (fun x => f x * φ x) N) ^ (2 ^ (r + 1)) = (Uk1 N 0 (fun x => f x * φ x)) ^ (2 ^ r) := by
    unfold Uk1
    have he : 2 ^ (r + 1) = 2 * 2 ^ r := by
      rw [Nat.pow_succ]
      omega
    rw [he, Int.pow_mul]
    congr 1
    grind
  rw [hpow]
  exact htw

/-! ### Part 4: Supplementary Basepoint-Cancellation, Sharpness, Non-Vacuity & Structural Boundary Theorems -/

/-- Explicit modular basepoint cancellation justifying `s3_poly_pet_shift_elim`:
    shifting `x ↦ (x + (N - a % N)) % N` sends `(x' + a) % N` identically to `x` for all `x < N`. -/
theorem s3_mod_basepoint_cancel (N a x : Nat) (hN : 0 < N) (hx : x < N) :
    ((x + (N - a % N)) % N + a) % N = x := by
  have hlt : a % N < N := Nat.mod_lt a hN
  have hdiv : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hmod1 : ((x + (N - a % N)) % N + a) % N = (x + (N - a % N) + a) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x + (N - a % N) + a = x + N * (a / N + 1) := by
    have hmul : N * (a / N + 1) = N * (a / N) + N := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hmod1, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem polyProd_const_one (N : Nat) (P : Nat → Nat → Nat) (x y : Nat) :
    ∀ m, polyProd N P (fun _ _ => 1) x y m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [polyProd, polyProd_const_one N P x y m]
    decide

private theorem polyProdPair_const_one (N : Nat) (P : Nat → Nat → Nat) (x y h : Nat) :
    ∀ m, polyProdPair N P (fun _ _ => 1) x y h m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [polyProdPair, polyProdPair_const_one N P x y h m]
    decide

/-- Exact sharpness of `s3_poly_pet_vdc_step` at `f0 ≡ 1`, `fs ≡ 1`: both sides equal `(N : Int) ^ 4`. -/
theorem s3_poly_pet_vdc_step_sharp_const_one (N m : Nat) (P : Nat → Nat → Nat) :
    T_polyZ N m P (fun _ => 1) (fun _ _ => 1) * T_polyZ N m P (fun _ => 1) (fun _ _ => 1) =
      (N : Int) * intFinSum (fun h => intFinSum (fun x => intFinSum (fun y => polyProdPair N P (fun _ _ => 1) x y h m) N) N) N := by
  have hT : T_polyZ N m P (fun _ => 1) (fun _ _ => 1) = (N : Int) * (N : Int) := by
    unfold T_polyZ
    have hinner : ∀ x, x < N →
        (1 : Int) * intFinSum (fun y => polyProd N P (fun _ _ => 1) x y m) N = (N : Int) := by
      intro x _
      rw [Int.one_mul, intFinSum_congr N (fun y _ => polyProd_const_one N P x y m), intFinSum_const, Int.mul_one]
    rw [intFinSum_congr N hinner, intFinSum_const]
  have hR : intFinSum (fun h => intFinSum (fun x => intFinSum (fun y => polyProdPair N P (fun _ _ => 1) x y h m) N) N) N =
      (N : Int) * ((N : Int) * (N : Int)) := by
    have h1 : ∀ h, h < N →
        intFinSum (fun x => intFinSum (fun y => polyProdPair N P (fun _ _ => 1) x y h m) N) N =
        (N : Int) * (N : Int) := by
      intro h _
      have h2 : ∀ x, x < N →
          intFinSum (fun y => polyProdPair N P (fun _ _ => 1) x y h m) N = (N : Int) := by
        intro x _
        rw [intFinSum_congr N (fun y _ => polyProdPair_const_one N P x y h m), intFinSum_const, Int.mul_one]
      rw [intFinSum_congr N h2, intFinSum_const]
    rw [intFinSum_congr N h1, intFinSum_const]
  rw [hT, hR]
  grind

/-- Exact evaluation of unnormalized Gowers energy on the constant-1 function: `Uk1 N r 1 = N^(r + 2)`. -/
theorem s4_uk1_const_one (N : Nat) : ∀ r, Uk1 N r (fun _ => 1) = (N : Int) ^ (r + 2)
  | 0 => by
    unfold Uk1
    rw [intFinSum_const, Int.mul_one]
    grind
  | r + 1 => by
    unfold Uk1
    have hder : ∀ h, h < N → Uk1 N r (derivZ N (fun _ => 1) h) = (N : Int) ^ (r + 2) := by
      intro h _
      have hcongr : Uk1 N r (derivZ N (fun _ => 1) h) = Uk1 N r (fun _ => 1) := by
        apply Uk1_congr N r
        intro _ _
        unfold derivZ
        rfl
      rw [hcongr, s4_uk1_const_one N r]
    rw [intFinSum_congr N hder, intFinSum_const, Int.mul_comm, ← Int.pow_succ]

/-- Exact sharpness of `s4_uk_monotonicity_tower` at `f ≡ 1` for every `N, r`. -/
theorem s4_uk_monotonicity_tower_sharp_one (N r : Nat) :
    Uk1 N r (fun _ => 1) * Uk1 N r (fun _ => 1) = ((N : Int) ^ (r + 1)) * Uk1 N (r + 1) (fun _ => 1) := by
  rw [s4_uk1_const_one N r, s4_uk1_const_one N (r + 1), ← Int.pow_add, ← Int.pow_add]
  congr 1
  omega

/-- Exact sharpness of `s4_u1_le_uk_tower` at `f ≡ 1` for every `N, r`. -/
theorem s4_u1_le_uk_tower_sharp_one (N r : Nat) :
    (Uk1 N 0 (fun _ => 1)) ^ (2 ^ r) = ((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r (fun _ => 1) := by
  rw [s4_uk1_const_one N 0, s4_uk1_const_one N r, ← Int.pow_mul, ← Int.pow_add]
  congr 1
  have hge : r + 2 <= 2 ^ (r + 1) := by
    induction r with
    | zero => omega
    | succ q ihq =>
      rw [Nat.pow_succ]
      omega
  have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by
    rw [Nat.pow_succ]
    omega
  omega

theorem hasSignPolyDeg_congr (N : Nat) :
    ∀ r (φ ψ : Nat → Int), (∀ x, x < N → φ x = ψ x) → HasSignPolyDeg N r φ → HasSignPolyDeg N r ψ
  | 0, φ, ψ, hfg, ⟨hsq, hconst⟩ => by
    refine ⟨fun x hx => by rw [← hfg x hx]; exact hsq x hx,
            fun x y hx hy => by rw [← hfg x hx, ← hfg y hy]; exact hconst x y hx hy⟩
  | r + 1, φ, ψ, hfg, ⟨hsq, hder⟩ => by
    refine ⟨fun x hx => by rw [← hfg x hx]; exact hsq x hx, ?_⟩
    intro h hh
    apply hasSignPolyDeg_congr N r (derivZ N φ h) (derivZ N ψ h)
    · intro x hx
      have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      unfold derivZ
      rw [hfg x hx, hfg ((x + h) % N) (Nat.mod_lt _ hN)]
    · exact hder h hh

theorem hasSignPolyDeg_const (N : Nat) (c : Int) (hc : c * c = 1) :
    ∀ r, HasSignPolyDeg N r (fun _ => c)
  | 0 => ⟨fun _ _ => hc, fun _ _ _ _ => rfl⟩
  | r + 1 => by
    refine ⟨fun _ _ => hc, fun h _ => ?_⟩
    have h1 : HasSignPolyDeg N r (fun _ => (1 : Int)) := hasSignPolyDeg_const N 1 (by decide) r
    exact hasSignPolyDeg_congr N r (fun _ => 1) (derivZ N (fun _ => c) h)
      (fun _ _ => by unfold derivZ; exact hc.symm) h1

theorem hasSignPolyDeg_mono (N : Nat) :
    ∀ r (φ : Nat → Int), HasSignPolyDeg N r φ → HasSignPolyDeg N (r + 1) φ
  | 0, φ, ⟨hsq, hconst⟩ => by
    refine ⟨hsq, fun h _ => ?_⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      unfold derivZ
      rw [hconst ((x + h) % N) x (Nat.mod_lt _ hN) hx, hsq x hx]
      decide
    · intro x y hx hy
      have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      unfold derivZ
      rw [hconst ((x + h) % N) x (Nat.mod_lt _ hN) hx,
          hconst ((y + h) % N) y (Nat.mod_lt _ hN) hy,
          hsq x hx, hsq y hy]
  | r + 1, φ, ⟨hsq, hder⟩ =>
    ⟨hsq, fun h hh => hasSignPolyDeg_mono N r (derivZ N φ h) (hder h hh)⟩

theorem hasSignPolyDeg_neg (N : Nat) :
    ∀ r (φ : Nat → Int), HasSignPolyDeg N r φ → HasSignPolyDeg N r (fun x => -φ x)
  | 0, φ, ⟨hsq, hconst⟩ => by
    refine ⟨fun x hx => by have := hsq x hx; grind,
            fun x y hx hy => by dsimp only; rw [hconst x y hx hy]⟩
  | r + 1, φ, ⟨hsq, hder⟩ => by
    refine ⟨fun x hx => by have := hsq x hx; grind, fun h hh => ?_⟩
    exact hasSignPolyDeg_congr N r (derivZ N φ h) (derivZ N (fun x => -φ x) h)
      (fun x _ => by unfold derivZ; grind) (hder h hh)

theorem hasSignPolyDeg_shift (N : Nat) (hN : 0 < N) (t : Nat) :
    ∀ r (φ : Nat → Int), HasSignPolyDeg N r φ → HasSignPolyDeg N r (fun x => φ ((x + t) % N))
  | 0, φ, ⟨hsq, hconst⟩ =>
    ⟨fun x _ => hsq ((x + t) % N) (Nat.mod_lt _ hN),
     fun x y _ _ => hconst ((x + t) % N) ((y + t) % N) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)⟩
  | r + 1, φ, ⟨hsq, hder⟩ => by
    refine ⟨fun x _ => hsq ((x + t) % N) (Nat.mod_lt _ hN), fun h hh => ?_⟩
    have hsh := hasSignPolyDeg_shift N hN t r (derivZ N φ h) (hder h hh)
    apply hasSignPolyDeg_congr N r (fun x => derivZ N φ h ((x + t) % N))
      (derivZ N (fun x => φ ((x + t) % N)) h)
    · intro x _
      unfold derivZ
      congr 2
      rw [Nat.add_mod ((x + t) % N) h, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((x + h) % N) t, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    · exact hsh

/-- Explicit non-vacuity witness of a genuine degree-1 (non-constant) sign polynomial
    `φ₁(x) = (-1)^x` on every even modulus `N = 2 * k` (`k > 0`). -/
theorem nonvacuity_signPolyDeg_deg1_even (k : Nat) (hk : 0 < k) :
    let φ₁ : Nat → Int := fun x => if x % 2 = 0 then 1 else -1
    HasSignPolyDeg (2 * k) 1 φ₁ ∧ ¬ HasSignPolyDeg (2 * k) 0 φ₁ := by
  intro φ₁
  have hsq : ∀ x, x < 2 * k → φ₁ x * φ₁ x = 1 := by
    intro x _
    dsimp [φ₁]
    split <;> decide
  constructor
  · refine ⟨hsq, fun h _ => ?_⟩
    have hmod2 : ∀ a, (a % (2 * k)) % 2 = a % 2 := fun a => Nat.mod_mod_of_dvd a ⟨k, rfl⟩
    by_cases hh2 : h % 2 = 0
    · apply hasSignPolyDeg_congr (2 * k) 0 (fun _ => 1) (derivZ (2 * k) φ₁ h)
      · intro x _
        unfold derivZ
        dsimp [φ₁]
        rw [hmod2 (x + h)]
        by_cases hx2 : x % 2 = 0
        · have : (x + h) % 2 = 0 := by omega
          simp [hx2, this]
        · have : (x + h) % 2 ≠ 0 := by omega
          simp [hx2, this]
      · exact hasSignPolyDeg_const (2 * k) 1 (by decide) 0
    · apply hasSignPolyDeg_congr (2 * k) 0 (fun _ => -1) (derivZ (2 * k) φ₁ h)
      · intro x _
        unfold derivZ
        dsimp [φ₁]
        rw [hmod2 (x + h)]
        by_cases hx2 : x % 2 = 0
        · have : (x + h) % 2 ≠ 0 := by omega
          simp [hx2, this]
        · have : (x + h) % 2 = 0 := by omega
          simp [hx2, this]
      · exact hasSignPolyDeg_const (2 * k) (-1) (by decide) 0
  · intro h0
    have heq := h0.2 0 1 (by omega) (by omega)
    dsimp [φ₁] at heq
    omega

/-- Explicit non-vacuity witness of a genuine quadratic degree-2 sign polynomial
    `φ₂(x) = (-1)^{C(x, 2)}` on every modulus `N = 4 * k` (`k > 0`). -/
theorem nonvacuity_signPolyDeg_deg2_mul4 (k : Nat) (hk : 0 < k) :
    let φ₂ : Nat → Int := fun x => if x % 4 < 2 then 1 else -1
    HasSignPolyDeg (4 * k) 2 φ₂ ∧ ¬ HasSignPolyDeg (4 * k) 1 φ₂ := by
  intro φ₂
  let φ₁ : Nat → Int := fun x => if x % 2 = 0 then 1 else -1
  have h1deg : HasSignPolyDeg (4 * k) 1 φ₁ := by
    have h := (nonvacuity_signPolyDeg_deg1_even (2 * k) (by omega)).1
    have h4 : 2 * (2 * k) = 4 * k := by omega
    rw [h4] at h
    exact h
  have hmod4 : ∀ a, (a % (4 * k)) % 4 = a % 4 := fun a => Nat.mod_mod_of_dvd a ⟨k, rfl⟩
  have hsq : ∀ x, x < 4 * k → φ₂ x * φ₂ x = 1 := by
    intro x _
    dsimp [φ₂]
    split <;> decide
  constructor
  · refine ⟨hsq, fun h _ => ?_⟩
    have hcases : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · apply hasSignPolyDeg_congr (4 * k) 1 (fun _ => 1) (derivZ (4 * k) φ₂ h)
      · intro x _
        unfold derivZ
        dsimp [φ₂]
        rw [hmod4 (x + h)]
        have : (x + h) % 4 = x % 4 := by omega
        rw [this]
        split <;> decide
      · exact hasSignPolyDeg_const (4 * k) 1 (by decide) 1
    · apply hasSignPolyDeg_congr (4 * k) 1 φ₁ (derivZ (4 * k) φ₂ h)
      · intro x _
        unfold derivZ
        dsimp [φ₁, φ₂]
        rw [hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 1 := by omega
          simp [hx2, r0, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 2 := by omega
          simp [hx2, r1, hxh]
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 3 := by omega
          simp [hx2, r2, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 0 := by omega
          simp [hx2, r3, hxh]
      · exact h1deg
    · apply hasSignPolyDeg_congr (4 * k) 1 (fun _ => -1) (derivZ (4 * k) φ₂ h)
      · intro x _
        unfold derivZ
        dsimp [φ₂]
        rw [hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have hxh : (x + h) % 4 = 2 := by omega
          simp [r0, hxh]
        · have hxh : (x + h) % 4 = 3 := by omega
          simp [r1, hxh]
        · have hxh : (x + h) % 4 = 0 := by omega
          simp [r2, hxh]
        · have hxh : (x + h) % 4 = 1 := by omega
          simp [r3, hxh]
      · exact hasSignPolyDeg_const (4 * k) (-1) (by decide) 1
    · apply hasSignPolyDeg_congr (4 * k) 1 (fun x => -φ₁ x) (derivZ (4 * k) φ₂ h)
      · intro x _
        unfold derivZ
        dsimp [φ₁, φ₂]
        rw [hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 3 := by omega
          simp [hx2, r0, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 0 := by omega
          simp [hx2, r1, hxh]
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 1 := by omega
          simp [hx2, r2, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 2 := by omega
          simp [hx2, r3, hxh]
      · exact hasSignPolyDeg_neg (4 * k) 1 φ₁ h1deg
  · intro h1
    have hd1 := h1.2 1 (by omega)
    have heq := hd1.2 0 1 (by omega) (by omega)
    unfold derivZ at heq
    dsimp [φ₂] at heq
    have hm1 : (0 + 1) % (4 * k) = 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (1 + 1) % (4 * k) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at heq
    omega

/-- Explicit non-vacuity witness of a genuine cubic degree-3 sign polynomial
    `φ₃(x) = (-1)^{C(x, 3)}` on every modulus `N = 4 * k` (`k > 0`). -/
theorem nonvacuity_signPolyDeg_deg3_mul4 (k : Nat) (hk : 0 < k) :
    let φ₃ : Nat → Int := fun x => if x % 4 = 3 then -1 else 1
    HasSignPolyDeg (4 * k) 3 φ₃ ∧ ¬ HasSignPolyDeg (4 * k) 2 φ₃ := by
  intro φ₃
  let φ₁ : Nat → Int := fun x => if x % 2 = 0 then 1 else -1
  let φ₂ : Nat → Int := fun x => if x % 4 < 2 then 1 else -1
  have h1deg : HasSignPolyDeg (4 * k) 1 φ₁ := by
    have h := (nonvacuity_signPolyDeg_deg1_even (2 * k) (by omega)).1
    have h4 : 2 * (2 * k) = 4 * k := by omega
    rw [h4] at h
    exact h
  have h2pair := nonvacuity_signPolyDeg_deg2_mul4 k hk
  have h2deg : HasSignPolyDeg (4 * k) 2 φ₂ := h2pair.1
  have h2not1 : ¬ HasSignPolyDeg (4 * k) 1 φ₂ := h2pair.2
  have hmod4 : ∀ a, (a % (4 * k)) % 4 = a % 4 := fun a => Nat.mod_mod_of_dvd a ⟨k, rfl⟩
  have hsq : ∀ x, x < 4 * k → φ₃ x * φ₃ x = 1 := by
    intro x _
    dsimp [φ₃]
    split <;> decide
  have hd1_eq : ∀ x, x < 4 * k → φ₂ x = derivZ (4 * k) φ₃ 1 x := by
    intro x _
    unfold derivZ
    dsimp [φ₂, φ₃]
    rw [hmod4 (x + 1)]
    have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx4 with r0 | r1 | r2 | r3
    · have hxh : (x + 1) % 4 = 1 := by omega
      simp [r0, hxh]
    · have hxh : (x + 1) % 4 = 2 := by omega
      simp [r1, hxh]
    · have hxh : (x + 1) % 4 = 3 := by omega
      simp [r2, hxh]
    · have hxh : (x + 1) % 4 = 0 := by omega
      simp [r3, hxh]
  constructor
  · refine ⟨hsq, fun h _ => ?_⟩
    have hcases : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · apply hasSignPolyDeg_congr (4 * k) 2 (fun _ => 1) (derivZ (4 * k) φ₃ h)
      · intro x _
        unfold derivZ
        dsimp [φ₃]
        rw [hmod4 (x + h)]
        have : (x + h) % 4 = x % 4 := by omega
        rw [this]
        split <;> decide
      · exact hasSignPolyDeg_const (4 * k) 1 (by decide) 2
    · apply hasSignPolyDeg_congr (4 * k) 2 φ₂ (derivZ (4 * k) φ₃ h)
      · intro x _
        unfold derivZ
        dsimp [φ₂, φ₃]
        rw [hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have hxh : (x + h) % 4 = 1 := by omega
          simp [r0, hxh]
        · have hxh : (x + h) % 4 = 2 := by omega
          simp [r1, hxh]
        · have hxh : (x + h) % 4 = 3 := by omega
          simp [r2, hxh]
        · have hxh : (x + h) % 4 = 0 := by omega
          simp [r3, hxh]
      · exact h2deg
    · apply hasSignPolyDeg_congr (4 * k) 2 φ₁ (derivZ (4 * k) φ₃ h)
      · intro x _
        unfold derivZ
        dsimp [φ₁, φ₃]
        rw [hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 2 := by omega
          simp [hx2, r0, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 3 := by omega
          simp [hx2, r1, hxh]
        · have hx2 : x % 2 = 0 := by omega
          have hxh : (x + h) % 4 = 0 := by omega
          simp [hx2, r2, hxh]
        · have hx2 : x % 2 ≠ 0 := by omega
          have hxh : (x + h) % 4 = 1 := by omega
          simp [hx2, r3, hxh]
      · exact hasSignPolyDeg_mono (4 * k) 1 φ₁ h1deg
    · have hsh : HasSignPolyDeg (4 * k) 2 (fun x => -φ₂ ((x + 1) % (4 * k))) :=
        hasSignPolyDeg_neg (4 * k) 2 (fun x => φ₂ ((x + 1) % (4 * k)))
          (hasSignPolyDeg_shift (4 * k) (by omega) 1 2 φ₂ h2deg)
      apply hasSignPolyDeg_congr (4 * k) 2 (fun x => -φ₂ ((x + 1) % (4 * k))) (derivZ (4 * k) φ₃ h)
      · intro x _
        unfold derivZ
        dsimp [φ₂, φ₃]
        rw [hmod4 (x + 1), hmod4 (x + h)]
        have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hx4 with r0 | r1 | r2 | r3
        · have h1x : (x + 1) % 4 = 1 := by omega
          have hxh : (x + h) % 4 = 3 := by omega
          simp [r0, h1x, hxh]
        · have h1x : (x + 1) % 4 = 2 := by omega
          have hxh : (x + h) % 4 = 0 := by omega
          simp [r1, h1x, hxh]
        · have h1x : (x + 1) % 4 = 3 := by omega
          have hxh : (x + h) % 4 = 1 := by omega
          simp [r2, h1x, hxh]
        · have h1x : (x + 1) % 4 = 0 := by omega
          have hxh : (x + h) % 4 = 2 := by omega
          simp [r3, h1x, hxh]
      · exact hsh
  · intro hdeg2
    have hd1 : HasSignPolyDeg (4 * k) 1 (derivZ (4 * k) φ₃ 1) := hdeg2.2 1 (by omega)
    exact h2not1 (hasSignPolyDeg_congr (4 * k) 1 (derivZ (4 * k) φ₃ 1) φ₂
      (fun x hx => (hd1_eq x hx).symm) hd1)

private theorem hasSignPolyDeg_sq (N : Nat) :
    ∀ r (φ : Nat → Int), HasSignPolyDeg N r φ → ∀ x, x < N → φ x * φ x = 1
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

private theorem le_two_pow_succ : ∀ r, r + 2 <= 2 ^ (r + 1)
  | 0 => by omega
  | q + 1 => by
    have ih := le_two_pow_succ q
    have hp : 2 ^ (q + 2) = 2 ^ (q + 1) * 2 := Nat.pow_succ 2 (q + 1)
    omega

/-- Exact sharpness of `s4_poly_correlation_converse`: for EVERY degree-`r` sign polynomial `φ`,
    taking `f = φ` attains exact equality in `(∑ φ * φ)^(2^(r + 1)) = N^(2^(r + 1) - r - 2) * Uk1 N r φ`. -/
theorem s4_poly_correlation_converse_sharp (N : Nat) (hN : 0 < N) (r : Nat) (φ : Nat → Int)
    (hdeg : HasSignPolyDeg N r φ) :
    (intFinSum (fun x => φ x * φ x) N) ^ (2 ^ (r + 1)) = ((N : Int) ^ (2 ^ (r + 1) - r - 2)) * Uk1 N r φ := by
  have hsq := hasSignPolyDeg_sq N r φ hdeg
  have hsum : intFinSum (fun x => φ x * φ x) N = (N : Int) := by
    rw [intFinSum_congr N hsq, intFinSum_const, Int.mul_one]
  have hUk : Uk1 N r φ = (N : Int) ^ (r + 2) := by
    have h1 : Uk1 N r (fun x => (1 : Int) * φ x) = Uk1 N r (fun _ => 1) :=
      s4_uk_degree_r_sign_phase_invariance N hN r (fun _ => 1) φ hdeg
    have h2 : Uk1 N r φ = Uk1 N r (fun x => (1 : Int) * φ x) := by
      apply Uk1_congr N r
      intro _ _
      rw [Int.one_mul]
    rw [h2, h1, s4_uk1_const_one N r]
  rw [hsum, hUk, ← Int.pow_add]
  congr 1
  have hge : r + 2 <= 2 ^ (r + 1) := le_two_pow_succ r
  omega

private theorem int_one_pow : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, int_one_pow n, Int.one_mul]

private theorem int_pow_two_mul_of_sq_one {c : Int} (hc : c * c = 1) : ∀ q, c ^ (2 * q) = 1
  | 0 => by simp
  | q + 1 => by
    have he : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [he, Int.pow_add, int_pow_two_mul_of_sq_one hc q, Int.one_mul]
    have h2 : c ^ 2 = c * c := by grind
    rw [h2, hc]

private theorem hasSignPolyDeg_odd_deg1_const (N : Nat) (hodd : N % 2 = 1) (φ : Nat → Int)
    (h1 : HasSignPolyDeg N 1 φ) : ∀ x y, x < N → y < N → φ x = φ y := by
  by_cases hN1 : N = 1
  · intro x y hx hy
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    rfl
  · have hNge : 1 < N := by omega
    have hsq : ∀ x, x < N → φ x * φ x = 1 := h1.1
    have hd1 : HasSignPolyDeg N 0 (derivZ N φ 1) := h1.2 1 hNge
    let c : Int := derivZ N φ 1 0
    have hc_sq : c * c = 1 := hd1.1 0 (by omega)
    have hstep : ∀ k, k < N → φ ((k + 1) % N) = c * φ k := by
      intro k hk
      have hdk : derivZ N φ 1 k = c := hd1.2 k 0 hk (by omega)
      unfold derivZ at hdk
      have hfk : φ k * φ k = 1 := hsq k hk
      have hmul : φ k * (φ k * φ ((k + 1) % N)) = φ k * c := by rw [hdk]
      have hre : φ k * (φ k * φ ((k + 1) % N)) = (φ k * φ k) * φ ((k + 1) % N) := by grind
      rw [hre, hfk, Int.one_mul, Int.mul_comm] at hmul
      exact hmul
    have hpow : ∀ k, k < N → φ k = c ^ k * φ 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Int.pow_zero, Int.one_mul]
      | succ j ih =>
        intro hj1
        have hj : j < N := by omega
        have hst := hstep j hj
        rw [Nat.mod_eq_of_lt hj1] at hst
        rw [hst, ih hj, ← Int.mul_assoc, Int.mul_comm c (c ^ j), ← Int.pow_succ]
    have hwrap : φ 0 = c ^ N * φ 0 := by
      have hNm1 : N - 1 < N := by omega
      have hst := hstep (N - 1) hNm1
      have hmod0 : (N - 1 + 1) % N = 0 := by
        have he : N - 1 + 1 = N := by omega
        rw [he, Nat.mod_self]
      rw [hmod0] at hst
      have he : (N - 1) + 1 = N := by omega
      calc φ 0 = c * φ (N - 1) := hst
        _ = c * (c ^ (N - 1) * φ 0) := by rw [hpow (N - 1) hNm1]
        _ = (c ^ (N - 1) * c) * φ 0 := by rw [← Int.mul_assoc, Int.mul_comm c (c ^ (N - 1))]
        _ = c ^ ((N - 1) + 1) * φ 0 := by rw [← Int.pow_succ]
        _ = c ^ N * φ 0 := by rw [he]
    have hcN : c ^ N = c := by
      have hdiv : N = 2 * (N / 2) + 1 := by omega
      rw [hdiv, Int.pow_succ, int_pow_two_mul_of_sq_one hc_sq (N / 2), Int.one_mul]
    rw [hcN] at hwrap
    have hc1 : c = 1 := by
      have h0sq : φ 0 * φ 0 = 1 := hsq 0 (by omega)
      have hmul : φ 0 * φ 0 = (c * φ 0) * φ 0 := by
        conv => lhs; arg 1; rw [hwrap]
      have hre : (c * φ 0) * φ 0 = c * (φ 0 * φ 0) := by grind
      rw [hre, h0sq, Int.mul_one] at hmul
      exact hmul.symm
    intro x y hx hy
    rw [hpow x hx, hpow y hy, hc1, int_one_pow, int_one_pow]

/-- Exact structural boundary for `HasSignPolyDeg`: because real sign phases take values in `{-1, +1}`
    (order dividing `2`) rather than complex `N`-th roots of unity, every degree-`r` sign polynomial
    on an odd modulus `N` collapses to a constant `±1`. -/
theorem hasSignPolyDeg_odd_const (N : Nat) (hodd : N % 2 = 1) :
    ∀ r (φ : Nat → Int), HasSignPolyDeg N r φ → ∀ x y, x < N → y < N → φ x = φ y
  | 0, _, h => h.2
  | r + 1, φ, ⟨hsq, hder⟩ => by
    have hdeg1 : HasSignPolyDeg N 1 φ := by
      refine ⟨hsq, fun h hh => ?_⟩
      refine ⟨?_, hasSignPolyDeg_odd_const N hodd r (derivZ N φ h) (hder h hh)⟩
      intro x hx
      have hN : 0 < N := by omega
      unfold derivZ
      have h1 := hsq x hx
      have h2 := hsq ((x + h) % N) (Nat.mod_lt _ hN)
      have hre : (φ x * φ ((x + h) % N)) * (φ x * φ ((x + h) % N)) =
          (φ x * φ x) * (φ ((x + h) % N) * φ ((x + h) % N)) := by grind
      rw [hre, h1, h2, Int.one_mul]
    exact hasSignPolyDeg_odd_deg1_const N hodd φ hdeg1

end Erdos142.S3S4PolySzemUkUnify
