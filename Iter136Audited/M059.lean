set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M059 — Exact Gowers 1998 Single-Round `4-AP -> U^3 -> U^2` Derivative Bridge on `Z/NZ`

- **Original atlas filename:** `Z_M03_Gowers98_SingleRound_Bridge.lean`
- **Namespace:** `Erdos142.ZM03Gowers98Bridge`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to syntactic/tactic issues: `intFinSum_swap` zero-case
rewriting, single-line `;` tactic sequencing inside `by` blocks, `Int.le_total 1 S`
missing `S = 1` in the `Or.inr` branch of `int_cs_1d`/`int_cs_2d`, `Int.ofNat_pos`
renaming (`Int.natCast_pos`), and `Nat.add_mod`/`Nat.mul_mod` rewriting direction
mismatches. No mathematical defects were found in any of the 29 original theorem
statements. All 29 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core.

**Exact formal boundary:** This module unconditionally machine-checks, for all
`N > 0` (and `gcd(N, 6) = 1` witnessed by modular inverses `inv2, inv3` where
required):
1. Finite signed-sum algebra, 1D/2D integer Cauchy-Schwarz, and exact additive,
   negation, and coprime-scaling bijections on `Z/NZ`;
2. The exact 2-term balanced 4-AP telescoping identity
   `N^2 * T4(A) - |A|^4 = N * T4(f, 1_A, 1_A, 1_A) + |A| * T4(f, 1_A, 1_A, 1)`
   for the balanced function `f = N * 1_A - |A|`;
3. The sharp constant-1 bounded 4-AP `U^3` Generalized von Neumann inequality
   `T4(f0, f1, f2, f3)^8 <= N^12 * U3_Z(f0)` whenever `f1, f2, f3` are bounded by
   `1` in absolute value;
4. The exact homogeneous 4-AP -> `U^3` lower bound
   `(N^2 * T4(A) - |A|^4)^8 <= 256 * N^20 * U3_Z(f)` and its 4-AP-free corollary
   `(|A|^4 - N^2 * |A|)^8 <= 256 * N^20 * U3_Z(f)` when `T4(A) = |A|`; and
5. The exact `U^3`-to-`U^2` derivative averaging pigeonhole: for every `N > 0` and
   every `f : Z/NZ -> Int`, there exists `h0 < N` with `U3_Z(f) <= N * U2_Z(Delta_{h0} f)`.

Note that `z_u3_exists_dense_u2_derivative` ranges over all `h0 < N` (including
the diagonal shift `h0 = 0`); the full Gowers 1998 `U^3` inverse theorem (popularity
over many nonzero shifts, Balog-Szemerédi-Gowers, Freiman-Ruzsa, quadratic phase
correlation, and density increment on Bohr sets or progressions) is NOT formalized
in this file.
-/

namespace Erdos142.ZM03Gowers98Bridge

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact Modular Bijections on `Z/NZ` -/

def indInt (b : Bool) : Int := if b then 1 else 0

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

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_sub f g k]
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
    ∀ k, (∀ i, i < k → f i ≤ g i) → intFinSum f k ≤ intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then g i else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sum_sq_le_2 (u v : Int) : (u + v) * (u + v) ≤ 2 * (u * u + v * v) := by
  have h := int_sq_nonneg (u - v)
  grind

theorem int_sum_pow8_le_128 (u v : Int) : (u + v) ^ 8 ≤ 128 * (u ^ 8 + v ^ 8) := by
  have h1 := int_sum_sq_le_2 u v
  have h2 := int_sq_le_sq (int_sq_nonneg (u + v)) h1
  have h3 := int_sum_sq_le_2 (u * u) (v * v)
  have h23 : ((u + v) * (u + v)) * ((u + v) * (u + v)) ≤
      8 * ((u * u) * (u * u) + (v * v) * (v * v)) := by
    have hm := Int.mul_le_mul_of_nonneg_left h3 (by omega : (0 : Int) ≤ 4)
    have hre : (2 * (u * u + v * v)) * (2 * (u * u + v * v)) =
        4 * ((u * u + v * v) * (u * u + v * v)) := by grind
    rw [hre] at h2
    omega
  have h4 := int_sq_le_sq (int_sq_nonneg ((u + v) * (u + v))) h23
  have h5 := int_sum_sq_le_2 ((u * u) * (u * u)) ((v * v) * (v * v))
  have h45 : (((u + v) * (u + v)) * ((u + v) * (u + v))) *
             (((u + v) * (u + v)) * ((u + v) * (u + v))) ≤
             128 * ((((u * u) * (u * u)) * ((u * u) * (u * u))) +
                    (((v * v) * (v * v)) * ((v * v) * (v * v)))) := by
    have hm := Int.mul_le_mul_of_nonneg_left h5 (by omega : (0 : Int) ≤ 64)
    have hre : (8 * ((u * u) * (u * u) + (v * v) * (v * v))) *
               (8 * ((u * u) * (u * u) + (v * v) * (v * v))) =
               64 * (((u * u) * (u * u) + (v * v) * (v * v)) *
                     ((u * u) * (u * u) + (v * v) * (v * v))) := by grind
    rw [hre] at h4
    omega
  have hl : (u + v) ^ 8 =
      (((u + v) * (u + v)) * ((u + v) * (u + v))) *
      (((u + v) * (u + v)) * ((u + v) * (u + v))) := by grind
  have hr : u ^ 8 + v ^ 8 =
      (((u * u) * (u * u)) * ((u * u) * (u * u))) +
      (((v * v) * (v * v)) * ((v * v) * (v * v))) := by grind
  rw [hl, hr]
  exact h45

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) ≤
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 ≤ A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 ≤ B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 ≤ (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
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
      · have hsq : 1 ≤ S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 ≤ S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 ≤ -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 ≤ (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S ≤ A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S ≤ A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m ≤ (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

theorem int_cs_2d (a b : Nat → Nat → Int) (m : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m) ≤
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) m) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) m) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) m) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) m) m
  have hA : 0 ≤ A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _))
  have hB : 0 ≤ B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 ≤ (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg m (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) m) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) m =
          (t * t) * intFinSum (fun j => a i j * a i j) m +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) m +
          (s * s) * intFinSum (fun j => b i j * b i j) m := by
        intro i _
        rw [intFinSum_congr m (fun j _ => by grind : ∀ j, j < m →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 ≤ S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 ≤ S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 ≤ -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 ≤ (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S ≤ A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S ≤ A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    unfold r
    rw [Nat.add_mod_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hsp1 := intFinSum_split (fun x => f ((x + r) % N)) a r
  rw [← hsplit] at hsp1
  rw [hsp1]
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hsp2 := intFinSum_split f r a
  have hsplit2 : r + a = N := by omega
  rw [hsplit2] at hsp2
  rw [h1, h2, Int.add_comm, hsp2]

/-- **EXACT BIJECTIVE MODULAR SCALING ON `Z/NZ`**:
    Whenever `c` has a modular inverse `inv` (`(c * inv) % N = 1`),
    `∑_{x < N} f ((c * x) % N) = ∑_{x < N} f x`. -/
theorem intFinSum_mod_scale_eq (N c inv : Nat) (hN : 0 < N) (hinv : (c * inv) % N = 1) (f : Nat → Int) :
    intFinSum (fun x => f ((c * x) % N)) N = intFinSum f N := by
  have hbij : ∀ x y, x < N → y < N → ((c * x) % N = y ↔ x = (inv * y) % N) := by
    intro x y hx hy
    constructor
    · intro heq
      have h1 : (inv * (c * x)) % N = (inv * y) % N := by
        rw [← Nat.mul_mod_mod, heq]
      have h2 : (inv * (c * x)) % N = x := by
        have hass : inv * (c * x) = (c * inv) * x := by grind
        rw [hass, ← Nat.mod_mul_mod, hinv, Nat.one_mul, Nat.mod_eq_of_lt hx]
      rw [h2] at h1
      exact h1
    · intro heq
      subst heq
      rw [Nat.mul_mod_mod]
      have hass : c * (inv * y) = (c * inv) * y := by grind
      rw [hass, ← Nat.mod_mul_mod, hinv, Nat.one_mul, Nat.mod_eq_of_lt hy]
  have h1 : intFinSum (fun x => f ((c * x) % N)) N =
            intFinSum (fun x => intFinSum (fun y => if y = (c * x) % N then f y else 0) N) N := by
    apply intFinSum_congr N
    intro x _
    exact (intFinSum_indicator f ((c * x) % N) N (Nat.mod_lt _ hN)).symm
  rw [h1, intFinSum_swap]
  apply intFinSum_congr N
  intro y hy
  have h2 : ∀ x, x < N → (if y = (c * x) % N then f y else 0) = if x = (inv * y) % N then f y else 0 := by
    intro x hx
    by_cases heq : (c * x) % N = y
    · have hleft : y = (c * x) % N := heq.symm
      have hright : x = (inv * y) % N := (hbij x y hx hy).mp heq
      split
      · rfl
      · contradiction
    · have hne : x ≠ (inv * y) % N := fun h => heq ((hbij x y hx hy).mpr h)
      have hne2 : y ≠ (c * x) % N := fun h => heq h.symm
      split
      · contradiction
      · rfl
  rw [intFinSum_congr N h2, intFinSum_indicator (fun _ => f y) ((inv * y) % N) N (Nat.mod_lt _ hN)]

theorem intFinSum_mod_neg_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    intFinSum (fun x => f ((N - x % N) % N)) N = intFinSum f N := by
  by_cases hN1 : N = 1
  · subst hN1
    simp [intFinSum]
  · have hinv : ((N - 1) * (N - 1)) % N = 1 := by
      have he : (N - 1) * (N - 1) = 1 + (N - 2) * N := by
        let k := N - 2
        have hN2 : N = k + 2 := by omega
        have hN1' : N - 1 = k + 1 := by omega
        have hN2' : N - 2 = k := rfl
        rw [hN1', hN2', hN2]
        grind
      rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hcon : ∀ x, x < N → f ((N - x % N) % N) = f (((N - 1) * x) % N) := by
      intro x hx
      congr 1
      rw [Nat.mod_eq_of_lt hx]
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have he : (N - 1) * x = (N - x) + (x - 1) * N := by
          let u := x - 1
          let v := N - x - 1
          have hx' : x = u + 1 := by omega
          have hN' : N = u + v + 2 := by omega
          have hN1' : N - 1 = u + v + 1 := by omega
          have hNx' : N - x = v + 1 := by omega
          have hx1' : x - 1 = u := rfl
          rw [hN1', hNx', hx1', hx', hN']
          grind
        rw [he, Nat.add_mul_mod_self_right]
    rw [intFinSum_congr N hcon]
    exact intFinSum_mod_scale_eq N (N - 1) (N - 1) hN hinv f

/-! ### Part 2: Exact 2-Term Balanced 4-AP Identity & Sharp Constant-1 `U^3` GvN on `Z/NZ` -/

def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

def cardZ (N : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) N

def T4_Z (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N) N

def T4_setZ (N : Nat) (A : Nat → Bool) : Int :=
  T4_Z N (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x))

def derivZ (N : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f ((x + h) % N)

def U2_Z (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => let s := intFinSum (fun x => derivZ N f h x) N; s * s) N

def U3_Z (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 =>
    let s := intFinSum (fun x => f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N)) N; s * s) N) N

theorem zSub_add_cancel (N : Nat) (hN : 0 < N) (x c d : Nat) :
    zSub N ((x + d) % N + c) d = (x + c) % N := by
  unfold zSub
  rw [Nat.add_assoc ((x + d) % N) c (N - d % N), Nat.mod_add_mod]
  have hd := Nat.mod_lt d hN
  have hdiv := Nat.div_add_mod d N
  have he : x + d + (c + (N - d % N)) = (x + c) + (d / N + 1) * N := by grind
  rw [he, Nat.add_mul_mod_self_right]

theorem zSub_add_cancel0 (N : Nat) (hN : 0 < N) (x d : Nat) (hx : x < N) :
    zSub N ((x + d) % N) d = x := by
  have h := zSub_add_cancel N hN x 0 d
  simp only [Nat.add_zero] at h
  rw [h, Nat.mod_eq_of_lt hx]

private theorem zSub_add_split (N : Nat) (hN : 0 < N) (x a b : Nat) :
    zSub N ((x + (a + b)) % N) b = (x + a) % N := by
  unfold zSub
  rw [Nat.mod_add_mod]
  have hb := Nat.mod_lt b hN
  have hdiv := Nat.div_add_mod b N
  have he : x + (a + b) + (N - b % N) = (x + a) + (b / N + 1) * N := by grind
  rw [he, Nat.add_mul_mod_self_right]

private theorem mod_add_cancel_right (N : Nat) (hN : 0 < N) {A B C : Nat}
    (heq : (A + C) % N = (B + C) % N) : A % N = B % N := by
  have h1 : ((A + C) % N + (N - C % N)) % N = ((B + C) % N + (N - C % N)) % N := by rw [heq]
  rw [Nat.mod_add_mod, Nat.mod_add_mod] at h1
  have hc := Nat.mod_lt C hN
  have hdiv := Nat.div_add_mod C N
  have ea : A + C + (N - C % N) = A + (C / N + 1) * N := by grind
  have eb : B + C + (N - C % N) = B + (C / N + 1) * N := by grind
  rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
  exact h1

private theorem zSub_shift_mul (N : Nat) (hN : 0 < N) (y d h c : Nat) :
    zSub N y (c * ((d + (N - h % N)) % N)) = (zSub N y (c * d) + c * h) % N := by
  unfold zSub
  rw [Nat.mod_add_mod]
  let a := c * ((d + (N - h % N)) % N)
  let b := c * d
  have ha_lt := Nat.mod_lt a hN
  have hb_lt := Nat.mod_lt b hN
  have hh_lt := Nat.mod_lt h hN
  have ha_div := Nat.div_add_mod a N
  have hb_div := Nat.div_add_mod b N
  have hh_div := Nat.div_add_mod h N
  have hab : (a + c * h) % N = b % N := by
    calc (a + c * h) % N
        = ((c * ((d + (N - h % N)) % N)) % N + c * h) % N := (Nat.mod_add_mod _ _ _).symm
      _ = ((c * (d + (N - h % N))) % N + c * h) % N := by rw [Nat.mul_mod_mod]
      _ = (c * (d + (N - h % N)) + c * h) % N := Nat.mod_add_mod _ _ _
      _ = (b + (c * (h / N + 1)) * N) % N := by
            congr 1
            have hdh : d + (N - h % N) + h = d + (h / N + 1) * N := by grind
            calc c * (d + (N - h % N)) + c * h
                = c * (d + (N - h % N) + h) := (Nat.mul_add c _ _).symm
              _ = c * (d + (h / N + 1) * N) := by rw [hdh]
              _ = b + (c * (h / N + 1)) * N := by unfold b; grind
      _ = b % N := Nat.add_mul_mod_self_right _ _ _
  apply mod_add_cancel_right N hN (C := a + b)
  have hL : y + (N - a % N) + (a + b) = (y + b) + (a / N + 1) * N := by grind
  have hR : y + (N - b % N) + c * h + (a + b) = (y + (a + c * h)) + (b / N + 1) * N := by grind
  rw [hL, hR, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  rw [← Nat.add_mod_mod y (a + c * h) N, hab, Nat.add_mod_mod]

/-- **EXACT 2-TERM BALANCED 4-AP TELESCOPING IDENTITY ON `Z/NZ`**: -/
theorem z_4ap_balanced_2term_identity (N : Nat) (hN : 0 < N) (A : Nat → Bool) :
    let a := cardZ N A
    let g : Nat → Int := fun x => indInt (A x)
    let f : Nat → Int := fun x => (N : Int) * g x - a
    ((N : Int) * (N : Int)) * T4_setZ N A - (a * a) * (a * a) =
      (N : Int) * T4_Z N f g g g + a * T4_Z N f g g (fun _ => 1) := by
  dsimp only
  let Ni := (N : Int)
  let a := cardZ N A
  let g : Nat → Int := fun x => indInt (A x)
  let f : Nat → Int := fun x => Ni * g x - a
  have hf0 : intFinSum f N = 0 := by
    unfold f
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
    unfold a cardZ g
    grind
  have htel : (Ni * Ni) * ((Ni * Ni) * T4_setZ N A - (a * a) * (a * a)) =
      (Ni * Ni * Ni) * T4_Z N f g g g + (a * (Ni * Ni)) * T4_Z N (fun _ => 1) f g g +
      (a * a * Ni) * T4_Z N (fun _ => 1) (fun _ => 1) f g +
      (a * a * a) * T4_Z N (fun _ => 1) (fun _ => 1) (fun _ => 1) f := by
    unfold T4_setZ T4_Z
    have hconst : (Ni * Ni) * ((a * a) * (a * a)) =
        intFinSum (fun _ => intFinSum (fun _ => (a * a) * (a * a)) N) N := by
      simp only [intFinSum_const]
      grind
    have hL : (Ni * Ni) * ((Ni * Ni) * intFinSum (fun x => intFinSum (fun d =>
                g x * g ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N) N) =
              intFinSum (fun x => intFinSum (fun d =>
                (Ni * g x) * (Ni * g ((x + d) % N)) * (Ni * g ((x + 2 * d) % N)) * (Ni * g ((x + 3 * d) % N))) N) N := by
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro x _
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro d _
      grind
    rw [Int.mul_sub, hL, hconst, ← intFinSum_sub]
    have hsub : ∀ x, x < N →
        intFinSum (fun d => (Ni * g x) * (Ni * g ((x + d) % N)) * (Ni * g ((x + 2 * d) % N)) * (Ni * g ((x + 3 * d) % N))) N -
        intFinSum (fun _ => (a * a) * (a * a)) N =
        (Ni * Ni * Ni) * intFinSum (fun d => f x * g ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N +
        (a * (Ni * Ni)) * intFinSum (fun d => 1 * f ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N +
        (a * a * Ni) * intFinSum (fun d => 1 * 1 * f ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N +
        (a * a * a) * intFinSum (fun d => 1 * 1 * 1 * f ((x + 3 * d) % N)) N := by
      intro x _
      rw [← intFinSum_sub, ← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_mul_left,
          ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
      apply intFinSum_congr N
      intro d _
      unfold f
      grind
    rw [intFinSum_congr N hsub, intFinSum_add, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
  have ht4_0 : T4_Z N (fun _ => 1) (fun _ => 1) (fun _ => 1) f = 0 := by
    unfold T4_Z
    rw [intFinSum_swap]
    rw [intFinSum_congr N (fun d _ => by
      simp only [Int.one_mul]
      rw [intFinSum_mod_add_eq N hN f (3 * d), hf0]), intFinSum_zero]
  have ht3_0 : T4_Z N (fun _ => 1) (fun _ => 1) f g = 0 := by
    unfold T4_Z
    rw [intFinSum_swap]
    have hd : ∀ d, d < N →
        intFinSum (fun x => 1 * 1 * f ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N =
        intFinSum (fun u => f u * g ((u + d) % N)) N := by
      intro d _
      simp only [Int.one_mul]
      rw [← intFinSum_mod_add_eq N hN (fun u => f u * g ((u + d) % N)) (2 * d)]
      apply intFinSum_congr N
      intro x _
      congr 2
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [intFinSum_congr N hd, intFinSum_swap]
    have hu : ∀ u, u < N → intFinSum (fun d => f u * g ((u + d) % N)) N = f u * intFinSum g N := by
      intro u _
      rw [intFinSum_mul_left]
      congr 1
      rw [intFinSum_congr N (fun d _ => by rw [Nat.add_comm]), intFinSum_mod_add_eq N hN g u]
    rw [intFinSum_congr N hu, intFinSum_mul_right, hf0, Int.zero_mul]
  have ht2_sh : T4_Z N (fun _ => 1) f g g = T4_Z N f g g (fun _ => 1) := by
    unfold T4_Z
    rw [intFinSum_swap]
    have hd : ∀ d, d < N →
        intFinSum (fun x => 1 * f ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N)) N =
        intFinSum (fun u => f u * g ((u + d) % N) * g ((u + 2 * d) % N) * 1) N := by
      intro d _
      rw [← intFinSum_mod_add_eq N hN (fun u => f u * g ((u + d) % N) * g ((u + 2 * d) % N) * 1) d]
      apply intFinSum_congr N
      intro x _
      have e2 : ((x + d) % N + d) % N = (x + 2 * d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      have e3 : ((x + d) % N + 2 * d) % N = (x + 3 * d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [e2, e3]
      grind
    rw [intFinSum_congr N hd, intFinSum_swap]
  rw [ht4_0, ht3_0, ht2_sh] at htel
  have hN2_pos : (0 : Int) < Ni * Ni := Int.mul_pos (Int.natCast_pos.mpr hN) (Int.natCast_pos.mpr hN)
  have hdiff : (Ni * Ni) * (((Ni * Ni) * T4_setZ N A - (a * a) * (a * a)) -
      (Ni * T4_Z N f g g g + a * T4_Z N f g g (fun _ => 1))) = 0 := by grind
  by_cases heq : (Ni * Ni) * T4_setZ N A - (a * a) * (a * a) =
      Ni * T4_Z N f g g g + a * T4_Z N f g g (fun _ => 1)
  · exact heq
  · exfalso
    match Int.lt_or_gt_of_ne (by omega : ((Ni * Ni) * T4_setZ N A - (a * a) * (a * a)) -
        (Ni * T4_Z N f g g g + a * T4_Z N f g g (fun _ => 1)) ≠ 0) with
    | Or.inl hn =>
      have hneg := Int.mul_neg_of_pos_of_neg hN2_pos hn
      omega
    | Or.inr hp =>
      have hpos := Int.mul_pos hN2_pos hp
      omega

/-- **EXACT SHARP CONSTANT-1 BOUNDED 4-AP `U^3` GENERALIZED VON NEUMANN ON `Z/NZ` (`gcd(N, 6) = 1`)**: -/
theorem z_4ap_u3_gvn_bounded (N inv2 inv3 : Nat) (hN : 0 < N)
    (hinv2 : (2 * inv2) % N = 1) (hinv3 : (3 * inv3) % N = 1)
    (f0 f1 f2 f3 : Nat → Int)
    (h1 : ∀ x, x < N → f1 x * f1 x ≤ 1)
    (h2 : ∀ x, x < N → f2 x * f2 x ≤ 1)
    (h3 : ∀ x, x < N → f3 x * f3 x ≤ 1) :
    (T4_Z N f0 f1 f2 f3) ^ 8 ≤ ((N : Int) ^ 12) * U3_Z N f0 := by
  let S1 := intFinSum (fun h1 => intFinSum (fun x => intFinSum (fun d =>
    derivZ N f0 (3 * h1) x * derivZ N f1 (2 * h1) ((x + d) % N) * derivZ N f2 h1 ((x + 2 * d) % N)) N) N) N
  let P0 : Nat → Nat → Int := fun h1 h2 =>
    intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + 2 * h2) % N) * f0 ((x + 3 * h1 + 2 * h2) % N)) N
  let P1 : Nat → Nat → Int := fun h1 h2 =>
    intFinSum (fun u => f1 u * f1 ((u + 2 * h1) % N) * f1 ((u + h2) % N) * f1 ((u + 2 * h1 + h2) % N)) N
  let S2 := intFinSum (fun h1 => intFinSum (fun h2 => P0 h1 h2 * P1 h1 h2) N) N
  -- Step 1: Eliminate `f3` via CS over `y = (x + 3*d) % N`
  have hst1 : T4_Z N f0 f1 f2 f3 * T4_Z N f0 f1 f2 f3 ≤ (N : Int) * S1 := by
    let A : Nat → Int := fun y =>
      intFinSum (fun d => f0 (zSub N y (3 * d)) * f1 (zSub N y (2 * d)) * f2 (zSub N y d)) N
    have hT : T4_Z N f0 f1 f2 f3 = intFinSum (fun y => f3 y * A y) N := by
      unfold T4_Z A
      rw [intFinSum_swap]
      have hd : ∀ d, d < N →
          intFinSum (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N =
          intFinSum (fun y => f3 y * (f0 (zSub N y (3 * d)) * f1 (zSub N y (2 * d)) * f2 (zSub N y d))) N := by
        intro d _
        rw [← intFinSum_mod_add_eq N hN
          (fun y => f3 y * (f0 (zSub N y (3 * d)) * f1 (zSub N y (2 * d)) * f2 (zSub N y d))) (3 * d)]
        apply intFinSum_congr N
        intro x hx
        have c0 := zSub_add_cancel0 N hN x (3 * d) hx
        have c1 : zSub N ((x + 3 * d) % N) (2 * d) = (x + d) % N := by
          have he : x + 3 * d = x + (d + 2 * d) := by omega
          rw [he]
          exact zSub_add_split N hN x d (2 * d)
        have c2 : zSub N ((x + 3 * d) % N) d = (x + 2 * d) % N := by
          have he : x + 3 * d = x + (2 * d + d) := by omega
          rw [he]
          exact zSub_add_split N hN x (2 * d) d
        rw [c0, c1, c2]
        grind
      rw [intFinSum_congr N hd, intFinSum_swap]
      apply intFinSum_congr N
      intro y _
      rw [intFinSum_mul_left]
    rw [hT]
    have hcs := int_cs_1d f3 A N
    have hL3 : intFinSum (fun y => f3 y * f3 y) N ≤ (N : Int) := by
      have hs := intFinSum_mono N h3
      rw [intFinSum_const, Int.mul_one] at hs
      exact hs
    have hA : intFinSum (fun y => A y * A y) N = S1 := by
      have hexp : ∀ y, y < N →
          A y * A y = intFinSum (fun d => intFinSum (fun h1 =>
            derivZ N f0 (3 * h1) (zSub N y (3 * d)) *
            derivZ N f1 (2 * h1) (zSub N y (2 * d)) *
            derivZ N f2 h1 (zSub N y d)) N) N := by
        intro y _
        unfold A
        rw [← intFinSum_mul_right]
        apply intFinSum_congr N
        intro d _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_mod_add_eq N hN (fun d2 =>
          (f0 (zSub N y (3 * d)) * f1 (zSub N y (2 * d)) * f2 (zSub N y d)) *
          (f0 (zSub N y (3 * d2)) * f1 (zSub N y (2 * d2)) * f2 (zSub N y d2))) d]
        rw [← intFinSum_mod_neg_eq N hN]
        apply intFinSum_congr N
        intro h1 _
        unfold derivZ
        have hcomm : ((N - h1 % N) % N + d) % N = (d + (N - h1 % N)) % N := by
          rw [Nat.mod_add_mod, Nat.add_comm]
        rw [hcomm, zSub_shift_mul N hN y d h1 3, zSub_shift_mul N hN y d h1 2]
        have hs1 := zSub_shift_mul N hN y d h1 1
        simp only [Nat.one_mul] at hs1
        rw [hs1]
        grind
      rw [intFinSum_congr N hexp, intFinSum_swap]
      have hsh : ∀ d, d < N →
          intFinSum (fun y => intFinSum (fun h1 =>
            derivZ N f0 (3 * h1) (zSub N y (3 * d)) *
            derivZ N f1 (2 * h1) (zSub N y (2 * d)) *
            derivZ N f2 h1 (zSub N y d)) N) N =
          intFinSum (fun x => intFinSum (fun h1 =>
            derivZ N f0 (3 * h1) x *
            derivZ N f1 (2 * h1) ((x + d) % N) *
            derivZ N f2 h1 ((x + 2 * d) % N)) N) N := by
        intro d _
        rw [← intFinSum_mod_add_eq N hN (fun y => intFinSum (fun h1 =>
          derivZ N f0 (3 * h1) (zSub N y (3 * d)) *
          derivZ N f1 (2 * h1) (zSub N y (2 * d)) *
          derivZ N f2 h1 (zSub N y d)) N) (3 * d)]
        apply intFinSum_congr N
        intro x hx
        apply intFinSum_congr N
        intro h1 _
        have c0 := zSub_add_cancel0 N hN x (3 * d) hx
        have c1 : zSub N ((x + 3 * d) % N) (2 * d) = (x + d) % N := by
          have he : x + 3 * d = x + (d + 2 * d) := by omega
          rw [he]
          exact zSub_add_split N hN x d (2 * d)
        have c2 : zSub N ((x + 3 * d) % N) d = (x + 2 * d) % N := by
          have he : x + 3 * d = x + (2 * d + d) := by omega
          rw [he]
          exact zSub_add_split N hN x (2 * d) d
        rw [c0, c1, c2]
      rw [intFinSum_congr N hsh, intFinSum_swap, intFinSum_congr N (fun _ _ => intFinSum_swap _ N N), intFinSum_swap]
    have hAnn : 0 ≤ intFinSum (fun y => A y * A y) N := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
    have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL3 hAnn)
    rw [hA] at hres
    exact hres
  -- Step 2: Eliminate `f2` via CS over `h1` and `y = (x + 2*d) % N`
  have hst2 : S1 * S1 ≤ ((N : Int) * (N : Int)) * S2 := by
    have hc := int_cs_1d_const (fun h1 => intFinSum (fun x => intFinSum (fun d =>
      derivZ N f0 (3 * h1) x * derivZ N f1 (2 * h1) ((x + d) % N) * derivZ N f2 h1 ((x + 2 * d) % N)) N) N) N
    have hin : ∀ h1, h1 < N →
        (intFinSum (fun x => intFinSum (fun d =>
          derivZ N f0 (3 * h1) x * derivZ N f1 (2 * h1) ((x + d) % N) * derivZ N f2 h1 ((x + 2 * d) % N)) N) N) *
        (intFinSum (fun x => intFinSum (fun d =>
          derivZ N f0 (3 * h1) x * derivZ N f1 (2 * h1) ((x + d) % N) * derivZ N f2 h1 ((x + 2 * d) % N)) N) N) ≤
        (N : Int) * intFinSum (fun h2 => P0 h1 h2 * P1 h1 h2) N := by
      intro h1 _
      let g0 := derivZ N f0 (3 * h1)
      let g1 := derivZ N f1 (2 * h1)
      let g2 := derivZ N f2 h1
      let B : Nat → Int := fun y => intFinSum (fun d => g0 (zSub N y (2 * d)) * g1 (zSub N y d)) N
      have hT : intFinSum (fun x => intFinSum (fun d => g0 x * g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N) N =
                intFinSum (fun y => g2 y * B y) N := by
        rw [intFinSum_swap]
        have hd : ∀ d, d < N →
            intFinSum (fun x => g0 x * g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N =
            intFinSum (fun y => g2 y * (g0 (zSub N y (2 * d)) * g1 (zSub N y d))) N := by
          intro d _
          rw [← intFinSum_mod_add_eq N hN
            (fun y => g2 y * (g0 (zSub N y (2 * d)) * g1 (zSub N y d))) (2 * d)]
          apply intFinSum_congr N
          intro x hx
          have c0 := zSub_add_cancel0 N hN x (2 * d) hx
          have c1 : zSub N ((x + 2 * d) % N) d = (x + d) % N := by
            have he : x + 2 * d = x + (d + d) := by omega
            rw [he]
            exact zSub_add_split N hN x d d
          rw [c0, c1]
          grind
        rw [intFinSum_congr N hd, intFinSum_swap]
        apply intFinSum_congr N
        intro y _
        unfold B
        rw [intFinSum_mul_left]
      change (intFinSum (fun x => intFinSum (fun d => g0 x * g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N) N) *
             (intFinSum (fun x => intFinSum (fun d => g0 x * g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N) N) ≤ _
      rw [hT]
      have hcs := int_cs_1d g2 B N
      have hL2 : intFinSum (fun y => g2 y * g2 y) N ≤ (N : Int) := by
        have hpt : ∀ y, y < N → g2 y * g2 y ≤ 1 := fun y hy => by
          unfold g2 derivZ
          have hre : (f2 y * f2 ((y + h1) % N)) * (f2 y * f2 ((y + h1) % N)) =
              (f2 y * f2 y) * (f2 ((y + h1) % N) * f2 ((y + h1) % N)) := by grind
          rw [hre]
          have hm := Int.mul_le_mul_of_nonneg_left (h2 ((y + h1) % N) (Nat.mod_lt (y + h1) hN)) (int_sq_nonneg (f2 y))
          have hy2 := h2 y hy
          omega
        have hs := intFinSum_mono N hpt
        rw [intFinSum_const, Int.mul_one] at hs
        exact hs
      have hB : intFinSum (fun y => B y * B y) N = intFinSum (fun h2 => P0 h1 h2 * P1 h1 h2) N := by
        have hexp : ∀ y, y < N →
            B y * B y = intFinSum (fun d => intFinSum (fun h2 =>
              derivZ N g0 (2 * h2) (zSub N y (2 * d)) * derivZ N g1 h2 (zSub N y d)) N) N := by
          intro y _
          unfold B
          rw [← intFinSum_mul_right]
          apply intFinSum_congr N
          intro d _
          rw [← intFinSum_mul_left]
          rw [← intFinSum_mod_add_eq N hN (fun d2 =>
            (g0 (zSub N y (2 * d)) * g1 (zSub N y d)) *
            (g0 (zSub N y (2 * d2)) * g1 (zSub N y d2))) d]
          rw [← intFinSum_mod_neg_eq N hN]
          apply intFinSum_congr N
          intro h2 _
          unfold derivZ
          have hcomm : ((N - h2 % N) % N + d) % N = (d + (N - h2 % N)) % N := by
            rw [Nat.mod_add_mod, Nat.add_comm]
          rw [hcomm, zSub_shift_mul N hN y d h2 2]
          have hs1 := zSub_shift_mul N hN y d h2 1
          simp only [Nat.one_mul] at hs1
          rw [hs1]
          grind
        rw [intFinSum_congr N hexp, intFinSum_swap]
        have hsh : ∀ d, d < N →
            intFinSum (fun y => intFinSum (fun h2 =>
              derivZ N g0 (2 * h2) (zSub N y (2 * d)) * derivZ N g1 h2 (zSub N y d)) N) N =
            intFinSum (fun x => intFinSum (fun h2 =>
              derivZ N g0 (2 * h2) x * derivZ N g1 h2 ((x + d) % N)) N) N := by
          intro d _
          rw [← intFinSum_mod_add_eq N hN (fun y => intFinSum (fun h2 =>
            derivZ N g0 (2 * h2) (zSub N y (2 * d)) * derivZ N g1 h2 (zSub N y d)) N) (2 * d)]
          apply intFinSum_congr N
          intro x hx
          apply intFinSum_congr N
          intro h2 _
          have c0 := zSub_add_cancel0 N hN x (2 * d) hx
          have c1 : zSub N ((x + 2 * d) % N) d = (x + d) % N := by
            have he : x + 2 * d = x + (d + d) := by omega
            rw [he]
            exact zSub_add_split N hN x d d
          rw [c0, c1]
        rw [intFinSum_congr N hsh, intFinSum_swap, intFinSum_congr N (fun _ _ => intFinSum_swap _ N N), intFinSum_swap]
        apply intFinSum_congr N
        intro h2 _
        have hfac : intFinSum (fun x => intFinSum (fun d =>
                      derivZ N g0 (2 * h2) x * derivZ N g1 h2 ((x + d) % N)) N) N =
                    intFinSum (fun x => derivZ N g0 (2 * h2) x) N *
                    intFinSum (fun u => derivZ N g1 h2 u) N := by
          rw [← intFinSum_mul_right]
          apply intFinSum_congr N
          intro x _
          rw [intFinSum_mul_left]
          congr 1
          rw [intFinSum_congr N (fun d _ => by rw [Nat.add_comm]), intFinSum_mod_add_eq N hN (derivZ N g1 h2) x]
        rw [hfac]
        unfold P0 P1 g0 g1 derivZ
        congr 1
        · apply intFinSum_congr N
          intro x _
          have hm : ((x + 2 * h2) % N + 3 * h1) % N = (x + 3 * h1 + 2 * h2) % N := by
            rw [Nat.mod_add_mod]
            congr 1
            omega
          rw [hm]
          grind
        · apply intFinSum_congr N
          intro u _
          have hm : ((u + h2) % N + 2 * h1) % N = (u + 2 * h1 + h2) % N := by
            rw [Nat.mod_add_mod]
            congr 1
            omega
          rw [hm]
          grind
      have hBnn : 0 ≤ intFinSum (fun y => B y * B y) N := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
      have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL2 hBnn)
      rw [hB] at hres
      exact hres
    have hs := intFinSum_mono N hin
    rw [intFinSum_mul_left] at hs
    have hcomb := Int.le_trans hc (Int.mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg N))
    have hre : (N : Int) * ((N : Int) * S2) = ((N : Int) * (N : Int)) * S2 := by grind
    rw [hre] at hcomb
    exact hcomb
  -- Step 3: 2D CS over `(h1, h2)` + bijective scaling by `3` and `2` (`gcd(N, 6) = 1`)
  have hst3 : S2 * S2 ≤ ((N : Int) ^ 4) * U3_Z N f0 := by
    have hcs := int_cs_2d P0 P1 N
    have hP0 : intFinSum (fun h1 => intFinSum (fun h2 => P0 h1 h2 * P0 h1 h2) N) N = U3_Z N f0 := by
      unfold P0 U3_Z
      have hb2 : ∀ h1, h1 < N →
          intFinSum (fun h2 =>
            intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + 2 * h2) % N) * f0 ((x + 3 * h1 + 2 * h2) % N)) N *
            intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + 2 * h2) % N) * f0 ((x + 3 * h1 + 2 * h2) % N)) N) N =
          intFinSum (fun k2 =>
            intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + k2) % N) * f0 ((x + 3 * h1 + k2) % N)) N *
            intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + k2) % N) * f0 ((x + 3 * h1 + k2) % N)) N) N := by
        intro h1 _
        rw [← intFinSum_mod_scale_eq N 2 inv2 hN hinv2 (fun k2 =>
          intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + k2) % N) * f0 ((x + 3 * h1 + k2) % N)) N *
          intFinSum (fun x => f0 x * f0 ((x + 3 * h1) % N) * f0 ((x + k2) % N) * f0 ((x + 3 * h1 + k2) % N)) N)]
        apply intFinSum_congr N
        intro h2 _
        congr 1 <;>
          (apply intFinSum_congr N
           intro x _
           rw [Nat.add_mod_mod, Nat.add_mod_mod])
      rw [intFinSum_congr N hb2]
      rw [← intFinSum_mod_scale_eq N 3 inv3 hN hinv3 (fun k1 => intFinSum (fun k2 =>
        intFinSum (fun x => f0 x * f0 ((x + k1) % N) * f0 ((x + k2) % N) * f0 ((x + k1 + k2) % N)) N *
        intFinSum (fun x => f0 x * f0 ((x + k1) % N) * f0 ((x + k2) % N) * f0 ((x + k1 + k2) % N)) N) N)]
      apply intFinSum_congr N
      intro h1 _
      apply intFinSum_congr N
      intro k2 _
      congr 1 <;>
        (apply intFinSum_congr N
         intro x _
         have m1 : (x + (3 * h1) % N) % N = (x + 3 * h1) % N := Nat.add_mod_mod x (3 * h1) N
         have m2 : (x + (3 * h1) % N + k2) % N = (x + 3 * h1 + k2) % N := by
           calc (x + (3 * h1) % N + k2) % N
               = ((x + (3 * h1) % N) % N + k2) % N := (Nat.mod_add_mod _ _ _).symm
             _ = ((x + 3 * h1) % N + k2) % N := by rw [m1]
             _ = (x + 3 * h1 + k2) % N := Nat.mod_add_mod _ _ _
         rw [m1, m2])
    have hP1 : intFinSum (fun k1 => intFinSum (fun k2 => P1 k1 k2 * P1 k1 k2) N) N ≤ (N : Int) ^ 4 := by
      have hpt : ∀ k1 k2, k1 < N → k2 < N → P1 k1 k2 * P1 k1 k2 ≤ (N : Int) * (N : Int) := by
        intro k1 k2 _ _
        unfold P1
        have hcs1 := int_cs_1d_const
          (fun u => f1 u * f1 ((u + 2 * k1) % N) * f1 ((u + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) N
        have hbd4 : ∀ u, u < N →
            (f1 u * f1 ((u + 2 * k1) % N) * f1 ((u + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) *
            (f1 u * f1 ((u + 2 * k1) % N) * f1 ((u + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) ≤ 1 := by
          intro u hu
          have ha := h1 u hu
          have hb := h1 ((u + 2 * k1) % N) (Nat.mod_lt (u + 2 * k1) hN)
          have hc := h1 ((u + k2) % N) (Nat.mod_lt (u + k2) hN)
          have hd := h1 ((u + 2 * k1 + k2) % N) (Nat.mod_lt (u + 2 * k1 + k2) hN)
          have hab : (f1 u * f1 u) * (f1 ((u + 2 * k1) % N) * f1 ((u + 2 * k1) % N)) ≤ 1 := by
            have hm := Int.mul_le_mul_of_nonneg_left hb (int_sq_nonneg (f1 u))
            omega
          have hcd : (f1 ((u + k2) % N) * f1 ((u + k2) % N)) *
              (f1 ((u + 2 * k1 + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) ≤ 1 := by
            have hm := Int.mul_le_mul_of_nonneg_left hd (int_sq_nonneg (f1 ((u + k2) % N)))
            omega
          have hprod : ((f1 u * f1 u) * (f1 ((u + 2 * k1) % N) * f1 ((u + 2 * k1) % N))) *
                       ((f1 ((u + k2) % N) * f1 ((u + k2) % N)) *
                        (f1 ((u + 2 * k1 + k2) % N) * f1 ((u + 2 * k1 + k2) % N))) ≤ 1 := by
            have hnn : 0 ≤ (f1 u * f1 u) * (f1 ((u + 2 * k1) % N) * f1 ((u + 2 * k1) % N)) :=
              Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
            have hm := Int.mul_le_mul_of_nonneg_left hcd hnn
            omega
          have hre : (f1 u * f1 ((u + 2 * k1) % N) * f1 ((u + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) *
                     (f1 u * f1 ((u + 2 * k1) % N) * f1 ((u + k2) % N) * f1 ((u + 2 * k1 + k2) % N)) =
                     ((f1 u * f1 u) * (f1 ((u + 2 * k1) % N) * f1 ((u + 2 * k1) % N))) *
                     ((f1 ((u + k2) % N) * f1 ((u + k2) % N)) *
                      (f1 ((u + 2 * k1 + k2) % N) * f1 ((u + 2 * k1 + k2) % N))) := by grind
          rw [hre]
          exact hprod
        have hs := intFinSum_mono N hbd4
        rw [intFinSum_const, Int.mul_one] at hs
        exact Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg N))
      have hs := intFinSum_mono N (fun k1 hk1 => intFinSum_mono N (fun k2 hk2 => hpt k1 k2 hk1 hk2))
      simp only [intFinSum_const] at hs
      have hre : (N : Int) * ((N : Int) * ((N : Int) * (N : Int))) = (N : Int) ^ 4 := by grind
      rw [hre] at hs
      exact hs
    rw [hP0] at hcs
    have hU3_nn : 0 ≤ U3_Z N f0 :=
      intFinSum_nonneg N (fun _ _ => intFinSum_nonneg N (fun _ _ => int_sq_nonneg _))
    have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hP1 hU3_nn)
    rw [Int.mul_comm (U3_Z N f0) ((N : Int) ^ 4)] at hres
    exact hres
  -- Combine Steps 1, 2, 3
  have h1a := int_sq_le_sq (int_sq_nonneg (T4_Z N f0 f1 f2 f3)) hst1
  have h1b := int_sq_le_sq (int_sq_nonneg _) h1a
  have h2a := int_sq_le_sq (int_sq_nonneg S1) hst2
  have hN4_nn : (0 : Int) ≤ ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) := int_sq_nonneg _
  have h23 := Int.le_trans h2a (by
    have hre : (((N : Int) * (N : Int)) * S2) * (((N : Int) * (N : Int)) * S2) =
        (((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) * (S2 * S2) := by grind
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left hst3 hN4_nn)
  have hcomb := Int.le_trans h1b (by
    have hre : (((N : Int) * S1) * ((N : Int) * S1)) * (((N : Int) * S1) * ((N : Int) * S1)) =
               (((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) * ((S1 * S1) * (S1 * S1)) := by grind
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left h23 hN4_nn)
  have hL8 : (T4_Z N f0 f1 f2 f3) ^ 8 =
      ((T4_Z N f0 f1 f2 f3 * T4_Z N f0 f1 f2 f3) * (T4_Z N f0 f1 f2 f3 * T4_Z N f0 f1 f2 f3)) *
      ((T4_Z N f0 f1 f2 f3 * T4_Z N f0 f1 f2 f3) * (T4_Z N f0 f1 f2 f3 * T4_Z N f0 f1 f2 f3)) := by grind
  have hR12 : (((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) *
              ((((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) * (((N : Int) ^ 4) * U3_Z N f0)) =
              ((N : Int) ^ 12) * U3_Z N f0 := by grind
  rw [hL8]
  rw [hR12] at hcomb
  exact hcomb

/-- **MAIN OP-10 THEOREM 1 (EXACT HOMOGENEOUS 4-AP ⇒ `U^3` LOWER BOUND ON `Z/NZ` FOR `gcd(N, 6) = 1`)**: -/
theorem z_4ap_to_u3_exact_lb (N inv2 inv3 : Nat) (hN : 0 < N)
    (hinv2 : (2 * inv2) % N = 1) (hinv3 : (3 * inv3) % N = 1) (A : Nat → Bool) :
    let a := cardZ N A
    let f : Nat → Int := fun x => (N : Int) * indInt (A x) - a
    (((N : Int) * (N : Int)) * T4_setZ N A - (a * a) * (a * a)) ^ 8 ≤ 256 * ((N : Int) ^ 20) * U3_Z N f := by
  dsimp only
  let Ni := (N : Int)
  let a := cardZ N A
  let g : Nat → Int := fun x => indInt (A x)
  let f : Nat → Int := fun x => Ni * g x - a
  rw [z_4ap_balanced_2term_identity N hN A]
  have hbdA : ∀ x, x < N → g x * g x ≤ 1 := fun x _ => by
    unfold g
    cases A x <;> decide
  have hbd1 : ∀ x, x < N → (1 : Int) * 1 ≤ 1 := fun _ _ => by omega
  have hgvn1 := z_4ap_u3_gvn_bounded N inv2 inv3 hN hinv2 hinv3 f g g g hbdA hbdA hbdA
  have hgvn2 := z_4ap_u3_gvn_bounded N inv2 inv3 hN hinv2 hinv3 f g g (fun _ => 1) hbdA hbdA hbd1
  have ha_nn : 0 ≤ a := intFinSum_nonneg N (fun x _ => by cases A x <;> decide)
  have ha_le : a ≤ Ni := by
    have h := intFinSum_mono N (fun x _ => by cases A x <;> decide : ∀ x, x < N → indInt (A x) ≤ 1)
    rw [intFinSum_const, Int.mul_one] at h
    exact h
  have ha8_le : a ^ 8 ≤ Ni ^ 8 := by
    have s2 := int_sq_le_sq ha_nn ha_le
    have s4 := int_sq_le_sq (int_sq_nonneg _) s2
    have s8 := int_sq_le_sq (int_sq_nonneg _) s4
    have hl : a ^ 8 = ((a * a) * (a * a)) * ((a * a) * (a * a)) := by grind
    have hr : Ni ^ 8 = ((Ni * Ni) * (Ni * Ni)) * ((Ni * Ni) * (Ni * Ni)) := by grind
    rw [hl, hr]
    exact s8
  have hN8_nn : 0 ≤ Ni ^ 8 := by
    have hre : Ni ^ 8 = ((Ni * Ni) * (Ni * Ni)) * ((Ni * Ni) * (Ni * Ni)) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have ha8_nn : 0 ≤ a ^ 8 := by
    have hre : a ^ 8 = ((a * a) * (a * a)) * ((a * a) * (a * a)) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have hU3_nn : 0 ≤ U3_Z N f :=
    intFinSum_nonneg N (fun _ _ => intFinSum_nonneg N (fun _ _ => int_sq_nonneg _))
  have hp20 : Ni ^ 8 * (Ni ^ 12) = Ni ^ 20 := by grind
  have ht1 : (Ni * T4_Z N f g g g) ^ 8 ≤ (Ni ^ 20) * U3_Z N f := by
    have hmp : (Ni * T4_Z N f g g g) ^ 8 = Ni ^ 8 * (T4_Z N f g g g) ^ 8 := by grind
    rw [hmp, ← hp20, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hgvn1 hN8_nn
  have ht2 : (a * T4_Z N f g g (fun _ => 1)) ^ 8 ≤ (Ni ^ 20) * U3_Z N f := by
    have hmp : (a * T4_Z N f g g (fun _ => 1)) ^ 8 = a ^ 8 * (T4_Z N f g g (fun _ => 1)) ^ 8 := by grind
    have hN12_nn : 0 ≤ Ni ^ 12 := by
      have hre : Ni ^ 12 = (Ni ^ 6) * (Ni ^ 6) := by grind
      rw [hre]
      exact int_sq_nonneg _
    rw [hmp, ← hp20, Int.mul_assoc]
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hgvn2 ha8_nn)
      (Int.mul_le_mul_of_nonneg_right ha8_le (Int.mul_nonneg hN12_nn hU3_nn))
  have h128 := int_sum_pow8_le_128 (Ni * T4_Z N f g g g) (a * T4_Z N f g g (fun _ => 1))
  change (Ni * T4_Z N f g g g + a * T4_Z N f g g (fun _ => 1)) ^ 8 ≤ 256 * (Ni ^ 20) * U3_Z N f
  have h256 : 256 * (Ni ^ 20) * U3_Z N f = 128 * ((Ni ^ 20) * U3_Z N f + (Ni ^ 20) * U3_Z N f) := by grind
  omega

theorem z_4ap_free_implies_u3_lb (N inv2 inv3 : Nat) (hN : 0 < N)
    (hinv2 : (2 * inv2) % N = 1) (hinv3 : (3 * inv3) % N = 1) (A : Nat → Bool)
    (hfree : T4_setZ N A = cardZ N A) :
    let a := cardZ N A
    let f : Nat → Int := fun x => (N : Int) * indInt (A x) - a
    ((a * a) * (a * a) - ((N : Int) * (N : Int)) * a) ^ 8 ≤ 256 * ((N : Int) ^ 20) * U3_Z N f := by
  dsimp only
  have h := z_4ap_to_u3_exact_lb N inv2 inv3 hN hinv2 hinv3 A
  dsimp only at h
  rw [hfree] at h
  have hneg : ((cardZ N A * cardZ N A) * (cardZ N A * cardZ N A) - ((N : Int) * (N : Int)) * cardZ N A) ^ 8 =
              (((N : Int) * (N : Int)) * cardZ N A - (cardZ N A * cardZ N A) * (cardZ N A * cardZ N A)) ^ 8 := by grind
  rw [hneg]
  exact h

/-- **MAIN OP-10 THEOREM 2 (EXACT GOWERS 1998 DERIVATIVE PIGEONHOLE ON `Z/NZ`)**:
    For EVERY `N > 0` and EVERY `f : Z/NZ → Int`, there exists a shift `h0 < N` whose multiplicative
    derivative `Δ_{h0} f` satisfies `U3_Z N f <= N * U2_Z N (derivZ N f h0)`. -/
theorem z_u3_exists_dense_u2_derivative (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    ∃ h0, h0 < N ∧ U3_Z N f ≤ (N : Int) * U2_Z N (derivZ N f h0) := by
  have hU3_eq : U3_Z N f = intFinSum (fun h1 => U2_Z N (derivZ N f h1)) N := by
    unfold U3_Z U2_Z derivZ
    apply intFinSum_congr N
    intro h1 _
    apply intFinSum_congr N
    intro h2 _
    dsimp only
    congr 1 <;>
      (apply intFinSum_congr N
       intro x _
       have hm : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
         rw [Nat.mod_add_mod]
         congr 1
         omega
       rw [hm]
       grind)
  rw [hU3_eq]
  have hmax : ∀ (g : Nat → Int) m, 0 < m → ∃ i, i < m ∧ intFinSum g m ≤ (m : Int) * g i := by
    intro g m
    induction m with
    | zero =>
      intro h
      omega
    | succ q ih =>
      intro _
      cases q with
      | zero => exact ⟨0, by omega, by simp [intFinSum]⟩
      | succ r =>
        match ih (by omega) with
        | ⟨i0, hi0, hle0⟩ =>
          by_cases hcmp : g i0 ≤ g (r + 1)
          · refine ⟨r + 1, by omega, ?_⟩
            change intFinSum g (r + 1) + g (r + 1) ≤ ((r + 1 + 1 : Nat) : Int) * g (r + 1)
            have h1 := Int.mul_le_mul_of_nonneg_left hcmp (by omega : (0 : Int) ≤ ((r + 1 : Nat) : Int))
            have h2 : intFinSum g (r + 1) ≤ ((r + 1 : Nat) : Int) * g (r + 1) := Int.le_trans hle0 h1
            have hre : ((r + 1 + 1 : Nat) : Int) * g (r + 1) =
                ((r + 1 : Nat) : Int) * g (r + 1) + g (r + 1) := by grind
            omega
          · refine ⟨i0, by omega, ?_⟩
            change intFinSum g (r + 1) + g (r + 1) ≤ ((r + 1 + 1 : Nat) : Int) * g i0
            have hre : ((r + 1 + 1 : Nat) : Int) * g i0 =
                ((r + 1 : Nat) : Int) * g i0 + g i0 := by grind
            omega
  exact hmax (fun h1 => U2_Z N (derivZ N f h1)) N hN

end Erdos142.ZM03Gowers98Bridge
