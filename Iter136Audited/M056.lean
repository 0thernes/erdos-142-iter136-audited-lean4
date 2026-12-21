set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M056 — Exact Constant-1 `U^3` Polynomial Inverse Core & 2D Additive Energy on `F_2^n`

- **Original atlas filename:** `S4_PolyInverse_U3_F2_Core.lean`
- **Namespace:** `Erdos142.S4PolyInverseU3F2`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/API incompatibilities and minor syntax typos:
the `intFinSum_swap` zero-case rewrite, `intFinSum_indicator` congruence target,
single-line `have ... := by ...; ...` semicolon scoping in `int_sq_nonneg`,
`int_cs_2d`, `intFinSum_f2Add_eq`, and `chi2_sum_single`, the `Int.le_total 1 S`
boundary branch in `int_cs_2d`, nonlinear `a % 2` splitting in `f2Dot_add_right`,
dependent `Decidable` rewriting inside `if ...` in `chi2_sum_single`, renamed
`Int.ofNat_pos`/`Int.ofNat_nonneg` constants, rewrite ordering and `f2Add_assoc`
argument list / stray `M)` typo in `s4_u3_shift_coupling_sq_f2`, and `subst hea`
variable elimination in `s4_u3_poly_additive_energy_f2`. No mathematical defects
were found in any of the 34 original theorem statements. All 34 original theorems
are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core,
accompanied by a constructive finite-argmax selector (`maxDerivWalshPhi`), an
unconditional existential corollary (`s4_u3_exists_energy_lb_f2`),
and an all-dimension sharpness theorem (`s4_u3_energy_lb_sharp_one`)
proving that the constant-1 exponent `2^(9*n)` is achieved with exact equality by
`f ≡ 1`, `phi ≡ 0` for every `n : Nat`.

**Exact formal boundary:** This module machine-checks the exact cleared-denominator
integer harmonic-analysis front end of the Gowers `U^3` inverse theorem over
`F_2^n` (for all `n : Nat`): bitwise XOR group laws (`f2Add`), inner product
(`f2Dot`), Walsh–Hadamard characters (`chi2`) and orthogonality, Parseval's
identity (`parseval_f2`), the exact `2^n * U2_f2 n f = ∑ (walsh n f γ)^4`
identity (`u2_eq_walsh_l4_f2`), the sharp constant-1 `U^2` inverse bound
(`u2_poly_inverse_f2`), maximal derivative-spectrum extraction
(`s4_u3_max_deriv_spectrum_f2`), the exact constant-1 shift-coupling inequality
(`s4_u3_shift_coupling_sq_f2`), the polynomial 2D additive-energy lower bound
(`s4_u3_poly_additive_energy_f2`), and the threshold-free corollary
`U3_f2 n f ^ 3 ≤ 2^(9*n) * E_add2D n (fun _ => true) phi`
(`s4_u3_unconditional_energy_lb_f2`). Downstream Balog–Szemerédi–Gowers,
Freiman/Bogolyubov/PFR, symmetry, and quadratic-phase correlation steps needed for
a full `U^3` inverse theorem are external to this standalone module.
-/

namespace Erdos142.S4PolyInverseU3F2

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact `F_2^n` Bitwise Algebra -/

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
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_right c f k]; grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum, intFinSum_const c k]; grind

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

theorem intFinSum_base2_split (f : Nat → Int) :
    ∀ m, intFinSum f (2 * m) =
         intFinSum (fun q => f (2 * q)) m + intFinSum (fun q => f (2 * q + 1)) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_base2_split f m]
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

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) ≤
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 ≤ A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 ≤ B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 ≤ (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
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

private theorem two_pow_int_pos : ∀ k : Nat, (0 : Int) < (2 ^ k : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_int_pos k
    rw [Int.pow_succ]
    omega

private theorem natCast_two_pow : ∀ k : Nat, ((2 ^ k : Nat) : Int) = (2 ^ k : Int)
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_two_pow k]
    rfl

/-! ### Part 2: Exact `F_2^n` Addition (`f2Add`), Characters (`chi2`), Parseval & `U^2 = ℓ^4` -/

def f2Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 2 + y % 2) % 2 + 2 * f2Add n (x / 2) (y / 2)

def f2Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 2) * (x % 2) + f2Dot n (a / 2) (x / 2)) % 2

def chi2 (n a x : Nat) : Int := if f2Dot n a x = 0 then 1 else -1

theorem f2Add_lt : ∀ n x y, f2Add n x y < 2 ^ n
  | 0, _, _ => by simp [f2Add]
  | n + 1, x, y => by
    simp only [f2Add, Nat.pow_succ]
    have ih := f2Add_lt n (x / 2) (y / 2)
    omega

theorem f2Add_comm : ∀ n x y, f2Add n x y = f2Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f2Add]
    rw [Nat.add_comm (x % 2) (y % 2), f2Add_comm n (x / 2) (y / 2)]

theorem f2Add_zero_right : ∀ n x, x < 2 ^ n → f2Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f2Add, hx]
  | n + 1, x, hx => by
    simp only [f2Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f2Add_zero_right n (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f2Add_self : ∀ n x, f2Add n x x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f2Add, f2Add_self n (x / 2)]
    omega

theorem f2Add_assoc : ∀ n x y z, f2Add n (f2Add n x y) z = f2Add n x (f2Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f2Add]
    have hm1 : ((x % 2 + y % 2) % 2 + 2 * f2Add n (x / 2) (y / 2)) % 2 = (x % 2 + y % 2) % 2 := by omega
    have hd1 : ((x % 2 + y % 2) % 2 + 2 * f2Add n (x / 2) (y / 2)) / 2 = f2Add n (x / 2) (y / 2) := by omega
    have hm2 : ((y % 2 + z % 2) % 2 + 2 * f2Add n (y / 2) (z / 2)) % 2 = (y % 2 + z % 2) % 2 := by omega
    have hd2 : ((y % 2 + z % 2) % 2 + 2 * f2Add n (y / 2) (z / 2)) / 2 = f2Add n (y / 2) (z / 2) := by omega
    rw [hm1, hd1, hm2, hd2, f2Add_assoc n (x / 2) (y / 2) (z / 2)]
    omega

theorem f2Add_eq_zero_iff (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    f2Add n a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have h1 : f2Add n (f2Add n a b) b = a := by
      rw [f2Add_assoc, f2Add_self, f2Add_zero_right n a ha]
    rw [h0, f2Add_comm, f2Add_zero_right n b hb] at h1
    exact h1.symm
  · intro heq
    subst heq
    exact f2Add_self n a

private theorem f2Add_shift_cancel (n a b x : Nat) (hb : b < 2 ^ n) :
    f2Add n (f2Add n a x) (f2Add n b x) = f2Add n a b := by
  rw [f2Add_assoc n a x (f2Add n b x)]
  rw [f2Add_comm n b x, ← f2Add_assoc n x x b, f2Add_self n x, f2Add_comm n 0 b, f2Add_zero_right n b hb]

theorem intFinSum_f2Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f2Add n x t)) (2 ^ n) = intFinSum f (2 ^ n)
  | 0, f, t => by simp [intFinSum, f2Add]
  | n + 1, f, t => by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h2, intFinSum_base2_split, intFinSum_base2_split]
    have h0 : intFinSum (fun q => f (f2Add (n + 1) (2 * q) t)) (2 ^ n) =
              intFinSum (fun q => f (t % 2 + 2 * q)) (2 ^ n) := by
      have hc : ∀ q, q < 2 ^ n → f (f2Add (n + 1) (2 * q) t) = f (t % 2 + 2 * f2Add n q (t / 2)) := by
        intro q _
        simp only [f2Add]
        have hm : (2 * q) % 2 = 0 := by omega
        have hd : (2 * q) / 2 = q := by omega
        rw [hm, hd, Nat.zero_add, Nat.mod_mod]
      rw [intFinSum_congr (2 ^ n) hc]
      exact intFinSum_f2Add_eq n (fun q => f (t % 2 + 2 * q)) (t / 2)
    have h1 : intFinSum (fun q => f (f2Add (n + 1) (2 * q + 1) t)) (2 ^ n) =
              intFinSum (fun q => f ((1 + t % 2) % 2 + 2 * q)) (2 ^ n) := by
      have hc : ∀ q, q < 2 ^ n → f (f2Add (n + 1) (2 * q + 1) t) = f ((1 + t % 2) % 2 + 2 * f2Add n q (t / 2)) := by
        intro q _
        simp only [f2Add]
        have hm : (2 * q + 1) % 2 = 1 := by omega
        have hd : (2 * q + 1) / 2 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (2 ^ n) hc]
      exact intFinSum_f2Add_eq n (fun q => f ((1 + t % 2) % 2 + 2 * q)) (t / 2)
    rw [h0, h1]
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    match ht with
    | Or.inl h =>
      rw [h]
      simp only [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < 2)]
      have hc1 : ∀ q, q < 2 ^ n → f (1 + 2 * q) = f (2 * q + 1) := fun q _ => by rw [Nat.add_comm]
      rw [intFinSum_congr (2 ^ n) hc1]
    | Or.inr h =>
      rw [h]
      simp only [Nat.mod_self, Nat.zero_add]
      have hc1 : ∀ q, q < 2 ^ n → f (1 + 2 * q) = f (2 * q + 1) := fun q _ => by rw [Nat.add_comm]
      rw [intFinSum_congr (2 ^ n) hc1, Int.add_comm]

theorem f2Dot_comm : ∀ n a x, f2Dot n a x = f2Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f2Dot]
    rw [f2Dot_comm n (a / 2) (x / 2), Nat.mul_comm (a % 2) (x % 2)]

theorem f2Dot_add_right : ∀ n a x y, f2Dot n a (f2Add n x y) = (f2Dot n a x + f2Dot n a y) % 2
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f2Add, f2Dot]
    have hm : ((x % 2 + y % 2) % 2 + 2 * f2Add n (x / 2) (y / 2)) % 2 = (x % 2 + y % 2) % 2 := by omega
    have hd : ((x % 2 + y % 2) % 2 + 2 * f2Add n (x / 2) (y / 2)) / 2 = f2Add n (x / 2) (y / 2) := by omega
    rw [hm, hd, f2Dot_add_right n (a / 2) (x / 2) (y / 2)]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    match ha with
    | Or.inl ha0 =>
      rw [ha0]
      simp only [Nat.zero_mul, Nat.zero_add]
      omega
    | Or.inr ha1 =>
      rw [ha1]
      simp only [Nat.one_mul]
      omega

theorem chi2_comm (n a x : Nat) : chi2 n a x = chi2 n x a := by
  unfold chi2
  rw [f2Dot_comm]

theorem chi2_sq (n a x : Nat) : chi2 n a x * chi2 n a x = 1 := by
  unfold chi2
  split <;> decide

theorem chi2_add_right (n a x y : Nat) : chi2 n a (f2Add n x y) = chi2 n a x * chi2 n a y := by
  unfold chi2
  rw [f2Dot_add_right]
  have hx : f2Dot n a x = 0 ∨ f2Dot n a x = 1 := by
    cases n with
    | zero => simp [f2Dot]
    | succ _ => unfold f2Dot; omega
  have hy : f2Dot n a y = 0 ∨ f2Dot n a y = 1 := by
    cases n with
    | zero => simp [f2Dot]
    | succ _ => unfold f2Dot; omega
  match hx, hy with
  | Or.inl h1, Or.inl h2 => simp [h1, h2]
  | Or.inl h1, Or.inr h2 => simp [h1, h2]
  | Or.inr h1, Or.inl h2 => simp [h1, h2]
  | Or.inr h1, Or.inr h2 => simp [h1, h2]

theorem chi2_sum_single :
    ∀ n c, c < 2 ^ n → intFinSum (fun x => chi2 n c x) (2 ^ n) = if c = 0 then (2 ^ n : Int) else 0
  | 0, c, hc => by
    have h0 : c = 0 := by simp at hc; omega
    subst h0
    simp [intFinSum, chi2, f2Dot]
  | n + 1, c, hc => by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h2, intFinSum_base2_split]
    have h0 : intFinSum (fun q => chi2 (n + 1) c (2 * q)) (2 ^ n) =
              intFinSum (fun q => chi2 n (c / 2) q) (2 ^ n) := by
      apply intFinSum_congr (2 ^ n)
      intro q _
      have hdot : f2Dot (n + 1) c (2 * q) = f2Dot n (c / 2) q := by
        simp only [f2Dot]
        have hm : (2 * q) % 2 = 0 := by omega
        have hd : (2 * q) / 2 = q := by omega
        rw [hm, hd, Nat.mul_zero, Nat.zero_add]
        have hlt : f2Dot n (c / 2) q < 2 := by
          cases n with
          | zero => simp [f2Dot]
          | succ _ => unfold f2Dot; omega
        exact Nat.mod_eq_of_lt hlt
      unfold chi2
      rw [hdot]
    have h1 : intFinSum (fun q => chi2 (n + 1) c (2 * q + 1)) (2 ^ n) =
              (if c % 2 = 0 then 1 else -1) * intFinSum (fun q => chi2 n (c / 2) q) (2 ^ n) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (2 ^ n)
      intro q _
      have hdot : f2Dot (n + 1) c (2 * q + 1) = (c % 2 + f2Dot n (c / 2) q) % 2 := by
        simp only [f2Dot]
        have hm : (2 * q + 1) % 2 = 1 := by omega
        have hd : (2 * q + 1) / 2 = q := by omega
        rw [hm, hd, Nat.mul_one]
      unfold chi2
      rw [hdot]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      have hdt : f2Dot n (c / 2) q = 0 ∨ f2Dot n (c / 2) q = 1 := by
        cases n with
        | zero => simp [f2Dot]
        | succ _ => unfold f2Dot; omega
      match hc2, hdt with
      | Or.inl a, Or.inl b => simp [a, b]
      | Or.inl a, Or.inr b => simp [a, b]
      | Or.inr a, Or.inl b => simp [a, b]
      | Or.inr a, Or.inr b => simp [a, b]
    rw [h0, h1, chi2_sum_single n (c / 2) (by rw [Nat.pow_succ] at hc; omega)]
    by_cases hcm : c % 2 = 0
    · by_cases hcd : c / 2 = 0
      · have hc0 : c = 0 := by omega
        rw [hcm, hcd, hc0]
        simp only [ite_true, Int.one_mul]
        rw [Int.pow_succ]
        grind
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn]
      omega

/-! ### Part 3: Walsh-Hadamard, Exact `U^2 = ℓ^4`, Sharp `U^2` Inverse & `U^3` Quadratic Invariance -/

def L2_f2 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (2 ^ n)
def walsh (n : Nat) (f : Nat → Int) (gam : Nat) : Int := intFinSum (fun x => f x * chi2 n gam x) (2 ^ n)
def derivF2 (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f2Add n x h)
def derivWalsh (n : Nat) (f : Nat → Int) (h gam : Nat) : Int := walsh n (derivF2 n f h) gam
def U2_f2 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => let s := intFinSum (fun x => derivF2 n f h x) (2 ^ n); s * s) (2 ^ n)
def U3_f2 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f2 n (derivF2 n f h)) (2 ^ n)

theorem parseval_f2 (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => walsh n f gam * walsh n f gam) (2 ^ n) = (2 ^ n : Int) * L2_f2 n f := by
  let M := 2 ^ n
  have hexp : ∀ gam, gam < M →
      walsh n f gam * walsh n f gam =
      intFinSum (fun x => intFinSum (fun y => (f x * f y) * chi2 n gam (f2Add n x y)) M) M := by
    intro gam _
    unfold walsh
    rw [← intFinSum_mul_right]
    apply intFinSum_congr M
    intro x _
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro y _
    rw [chi2_add_right]
    grind
  rw [intFinSum_congr M hexp, intFinSum_swap]
  rw [intFinSum_congr M (fun x _ => intFinSum_swap _ M M)]
  have hdiag : ∀ x, x < M →
      intFinSum (fun y => intFinSum (fun gam => (f x * f y) * chi2 n gam (f2Add n x y)) M) M =
      (2 ^ n : Int) * (f x * f x) := by
    intro x hx
    have hy : ∀ y, y < M →
        intFinSum (fun gam => (f x * f y) * chi2 n gam (f2Add n x y)) M =
        if y = x then (2 ^ n : Int) * (f x * f x) else 0 := by
      intro y hy
      rw [intFinSum_mul_left, intFinSum_congr M (fun gam _ => chi2_comm n gam _),
          chi2_sum_single n (f2Add n x y) (f2Add_lt n _ _)]
      by_cases heq : y = x
      · subst heq
        simp [f2Add_self]
        grind
      · have hnz : f2Add n x y ≠ 0 := fun h0 => heq ((f2Add_eq_zero_iff n x y hx hy).mp h0).symm
        simp [heq, hnz]
    rw [intFinSum_congr M hy, intFinSum_indicator (fun _ => (2 ^ n : Int) * (f x * f x)) x M hx]
  rw [intFinSum_congr M hdiag, intFinSum_mul_left]
  rfl

/-- **EXACT `U^2 = ℓ^4` IDENTITY ON `F_2^n`**: `2^n * U2_f2 n f = ∑_{γ < 2^n} (walsh n f γ)^4`. -/
theorem u2_eq_walsh_l4_f2 (n : Nat) (f : Nat → Int) :
    (2 ^ n : Int) * U2_f2 n f =
    intFinSum (fun gam => (walsh n f gam * walsh n f gam) * (walsh n f gam * walsh n f gam)) (2 ^ n) := by
  let M := 2 ^ n
  let corr : Nat → Int := fun h => intFinSum (fun x => derivF2 n f h x) M
  have hwc : ∀ gam, gam < M → walsh n corr gam = walsh n f gam * walsh n f gam := by
    intro gam _
    unfold walsh corr derivF2
    have h1 : ∀ h, h < M →
        intFinSum (fun x => f x * f (f2Add n x h)) M * chi2 n gam h =
        intFinSum (fun x => (f x * chi2 n gam x) * (f (f2Add n x h) * chi2 n gam (f2Add n x h))) M := by
      intro h _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro x _
      rw [chi2_add_right]
      have hsq : chi2 n gam x * chi2 n gam x = 1 := chi2_sq n gam x
      grind
    rw [intFinSum_congr M h1, intFinSum_swap]
    have h2 : ∀ x, x < M →
        intFinSum (fun h => (f x * chi2 n gam x) * (f (f2Add n x h) * chi2 n gam (f2Add n x h))) M =
        (f x * chi2 n gam x) * intFinSum (fun y => f y * chi2 n gam y) M := by
      intro x _
      rw [intFinSum_mul_left]
      congr 1
      have hc : intFinSum (fun h => f (f2Add n x h) * chi2 n gam (f2Add n x h)) M =
                intFinSum (fun h => f (f2Add n h x) * chi2 n gam (f2Add n h x)) M :=
        intFinSum_congr M (fun h _ => by rw [f2Add_comm])
      rw [hc]
      exact intFinSum_f2Add_eq n (fun y => f y * chi2 n gam y) x
    rw [intFinSum_congr M h2, intFinSum_mul_right]
  have hp := parseval_f2 n corr
  rw [intFinSum_congr M (fun gam hgam => by rw [hwc gam hgam])] at hp
  exact hp.symm

/-- **SHARP CONSTANT-1 `U^2` POLYNOMIAL INVERSE ON `F_2^n`**:
    If `∀ γ < 2^n, (walsh n f γ)^2 ≤ W2_max`, then `U2_f2 n f ≤ L2_f2 n f * W2_max`. -/
theorem u2_poly_inverse_f2 (n : Nat) (f : Nat → Int) (W2_max : Int)
    (hmax : ∀ gam, gam < 2 ^ n → walsh n f gam * walsh n f gam ≤ W2_max) :
    U2_f2 n f ≤ L2_f2 n f * W2_max := by
  have h4 := u2_eq_walsh_l4_f2 n f
  have hle : intFinSum (fun gam => (walsh n f gam * walsh n f gam) * (walsh n f gam * walsh n f gam)) (2 ^ n) ≤
             intFinSum (fun gam => (walsh n f gam * walsh n f gam) * W2_max) (2 ^ n) := by
    apply intFinSum_mono (2 ^ n)
    intro gam hgam
    exact Int.mul_le_mul_of_nonneg_left (hmax gam hgam) (int_sq_nonneg _)
  rw [intFinSum_mul_right, parseval_f2, ← h4] at hle
  have hpos : (0 : Int) < (2 ^ n : Int) := two_pow_int_pos n
  have hre : (2 ^ n : Int) * L2_f2 n f * W2_max = (2 ^ n : Int) * (L2_f2 n f * W2_max) := by grind
  rw [hre] at hle
  by_cases hres : U2_f2 n f ≤ L2_f2 n f * W2_max
  · exact hres
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left (by omega : L2_f2 n f * W2_max < U2_f2 n f) hpos
    omega

/-- **MAIN S4 THEOREM 1 (EXACT CONSTANT-1 `U^3 ⇒` MAX-DERIVATIVE-SPECTRUM EXTRACTION ON `F_2^n`)**:
    For every bounded `f : F_2^n → Int` (`f(x)^2 ≤ 1`) and any maximal-frequency selector `phi`:
      `U3_f2 n f ≤ 2^n * ∑_{h < 2^n} (derivWalsh n f h (phi h))^2`. -/
theorem s4_u3_max_deriv_spectrum_f2 (n : Nat) (f : Nat → Int) (phi : Nat → Nat)
    (hbd : ∀ x, x < 2 ^ n → f x * f x ≤ 1)
    (hphi_max : ∀ h gam, h < 2 ^ n → gam < 2 ^ n →
      derivWalsh n f h gam * derivWalsh n f h gam ≤ derivWalsh n f h (phi h) * derivWalsh n f h (phi h)) :
    U3_f2 n f ≤ (2 ^ n : Int) * intFinSum (fun h => derivWalsh n f h (phi h) * derivWalsh n f h (phi h)) (2 ^ n) := by
  unfold U3_f2
  rw [← intFinSum_mul_left]
  apply intFinSum_mono (2 ^ n)
  intro h hh
  have hu2 := u2_poly_inverse_f2 n (derivF2 n f h) (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))
    (fun gam hgam => hphi_max h gam hh hgam)
  have hL2 : L2_f2 n (derivF2 n f h) ≤ (2 ^ n : Int) := by
    unfold L2_f2 derivF2
    have hpt : ∀ x, x < 2 ^ n → (f x * f (f2Add n x h)) * (f x * f (f2Add n x h)) ≤ 1 := by
      intro x hx
      have hre : (f x * f (f2Add n x h)) * (f x * f (f2Add n x h)) =
                 (f x * f x) * (f (f2Add n x h) * f (f2Add n x h)) := by grind
      rw [hre]
      have h1 := hbd x hx
      have h2 := hbd (f2Add n x h) (f2Add_lt n _ _)
      have hnn := int_sq_nonneg (f x)
      have hm := Int.mul_le_mul_of_nonneg_left h2 hnn
      omega
    have hs := intFinSum_mono (2 ^ n) hpt
    rw [intFinSum_const, Int.mul_one, natCast_two_pow] at hs
    exact hs
  exact Int.le_trans hu2 (Int.mul_le_mul_of_nonneg_right hL2 (int_sq_nonneg _))

/-! ### Part 4: Exact Constant-1 Shift-Coupling & Unconditional Polynomial `U^3 ⇒ 2D Additive Energy` -/

def indInt (b : Bool) : Int := if b then 1 else 0

def E_add2D (n : Nat) (H : Nat → Bool) (phi : Nat → Nat) : Int :=
  let M := 2 ^ n
  intFinSum (fun a => intFinSum (fun b =>
    let r := intFinSum (fun h1 => intFinSum (fun h2 =>
      if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) M) M
    r * r) M) M

/-- **MAIN S4 THEOREM 2 (EXACT CONSTANT-1 SHIFT-COUPLING ON `F_2^n`)**:
    For any subset `H : Nat → Bool`, any map `phi : Nat → Nat`, and bounded `|f| ≤ 1`:
      `(∑_{h ∈ H} derivWalsh(h, phi h)^2)^2 ≤ 2^(2*n) * ∑_{h1, h2 ∈ H} derivWalsh(h1 ⊕ h2, phi h1 ⊕ phi h2)^2`. -/
theorem s4_u3_shift_coupling_sq_f2 (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat)
    (hbd : ∀ x, x < 2 ^ n → f x * f x ≤ 1) :
    let M := 2 ^ n
    let S := intFinSum (fun h => indInt (H h) * (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))) M
    S * S ≤ (2 ^ (2 * n) : Int) *
      intFinSum (fun h1 => intFinSum (fun h2 =>
        indInt (H h1) * indInt (H h2) *
        (derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)) *
         derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)))) M) M := by
  dsimp only
  let M := 2 ^ n
  let S := intFinSum (fun h => indInt (H h) * (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))) M
  let G : Nat → Nat → Int := fun x y =>
    intFinSum (fun u => indInt (H (f2Add n x u)) * f u * f (f2Add n (f2Add n x y) u) * chi2 n (phi (f2Add n x u)) (f2Add n x y)) M
  have hS_eq : S = intFinSum (fun x => intFinSum (fun y => (f x * f y) * G x y) M) M := by
    unfold S derivWalsh walsh derivF2
    have hexp : ∀ h, h < M →
        indInt (H h) * (intFinSum (fun a => f a * f (f2Add n a h) * chi2 n (phi h) a) M *
                        intFinSum (fun b => f b * f (f2Add n b h) * chi2 n (phi h) b) M) =
        intFinSum (fun x => intFinSum (fun y =>
          (f x * f y) * (indInt (H h) * f (f2Add n x h) * f (f2Add n y h) * chi2 n (phi h) (f2Add n x y))) M) M := by
      intro h _
      rw [← intFinSum_mul_right, ← intFinSum_mul_left]
      apply intFinSum_congr M
      intro x _
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr M
      intro y _
      rw [chi2_add_right]
      grind
    rw [intFinSum_congr M hexp, intFinSum_swap]
    rw [intFinSum_congr M (fun x _ => intFinSum_swap _ M M)]
    apply intFinSum_congr M
    intro x _
    apply intFinSum_congr M
    intro y _
    rw [intFinSum_mul_left]
    congr 1
    rw [← intFinSum_f2Add_eq n (fun h => indInt (H h) * f (f2Add n x h) * f (f2Add n y h) * chi2 n (phi h) (f2Add n x y)) x]
    unfold G
    apply intFinSum_congr M
    intro u hu
    have e2 : f2Add n x (f2Add n u x) = u := by
      rw [f2Add_comm n u x, ← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n u hu]
    have e3 : f2Add n y (f2Add n u x) = f2Add n (f2Add n x y) u := by
      rw [f2Add_comm n u x, ← f2Add_assoc, f2Add_comm n y x]
    have e1 : f2Add n u x = f2Add n x u := f2Add_comm n u x
    rw [e2, e3, e1]
  have hcs := int_cs_2d (fun x y => f x * f y) G M M
  rw [← hS_eq] at hcs
  have hL2_2d : intFinSum (fun x => intFinSum (fun y => (f x * f y) * (f x * f y)) M) M ≤ (2 ^ (2 * n) : Int) := by
    have hpt : ∀ x, x < M → intFinSum (fun y => (f x * f y) * (f x * f y)) M ≤ (2 ^ n : Int) := by
      intro x hx
      have h1 : ∀ y, y < M → (f x * f y) * (f x * f y) ≤ 1 := by
        intro y hy
        have hre : (f x * f y) * (f x * f y) = (f x * f x) * (f y * f y) := by grind
        rw [hre]
        have hm := Int.mul_le_mul_of_nonneg_left (hbd y hy) (int_sq_nonneg (f x))
        have hx1 := hbd x hx
        omega
      have hs := intFinSum_mono M h1
      rw [intFinSum_const, Int.mul_one, natCast_two_pow] at hs
      exact hs
    have hs := intFinSum_mono M hpt
    rw [intFinSum_const, natCast_two_pow] at hs
    have hp : (2 ^ n : Int) * (2 ^ n : Int) = (2 ^ (2 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hp] at hs
    exact hs
  have hG_sq : intFinSum (fun x => intFinSum (fun y => G x y * G x y) M) M =
               intFinSum (fun h1 => intFinSum (fun h2 =>
                 indInt (H h1) * indInt (H h2) *
                 (derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)) *
                  derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)))) M) M := by
    have hexpG : ∀ x y, x < M → y < M →
        G x y * G x y =
        intFinSum (fun u1 => intFinSum (fun u2 =>
          (indInt (H (f2Add n x u1)) * indInt (H (f2Add n x u2))) *
          (f u1 * f u2) * (f (f2Add n (f2Add n x y) u1) * f (f2Add n (f2Add n x y) u2)) *
          chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) (f2Add n x y)) M) M := by
      intro x y _ _
      unfold G
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro u1 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro u2 _
      have hchi :
          chi2 n (phi (f2Add n x u1)) (f2Add n x y) * chi2 n (phi (f2Add n x u2)) (f2Add n x y) =
          chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) (f2Add n x y) := by
        rw [chi2_comm n (phi (f2Add n x u1)) (f2Add n x y),
            chi2_comm n (phi (f2Add n x u2)) (f2Add n x y),
            chi2_comm n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) (f2Add n x y),
            chi2_add_right]
      rw [← hchi]
      grind
    have hinner_x : ∀ x, x < M →
        intFinSum (fun y => G x y * G x y) M =
        intFinSum (fun h1 => intFinSum (fun h2 =>
          indInt (H h1) * indInt (H h2) *
          (f (f2Add n x h1) * f (f2Add n x h2) * chi2 n (f2Add n (phi h1) (phi h2)) (f2Add n x h1)) *
          derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2))) M) M := by
      intro x hx
      rw [intFinSum_congr M (fun y hy => hexpG x y hx hy)]
      have hsh_w : intFinSum (fun y => intFinSum (fun u1 => intFinSum (fun u2 =>
            (indInt (H (f2Add n x u1)) * indInt (H (f2Add n x u2))) * (f u1 * f u2) *
            (f (f2Add n (f2Add n x y) u1) * f (f2Add n (f2Add n x y) u2)) *
            chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) (f2Add n x y)) M) M) M =
          intFinSum (fun u1 => intFinSum (fun u2 =>
            (indInt (H (f2Add n x u1)) * indInt (H (f2Add n x u2))) * (f u1 * f u2) *
            intFinSum (fun w => f (f2Add n w u1) * f (f2Add n w u2) *
              chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) w) M) M) M := by
        rw [← intFinSum_f2Add_eq n (fun y => intFinSum (fun u1 => intFinSum (fun u2 =>
          (indInt (H (f2Add n x u1)) * indInt (H (f2Add n x u2))) * (f u1 * f u2) *
          (f (f2Add n (f2Add n x y) u1) * f (f2Add n (f2Add n x y) u2)) *
          chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) (f2Add n x y)) M) M) x]
        have hcan : ∀ w, w < M → f2Add n x (f2Add n w x) = w := fun w hw => by
          rw [f2Add_comm n w x, ← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n w hw]
        rw [intFinSum_congr M (fun w hw => intFinSum_congr M (fun u1 _ => intFinSum_congr M (fun u2 _ => by rw [hcan w hw])))]
        rw [intFinSum_swap]
        apply intFinSum_congr M
        intro u1 _
        rw [intFinSum_swap]
        apply intFinSum_congr M
        intro u2 _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr M
        intro w _
        grind
      rw [hsh_w]
      have hw_eval : ∀ u1 u2, u1 < M → u2 < M →
          intFinSum (fun w => f (f2Add n w u1) * f (f2Add n w u2) *
            chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) w) M =
          chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) u1 *
          derivWalsh n f (f2Add n u1 u2) (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) := by
        intro u1 u2 _ _
        rw [← intFinSum_f2Add_eq n (fun w => f (f2Add n w u1) * f (f2Add n w u2) *
          chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) w) u1]
        unfold derivWalsh walsh derivF2
        rw [← intFinSum_mul_left]
        apply intFinSum_congr M
        intro z hz
        have e1 : f2Add n (f2Add n z u1) u1 = z := by
          rw [f2Add_assoc, f2Add_self, f2Add_zero_right n z hz]
        have e2 : f2Add n (f2Add n z u1) u2 = f2Add n z (f2Add n u1 u2) := f2Add_assoc n z u1 u2
        rw [e1, e2, chi2_add_right]
        grind
      rw [intFinSum_congr M (fun u1 hu1 => intFinSum_congr M (fun u2 hu2 => by rw [hw_eval u1 u2 hu1 hu2]))]
      rw [← intFinSum_f2Add_eq n (fun u1 => intFinSum (fun u2 =>
        indInt (H (f2Add n x u1)) * indInt (H (f2Add n x u2)) * (f u1 * f u2) *
        (chi2 n (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))) u1 *
         derivWalsh n f (f2Add n u1 u2) (f2Add n (phi (f2Add n x u1)) (phi (f2Add n x u2))))) M) x]
      apply intFinSum_congr M
      intro h1 hh1
      rw [← intFinSum_f2Add_eq n (fun u2 =>
        indInt (H (f2Add n x (f2Add n h1 x))) * indInt (H (f2Add n x u2)) * (f (f2Add n h1 x) * f u2) *
        (chi2 n (f2Add n (phi (f2Add n x (f2Add n h1 x))) (phi (f2Add n x u2))) (f2Add n h1 x) *
         derivWalsh n f (f2Add n (f2Add n h1 x) u2) (f2Add n (phi (f2Add n x (f2Add n h1 x))) (phi (f2Add n x u2))))) x]
      apply intFinSum_congr M
      intro h2 hh2
      have c1 : f2Add n x (f2Add n h1 x) = h1 := by
        rw [f2Add_comm n h1 x, ← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n h1 hh1]
      have c2 : f2Add n x (f2Add n h2 x) = h2 := by
        rw [f2Add_comm n h2 x, ← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n h2 hh2]
      have c3 : f2Add n (f2Add n h1 x) (f2Add n h2 x) = f2Add n h1 h2 :=
        f2Add_shift_cancel n h1 h2 x hh2
      have c4 : f2Add n h1 x = f2Add n x h1 := f2Add_comm n h1 x
      have c5 : f2Add n h2 x = f2Add n x h2 := f2Add_comm n h2 x
      rw [c1, c2, c3, c4, c5]
      grind
    rw [intFinSum_congr M hinner_x, intFinSum_swap]
    apply intFinSum_congr M
    intro h1 _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h2 _
    have hfac : intFinSum (fun x => indInt (H h1) * indInt (H h2) *
          (f (f2Add n x h1) * f (f2Add n x h2) * chi2 n (f2Add n (phi h1) (phi h2)) (f2Add n x h1)) *
          derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2))) M =
        indInt (H h1) * indInt (H h2) *
        (intFinSum (fun x => f (f2Add n x h1) * f (f2Add n x h2) * chi2 n (f2Add n (phi h1) (phi h2)) (f2Add n x h1)) M *
         derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2))) := by
      rw [← intFinSum_mul_right, ← intFinSum_mul_left]
      apply intFinSum_congr M
      intro x _
      grind
    rw [hfac]
    congr 1
    congr 1
    rw [← intFinSum_f2Add_eq n (fun x => f (f2Add n x h1) * f (f2Add n x h2) * chi2 n (f2Add n (phi h1) (phi h2)) (f2Add n x h1)) h1]
    unfold derivWalsh walsh derivF2
    apply intFinSum_congr M
    intro z hz
    have e1 : f2Add n (f2Add n z h1) h1 = z := by
      rw [f2Add_assoc, f2Add_self, f2Add_zero_right n z hz]
    have e2 : f2Add n (f2Add n z h1) h2 = f2Add n z (f2Add n h1 h2) := f2Add_assoc n z h1 h2
    rw [e1, e2]
  rw [hG_sq] at hcs
  have hRHS_nn : 0 ≤ intFinSum (fun h1 => intFinSum (fun h2 =>
      indInt (H h1) * indInt (H h2) *
      (derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)) *
       derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)))) M) M :=
    intFinSum_nonneg M (fun h1 _ => intFinSum_nonneg M (fun h2 _ => by
      have hi : 0 ≤ indInt (H h1) * indInt (H h2) := by cases H h1 <;> cases H h2 <;> decide
      exact Int.mul_nonneg hi (int_sq_nonneg _)))
  exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL2_2d hRHS_nn)

/-- **MAIN S4 THEOREM 3 (EXACT CONSTANT-1 POLYNOMIAL 2D ADDITIVE-ENERGY LOWER BOUND ON `F_2^n`)**:
    For any subset `H`, any map `phi : Nat → Nat` (`< 2^n`), and bounded `|f| ≤ 1`:
      `S^4 ≤ 2^(5*n) * U3_f2 n f * E_add2D n H phi`. -/
theorem s4_u3_poly_additive_energy_f2 (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat)
    (hbd : ∀ x, x < 2 ^ n → f x * f x ≤ 1) (hphi_lt : ∀ h, h < 2 ^ n → phi h < 2 ^ n) :
    let M := 2 ^ n
    let S := intFinSum (fun h => indInt (H h) * (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))) M
    (S * S) * (S * S) ≤ (2 ^ (5 * n) : Int) * U3_f2 n f * E_add2D n H phi := by
  have _ := hphi_lt
  dsimp only
  let M := 2 ^ n
  let S := intFinSum (fun h => indInt (H h) * (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))) M
  let r : Nat → Nat → Int := fun a b =>
    intFinSum (fun h1 => intFinSum (fun h2 =>
      if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) M) M
  have hstep1 := s4_u3_shift_coupling_sq_f2 n f H phi hbd
  dsimp only at hstep1
  have hgroup :
      intFinSum (fun h1 => intFinSum (fun h2 =>
        indInt (H h1) * indInt (H h2) *
        (derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)) *
         derivWalsh n f (f2Add n h1 h2) (f2Add n (phi h1) (phi h2)))) M) M =
      intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M := by
    have hrhs :
        intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M =
        intFinSum (fun h1 => intFinSum (fun h2 =>
          intFinSum (fun a => intFinSum (fun b =>
            (if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) *
            (derivWalsh n f a b * derivWalsh n f a b)) M) M) M) M := by
      unfold r
      have h1 : ∀ a, a < M → intFinSum (fun b => intFinSum (fun h1 => intFinSum (fun h2 =>
          if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) M) M *
          (derivWalsh n f a b * derivWalsh n f a b)) M =
          intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun b =>
            (if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) *
            (derivWalsh n f a b * derivWalsh n f a b)) M) M) M := by
        intro a _
        have hpull : ∀ b, b < M →
            intFinSum (fun h1 => intFinSum (fun h2 =>
              if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) M) M *
            (derivWalsh n f a b * derivWalsh n f a b) =
            intFinSum (fun h1 => intFinSum (fun h2 =>
              (if H h1 && H h2 && decide (f2Add n h1 h2 = a) && decide (f2Add n (phi h1) (phi h2) = b) then (1 : Int) else 0) *
              (derivWalsh n f a b * derivWalsh n f a b)) M) M := by
          intro b _
          rw [← intFinSum_mul_right]
          apply intFinSum_congr M
          intro h1 _
          rw [← intFinSum_mul_right]
        rw [intFinSum_congr M hpull, intFinSum_swap]
        apply intFinSum_congr M
        intro h1 _
        exact intFinSum_swap _ M M
      rw [intFinSum_congr M h1, intFinSum_swap]
      apply intFinSum_congr M
      intro h1 _
      exact intFinSum_swap _ M M
    rw [hrhs]
    apply intFinSum_congr M
    intro h1 _
    apply intFinSum_congr M
    intro h2 _
    let a0 := f2Add n h1 h2
    let b0 := f2Add n (phi h1) (phi h2)
    have ha0 : a0 < M := f2Add_lt n _ _
    have hb0 : b0 < M := f2Add_lt n _ _
    have ha_e : ∀ a, a < M →
        intFinSum (fun b =>
          (if H h1 && H h2 && decide (a0 = a) && decide (b0 = b) then (1 : Int) else 0) *
          (derivWalsh n f a b * derivWalsh n f a b)) M =
        if a = a0 then indInt (H h1) * indInt (H h2) * (derivWalsh n f a0 b0 * derivWalsh n f a0 b0) else 0 := by
      intro a _
      by_cases hea : a = a0
      · rw [hea]
        have hb_e : ∀ b, b < M →
            (if H h1 && H h2 && decide (a0 = a0) && decide (b0 = b) then (1 : Int) else 0) *
            (derivWalsh n f a0 b * derivWalsh n f a0 b) =
            if b = b0 then indInt (H h1) * indInt (H h2) * (derivWalsh n f a0 b0 * derivWalsh n f a0 b0) else 0 := by
          intro b _
          by_cases heb : b = b0
          · rw [heb]
            cases H h1 <;> cases H h2 <;> simp [indInt]
          · have hneb : b0 ≠ b := fun h => heb h.symm
            simp [heb, hneb]
        rw [intFinSum_congr M hb_e,
            intFinSum_indicator (fun _ => indInt (H h1) * indInt (H h2) * (derivWalsh n f a0 b0 * derivWalsh n f a0 b0)) b0 M hb0]
        simp
      · have hne : a0 ≠ a := fun h => hea h.symm
        have hz : intFinSum (fun b =>
            (if H h1 && H h2 && decide (a0 = a) && decide (b0 = b) then (1 : Int) else 0) *
            (derivWalsh n f a b * derivWalsh n f a b)) M = 0 := by
          calc intFinSum (fun b =>
                  (if H h1 && H h2 && decide (a0 = a) && decide (b0 = b) then (1 : Int) else 0) *
                  (derivWalsh n f a b * derivWalsh n f a b)) M
              = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun b _ => by simp [hne])
            _ = 0 := intFinSum_zero M
        rw [hz]
        simp [hea]
    rw [intFinSum_congr M ha_e,
        intFinSum_indicator (fun _ => indInt (H h1) * indInt (H h2) * (derivWalsh n f a0 b0 * derivWalsh n f a0 b0)) a0 M ha0]
  rw [hgroup] at hstep1
  have hsq1 := int_sq_le_sq (int_sq_nonneg S) hstep1
  have hcs2 := int_cs_2d r (fun a b => derivWalsh n f a b * derivWalsh n f a b) M M
  have hL4 : intFinSum (fun a => intFinSum (fun b =>
      (derivWalsh n f a b * derivWalsh n f a b) * (derivWalsh n f a b * derivWalsh n f a b)) M) M =
      (2 ^ n : Int) * U3_f2 n f := by
    unfold U3_f2
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro a _
    exact (u2_eq_walsh_l4_f2 n (derivF2 n f a)).symm
  rw [hL4] at hcs2
  have hE : intFinSum (fun a => intFinSum (fun b => r a b * r a b) M) M = E_add2D n H phi := rfl
  rw [hE] at hcs2
  have hpow4 : (2 ^ (2 * n) : Int) * (2 ^ (2 * n) : Int) = (2 ^ (4 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hpow5 : (2 ^ (4 * n) : Int) * (2 ^ n : Int) = (2 ^ (5 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hre : ((2 ^ (2 * n) : Int) * intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M) *
             ((2 ^ (2 * n) : Int) * intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M) =
             (2 ^ (4 * n) : Int) * (intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M *
                                    intFinSum (fun a => intFinSum (fun b => r a b * (derivWalsh n f a b * derivWalsh n f a b)) M) M) := by
    rw [← hpow4]
    grind
  rw [hre] at hsq1
  have h4nn : (0 : Int) ≤ (2 ^ (4 * n) : Int) := Int.le_of_lt (two_pow_int_pos (4 * n))
  have hcomb := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left hcs2 h4nn)
  have hfin : (2 ^ (4 * n) : Int) * (E_add2D n H phi * ((2 ^ n : Int) * U3_f2 n f)) =
              (2 ^ (5 * n) : Int) * U3_f2 n f * E_add2D n H phi := by
    rw [← hpow5]
    grind
  rw [hfin] at hcomb
  exact hcomb

/-- **UNCONDITIONAL DIRECT COROLLARY (ZERO THRESHOLDS, ZERO LOSSES, EXACT CONSTANT 1)**:
    For every bounded `f : F_2^n → Int` (`|f| ≤ 1`) and every maximal-frequency selector `phi`:
      `U3_f2 n f ^ 3 ≤ 2^(9*n) * E_add2D n (fun _ => true) phi`. -/
theorem s4_u3_unconditional_energy_lb_f2 (n : Nat) (f : Nat → Int) (phi : Nat → Nat)
    (hbd : ∀ x, x < 2 ^ n → f x * f x ≤ 1) (hphi_lt : ∀ h, h < 2 ^ n → phi h < 2 ^ n)
    (hphi_max : ∀ h gam, h < 2 ^ n → gam < 2 ^ n →
      derivWalsh n f h gam * derivWalsh n f h gam ≤ derivWalsh n f h (phi h) * derivWalsh n f h (phi h)) :
    U3_f2 n f * U3_f2 n f * U3_f2 n f ≤ (2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) phi := by
  let M := 2 ^ n
  let S := intFinSum (fun h => derivWalsh n f h (phi h) * derivWalsh n f h (phi h)) M
  have hU3_nn : 0 ≤ U3_f2 n f :=
    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))
  have hE_nn : 0 ≤ E_add2D n (fun _ => true) phi :=
    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))
  by_cases hU0 : U3_f2 n f = 0
  · rw [hU0]
    simp only [Int.zero_mul]
    exact Int.mul_nonneg (Int.le_of_lt (two_pow_int_pos (9 * n))) hE_nn
  · have hUpos : 0 < U3_f2 n f := by omega
    have h1 := s4_u3_max_deriv_spectrum_f2 n f phi hbd hphi_max
    have h2 := s4_u3_poly_additive_energy_f2 n f (fun _ => true) phi hbd hphi_lt
    dsimp only at h2
    have hS_eq : intFinSum (fun h => indInt true * (derivWalsh n f h (phi h) * derivWalsh n f h (phi h))) M = S := by
      unfold S
      apply intFinSum_congr M
      intro h _
      simp [indInt]
    rw [hS_eq] at h2
    have hsq1 := int_sq_le_sq hU3_nn h1
    have hsq2 := int_sq_le_sq (int_sq_nonneg (U3_f2 n f)) hsq1
    have hpow4 : ((2 ^ n : Int) * S) * ((2 ^ n : Int) * S) * (((2 ^ n : Int) * S) * ((2 ^ n : Int) * S)) =
                 (2 ^ (4 * n) : Int) * ((S * S) * (S * S)) := by
      have hp : (2 ^ n : Int) * (2 ^ n : Int) * (2 ^ n : Int) * (2 ^ n : Int) = (2 ^ (4 * n) : Int) := by
        rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
        congr 1
        omega
      rw [← hp]
      grind
    rw [hpow4] at hsq2
    have hcomb := Int.le_trans hsq2 (Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt (two_pow_int_pos (4 * n))))
    have hpow9 : (2 ^ (4 * n) : Int) * (2 ^ (5 * n) : Int) = (2 ^ (9 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    have hL : (U3_f2 n f * U3_f2 n f) * (U3_f2 n f * U3_f2 n f) =
              U3_f2 n f * (U3_f2 n f * U3_f2 n f * U3_f2 n f) := by grind
    have hR : (2 ^ (4 * n) : Int) * ((2 ^ (5 * n) : Int) * U3_f2 n f * E_add2D n (fun _ => true) phi) =
              U3_f2 n f * ((2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) phi) := by
      rw [← hpow9]
      grind
    rw [hL, hR] at hcomb
    by_cases hres : U3_f2 n f * U3_f2 n f * U3_f2 n f ≤ (2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) phi
    · exact hres
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega : (2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) phi < U3_f2 n f * U3_f2 n f * U3_f2 n f)
        hUpos
      omega

/-! ### Part 5: Constructive Argmax Selector, Non-Vacuity & Exact Constant-1 Sharpness -/

def argMaxSqBelow (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let best := argMaxSqBelow g k
    if g best * g best ≤ g (k + 1) * g (k + 1) then k + 1 else best

theorem argMaxSqBelow_le (g : Nat → Int) : ∀ k, argMaxSqBelow g k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [argMaxSqBelow]
    have ih := argMaxSqBelow_le g k
    split <;> omega

theorem argMaxSqBelow_spec (g : Nat → Int) :
    ∀ k i, i ≤ k → g i * g i ≤ g (argMaxSqBelow g k) * g (argMaxSqBelow g k)
  | 0, i, hi => by
    have h0 : i = 0 := by omega
    subst h0
    exact Int.le_refl _
  | k + 1, i, hi => by
    simp only [argMaxSqBelow]
    split
    · rename_i hge
      by_cases heq : i = k + 1
      · subst heq
        exact Int.le_refl _
      · exact Int.le_trans (argMaxSqBelow_spec g k i (by omega)) hge
    · rename_i hlt
      by_cases heq : i = k + 1
      · subst heq
        omega
      · exact argMaxSqBelow_spec g k i (by omega)

def maxDerivWalshPhi (n : Nat) (f : Nat → Int) (h : Nat) : Nat :=
  argMaxSqBelow (derivWalsh n f h) (2 ^ n - 1)

theorem maxDerivWalshPhi_lt (n : Nat) (f : Nat → Int) (h : Nat) :
    maxDerivWalshPhi n f h < 2 ^ n := by
  unfold maxDerivWalshPhi
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  have hle := argMaxSqBelow_le (derivWalsh n f h) (2 ^ n - 1)
  omega

theorem maxDerivWalshPhi_max (n : Nat) (f : Nat → Int) (h gam : Nat) (hgam : gam < 2 ^ n) :
    derivWalsh n f h gam * derivWalsh n f h gam ≤
    derivWalsh n f h (maxDerivWalshPhi n f h) * derivWalsh n f h (maxDerivWalshPhi n f h) := by
  unfold maxDerivWalshPhi
  exact argMaxSqBelow_spec (derivWalsh n f h) (2 ^ n - 1) gam (by omega)

/-- **SELECTOR-FREE UNCONDITIONAL COROLLARY (NON-VACUITY FOR ALL `n` AND ALL BOUNDED `f`)**:
    For every dimension `n : Nat` and every bounded `f : F_2^n → Int` (`|f| ≤ 1`),
    there constructively exists a frequency map `phi : F_2^n → F_2^n` satisfying
      `U3_f2 n f ^ 3 ≤ 2^(9*n) * E_add2D n (fun _ => true) phi`. -/
theorem s4_u3_exists_energy_lb_f2 (n : Nat) (f : Nat → Int)
    (hbd : ∀ x, x < 2 ^ n → f x * f x ≤ 1) :
    ∃ phi : Nat → Nat,
      (∀ h, h < 2 ^ n → phi h < 2 ^ n) ∧
      U3_f2 n f * U3_f2 n f * U3_f2 n f ≤ (2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) phi :=
  ⟨maxDerivWalshPhi n f,
   fun h _ => maxDerivWalshPhi_lt n f h,
   s4_u3_unconditional_energy_lb_f2 n f (maxDerivWalshPhi n f) hbd
     (fun h _ => maxDerivWalshPhi_lt n f h)
     (fun h gam _ hgam => maxDerivWalshPhi_max n f h gam hgam)⟩

/-- **EXACT CONSTANT-1 SHARPNESS ON `f ≡ 1`, `phi ≡ 0` FOR ALL `n : Nat`**:
    Confirms that `s4_u3_unconditional_energy_lb_f2` is tight with exact constant `1`
    in every dimension `n : Nat`. -/
theorem s4_u3_energy_lb_sharp_one (n : Nat) :
    U3_f2 n (fun _ => 1) = (2 ^ (4 * n) : Int) ∧
    E_add2D n (fun _ => true) (fun _ => 0) = (2 ^ (3 * n) : Int) ∧
    U3_f2 n (fun _ => 1) * U3_f2 n (fun _ => 1) * U3_f2 n (fun _ => 1) =
      (2 ^ (9 * n) : Int) * E_add2D n (fun _ => true) (fun _ => 0) := by
  let M := 2 ^ n
  have hMcast : (M : Int) = (2 ^ n : Int) := natCast_two_pow n
  have hU2 : ∀ h, U2_f2 n (derivF2 n (fun _ => 1) h) = (2 ^ (3 * n) : Int) := by
    intro h
    unfold U2_f2 derivF2
    have hconst : ∀ h', h' < M →
        (intFinSum (fun _ => (1 : Int) * 1 * ((1 : Int) * 1)) M) *
        (intFinSum (fun _ => (1 : Int) * 1 * ((1 : Int) * 1)) M) = (2 ^ (2 * n) : Int) := by
      intro _ _
      simp only [Int.mul_one, intFinSum_const, hMcast]
      rw [← Int.pow_add]
      congr 1
      omega
    rw [intFinSum_congr M hconst, intFinSum_const, hMcast, ← Int.pow_add]
    congr 1
    omega
  have hU3 : U3_f2 n (fun _ => 1) = (2 ^ (4 * n) : Int) := by
    unfold U3_f2
    rw [intFinSum_congr M (fun h _ => hU2 h), intFinSum_const, hMcast, ← Int.pow_add]
    congr 1
    omega
  have hE : E_add2D n (fun _ => true) (fun _ => 0) = (2 ^ (3 * n) : Int) := by
    unfold E_add2D
    have h0lt : 0 < M := Nat.pow_pos (by omega : 0 < 2)
    have ha_sum : ∀ a, a < M →
        intFinSum (fun b =>
          let r := intFinSum (fun h1 => intFinSum (fun h2 =>
            if true && true && decide (f2Add n h1 h2 = a) && decide (f2Add n 0 0 = b) then (1 : Int) else 0) M) M
          r * r) M = (2 ^ (2 * n) : Int) := by
      intro a ha
      have hb_term : ∀ b, b < M →
          (let r := intFinSum (fun h1 => intFinSum (fun h2 =>
            if true && true && decide (f2Add n h1 h2 = a) && decide (f2Add n 0 0 = b) then (1 : Int) else 0) M) M
           r * r) = if b = 0 then (2 ^ (2 * n) : Int) else 0 := by
        intro b _
        dsimp only
        rw [f2Add_self n 0]
        by_cases hb0 : b = 0
        · rw [hb0]
          have hr : intFinSum (fun h1 => intFinSum (fun h2 =>
              if true && true && decide (f2Add n h1 h2 = a) && decide (0 = 0) then (1 : Int) else 0) M) M =
              (2 ^ n : Int) := by
            have hh1 : ∀ h1, h1 < M →
                intFinSum (fun h2 =>
                  if true && true && decide (f2Add n h1 h2 = a) && decide (0 = 0) then (1 : Int) else 0) M = 1 := by
              intro h1 _
              let h20 := f2Add n h1 a
              have hh20 : h20 < M := f2Add_lt n h1 a
              have hh2 : ∀ h2, h2 < M →
                  (if true && true && decide (f2Add n h1 h2 = a) && decide (0 = 0) then (1 : Int) else 0) =
                  if h2 = h20 then (1 : Int) else 0 := by
                intro h2 hh2lt
                have hiff : f2Add n h1 h2 = a ↔ h2 = h20 := by
                  constructor
                  · intro heq
                    have hstep : f2Add n h1 (f2Add n h1 h2) = h20 := by
                      change f2Add n h1 (f2Add n h1 h2) = f2Add n h1 a
                      rw [heq]
                    rw [← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n h2 hh2lt] at hstep
                    exact hstep
                  · intro heq
                    rw [heq]
                    change f2Add n h1 (f2Add n h1 a) = a
                    rw [← f2Add_assoc, f2Add_self, f2Add_comm, f2Add_zero_right n a ha]
                by_cases heq : h2 = h20
                · have hfa : f2Add n h1 h2 = a := hiff.mpr heq
                  rw [hfa]
                  simp [heq]
                · have hfa : f2Add n h1 h2 ≠ a := fun h => heq (hiff.mp h)
                  simp [heq, hfa]
              rw [intFinSum_congr M hh2, intFinSum_indicator (fun _ => (1 : Int)) h20 M hh20]
            rw [intFinSum_congr M hh1, intFinSum_const, Int.mul_one, hMcast]
          rw [hr, ← Int.pow_add]
          simp only [ite_true]
          congr 1
          omega
        · have hne : (0 : Nat) ≠ b := fun h => hb0 h.symm
          have hr0 : intFinSum (fun h1 => intFinSum (fun h2 =>
              if true && true && decide (f2Add n h1 h2 = a) && decide (0 = b) then (1 : Int) else 0) M) M = 0 := by
            calc intFinSum (fun h1 => intFinSum (fun h2 =>
                    if true && true && decide (f2Add n h1 h2 = a) && decide (0 = b) then (1 : Int) else 0) M) M
                = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun h1 _ => by
                    calc intFinSum (fun h2 =>
                            if true && true && decide (f2Add n h1 h2 = a) && decide (0 = b) then (1 : Int) else 0) M
                        = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun h2 _ => by simp [hne])
                      _ = 0 := intFinSum_zero M)
              _ = 0 := intFinSum_zero M
          rw [hr0]
          simp [hb0]
      rw [intFinSum_congr M hb_term, intFinSum_indicator (fun _ => (2 ^ (2 * n) : Int)) 0 M h0lt]
    rw [intFinSum_congr M ha_sum, intFinSum_const, hMcast, ← Int.pow_add]
    congr 1
    omega
  refine ⟨hU3, hE, ?_⟩
  rw [hU3, hE, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
  congr 1
  omega

end Erdos142.S4PolyInverseU3F2
