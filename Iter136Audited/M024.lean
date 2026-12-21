set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M024: Exact Gowers `U^2`/`U^3` Generalized von Neumann Control for 3-AP and 4-AP on `F_5^n`

- **Original extract:** `F5_Gowers_U3_4AP_Bridge.lean` (Iteration 1–136 corpus, Module 24)
- **Namespace:** `Erdos142.F5Gowers4AP`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Honest Scope & Verification Boundary
- **Erdős Problem #142 remains OPEN.** This module does not prove any new asymptotic
  bound on `r_k(N)` or resolve Erdős #142.
- **What IS proved here (machine-checked in standalone Zero-Mathlib Lean 4.36.0):**
  1. Base-5 vector-space arithmetic on `F_5^n` (`f5Add`, `f5Neg`, `f5Scale2`, `f5Scale3`),
     including closure, abelian group laws (`comm`, `zero_right`, `assoc`), linearity of
     scalar dilations by `2` and `3`, and mutual inversion `3 * (2 * x) = x`, `2 * (3 * x) = x`.
  2. Finite signed-sum algebra (`intFinSum`), base-5 digit splitting, exact `F_5^n`
     translation and dilation (`×2`, `×3`) invariance, and exact 1D and 2D integer
     Cauchy–Schwarz inequalities (`intFinSum_cauchy_schwarz`, `intFinSum2_cauchy_schwarz`).
  3. Exact unnormalized integer Gowers `U^2` and `U^3` norms (`U2_f5`, `U3_f5`), 3-AP and
     4-AP multilinear counts (`T3_f5`, `T4_f5`), squared derivative expansions
     (`expand_pair_3ap_f5`, `expand_triple_4ap_f5`), and the derivative square-sum identity
     (`sum_deriv_sq_f5`).
  4. **3-AP Generalized von Neumann on `F_5^n` (`f5_gen_von_neumann_3ap`):** for every
     `n : Nat` and all `f0, f1, f2 : Nat → Int`,
     `(T3_f5 n f0 f1 f2)^4 <= (L2_f5 n f0)^2 * U2_f5 n f1 * U2_f5 n f2`.
  5. **4-AP Generalized von Neumann on `F_5^n` (`f5_gen_von_neumann_4ap`):** for every
     `n : Nat` and all `f0, f1, f2, f3 : Nat → Int`,
     `(T4_f5 n f0 f1 f2 f3)^8 <= (L2_f5 n f0)^4 * (L2_f5 n f1)^4 * U3_f5 n f2 * U3_f5 n f3`.
- **Audit findings:** Zero mathematical defects were found; all 32 original theorem
  statements are mathematically true, unconditional, and proved verbatim without weakening.
  Only Lean 4.36.0 proof-script incompatibilities (the `0`-case of `intFinSum_swap`,
  concrete mod-5 numeral reduction in `intFinSum_f5Add_eq`/`f5Scale2_eq`/`f5Scale3_eq`,
  `let`-binding matching before `omega` in `intFinSum_cauchy_schwarz`, one-line
  `have ... := by omega; ...` semicolon scoping in `intFinSum_flat_eq`, and explicit
  argument disambiguation `f5Scale2_eq_add_self n d` in `expand_pair_3ap_f5`) were repaired.
-/

namespace Erdos142.F5Gowers4AP

/-! ### Part 1: Base-5 Vector Space `F_5^n` Group Laws & Scalar Dilations (2, 3) -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Scale2 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)

def f5Scale3 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (3 * (x % 5)) % 5 + 5 * f5Scale3 n (x / 5)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add, Nat.pow_succ]
    have ih := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Scale2_lt : ∀ n x, f5Scale2 n x < 5 ^ n
  | 0, _ => by simp [f5Scale2]
  | n + 1, x => by
    simp only [f5Scale2, Nat.pow_succ]
    have ih := f5Scale2_lt n (x / 5)
    omega

theorem f5Scale3_lt : ∀ n x, f5Scale3 n x < 5 ^ n
  | 0, _ => by simp [f5Scale3]
  | n + 1, x => by
    simp only [f5Scale3, Nat.pow_succ]
    have ih := f5Scale3_lt n (x / 5)
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f5Add, hx]
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f5Add_zero_right n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by omega
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by omega
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    omega

theorem f5Scale2_eq_add_self : ∀ n x, f5Scale2 n x = f5Add n x x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale2, f5Add]
    rw [f5Scale2_eq_add_self n (x / 5)]
    omega

theorem f5Scale3_eq_add_scale2 : ∀ n x, f5Scale3 n x = f5Add n (f5Scale2 n x) x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale3, f5Scale2, f5Add]
    have hm : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) % 5 = (2 * (x % 5)) % 5 := by omega
    have hd : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) / 5 = f5Scale2 n (x / 5) := by omega
    rw [hm, hd, ← f5Scale3_eq_add_scale2 n (x / 5)]
    omega

theorem f5Scale2_add : ∀ n x y, f5Scale2 n (f5Add n x y) = f5Add n (f5Scale2 n x) (f5Scale2 n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Scale2, f5Add]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm1 : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) % 5 = (2 * (x % 5)) % 5 := by omega
    have hd1 : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) / 5 = f5Scale2 n (x / 5) := by omega
    have hm2 : ((2 * (y % 5)) % 5 + 5 * f5Scale2 n (y / 5)) % 5 = (2 * (y % 5)) % 5 := by omega
    have hd2 : ((2 * (y % 5)) % 5 + 5 * f5Scale2 n (y / 5)) / 5 = f5Scale2 n (y / 5) := by omega
    rw [hm, hd, hm1, hd1, hm2, hd2, f5Scale2_add n (x / 5) (y / 5)]
    omega

theorem f5Scale3_add : ∀ n x y, f5Scale3 n (f5Add n x y) = f5Add n (f5Scale3 n x) (f5Scale3 n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Scale3, f5Add]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm1 : ((3 * (x % 5)) % 5 + 5 * f5Scale3 n (x / 5)) % 5 = (3 * (x % 5)) % 5 := by omega
    have hd1 : ((3 * (x % 5)) % 5 + 5 * f5Scale3 n (x / 5)) / 5 = f5Scale3 n (x / 5) := by omega
    have hm2 : ((3 * (y % 5)) % 5 + 5 * f5Scale3 n (y / 5)) % 5 = (3 * (y % 5)) % 5 := by omega
    have hd2 : ((3 * (y % 5)) % 5 + 5 * f5Scale3 n (y / 5)) / 5 = f5Scale3 n (y / 5) := by omega
    rw [hm, hd, hm1, hd1, hm2, hd2, f5Scale3_add n (x / 5) (y / 5)]
    omega

theorem f5Scale3_scale2 : ∀ n x, x < 5 ^ n → f5Scale3 n (f5Scale2 n x) = x
  | 0, x, hx => by simp at hx; simp [f5Scale3, hx]
  | n + 1, x, hx => by
    simp only [f5Scale3, f5Scale2]
    have hm : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) % 5 = (2 * (x % 5)) % 5 := by omega
    have hd : ((2 * (x % 5)) % 5 + 5 * f5Scale2 n (x / 5)) / 5 = f5Scale2 n (x / 5) := by omega
    rw [hm, hd, f5Scale3_scale2 n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f5Scale2_scale3 : ∀ n x, x < 5 ^ n → f5Scale2 n (f5Scale3 n x) = x
  | 0, x, hx => by simp at hx; simp [f5Scale2, hx]
  | n + 1, x, hx => by
    simp only [f5Scale2, f5Scale3]
    have hm : ((3 * (x % 5)) % 5 + 5 * f5Scale3 n (x / 5)) % 5 = (3 * (x % 5)) % 5 := by omega
    have hd : ((3 * (x % 5)) % 5 + 5 * f5Scale3 n (x / 5)) / 5 = f5Scale3 n (x / 5) := by omega
    rw [hm, hd, f5Scale2_scale3 n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

/-! ### Part 2: Signed Finite Sums, Base-5 Translation/Dilation Invariance & 1D/2D Cauchy-Schwarz -/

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

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_base5_split f m]
    simp only [intFinSum]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    omega

theorem intFinSum_f5Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f5Add n x t)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f, t => by simp [intFinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
        intFinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n → f (f5Add (n + 1) (r + 5 * q) t) = f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
        intro q _
        simp only [f5Add]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Add_eq n (fun q => f ((r + t % 5) % 5 + 5 * q)) (t / 5)
    rw [intFinSum_congr 5 hin]
    let G : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    change intFinSum (fun r => G ((r + t % 5) % 5)) 5 = intFinSum G 5
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    match ht with
    | Or.inl h0 =>
      rw [h0]
      simp only [intFinSum]
    | Or.inr (Or.inl h1) =>
      rw [h1]
      simp only [intFinSum]
      change 0 + G 1 + G 2 + G 3 + G 4 + G 0 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
      omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      rw [h2]
      simp only [intFinSum]
      change 0 + G 2 + G 3 + G 4 + G 0 + G 1 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
      omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      rw [h3]
      simp only [intFinSum]
      change 0 + G 3 + G 4 + G 0 + G 1 + G 2 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      rw [h4]
      simp only [intFinSum]
      change 0 + G 4 + G 0 + G 1 + G 2 + G 3 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
      omega

theorem intFinSum_f5Scale2_eq :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f5Scale2 n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f => by simp [intFinSum, f5Scale2]
  | n + 1, f => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Scale2 (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((2 * r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n → f (f5Scale2 (n + 1) (r + 5 * q)) = f ((2 * r) % 5 + 5 * f5Scale2 n q) := by
        intro q _
        simp only [f5Scale2]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Scale2_eq n (fun q => f ((2 * r) % 5 + 5 * q))
    rw [intFinSum_congr 5 hin]
    let G : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    change intFinSum (fun r => G ((2 * r) % 5)) 5 = intFinSum G 5
    simp only [intFinSum]
    change 0 + G 0 + G 2 + G 4 + G 1 + G 3 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
    omega

theorem intFinSum_f5Scale3_eq :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f5Scale3 n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f => by simp [intFinSum, f5Scale3]
  | n + 1, f => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Scale3 (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((3 * r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n → f (f5Scale3 (n + 1) (r + 5 * q)) = f ((3 * r) % 5 + 5 * f5Scale3 n q) := by
        intro q _
        simp only [f5Scale3]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Scale3_eq n (fun q => f ((3 * r) % 5 + 5 * q))
    rw [intFinSum_congr 5 hin]
    let G : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    change intFinSum (fun r => G ((3 * r) % 5)) 5 = intFinSum G 5
    simp only [intFinSum]
    change 0 + G 0 + G 3 + G 1 + G 4 + G 2 = 0 + G 0 + G 1 + G 2 + G 3 + G 4
    omega

theorem lagrange_step (a b : Nat → Int) (an bn : Int) :
    ∀ k, 2 * an * bn * intFinSum (fun i => a i * b i) k <=
         (an * an) * intFinSum (fun i => b i * b i) k +
         (bn * bn) * intFinSum (fun i => a i * a i) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have ih := lagrange_step a b an bn k
    simp only [intFinSum]
    have hsq : 0 <= (an * b k - bn * a k) * (an * b k - bn * a k) := int_sq_nonneg _
    have hid : (an * an) * (b k * b k) + (bn * bn) * (a k * a k) - 2 * an * bn * (a k * b k) =
               (an * b k - bn * a k) * (an * b k - bn * a k) := by grind
    have hl : 2 * an * bn * (intFinSum (fun i => a i * b i) k + a k * b k) =
              2 * an * bn * intFinSum (fun i => a i * b i) k + 2 * an * bn * (a k * b k) := by grind
    have hr1 : (an * an) * (intFinSum (fun i => b i * b i) k + b k * b k) =
               (an * an) * intFinSum (fun i => b i * b i) k + (an * an) * (b k * b k) := by grind
    have hr2 : (bn * bn) * (intFinSum (fun i => a i * a i) k + a k * a k) =
               (bn * bn) * intFinSum (fun i => a i * a i) k + (bn * bn) * (a k * a k) := by grind
    omega

theorem intFinSum_cauchy_schwarz (a b : Nat → Int) :
    ∀ k, intFinSum (fun i => a i * b i) k * intFinSum (fun i => a i * b i) k <=
         intFinSum (fun i => a i * a i) k * intFinSum (fun i => b i * b i) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have ih := intFinSum_cauchy_schwarz a b k
    have hlag := lagrange_step a b (a k) (b k) k
    simp only [intFinSum]
    let S := intFinSum (fun i => a i * b i) k
    let A := intFinSum (fun i => a i * a i) k
    let B := intFinSum (fun i => b i * b i) k
    have hl : (S + a k * b k) * (S + a k * b k) = S * S + 2 * a k * b k * S + (a k * a k) * (b k * b k) := by grind
    have hr : (A + a k * a k) * (B + b k * b k) = A * B + (a k * a k) * B + (b k * b k) * A + (a k * a k) * (b k * b k) := by grind
    change (S + a k * b k) * (S + a k * b k) <= (A + a k * a k) * (B + b k * b k)
    change S * S <= A * B at ih
    change 2 * a k * b k * S <= (a k * a k) * B + (b k * b k) * A at hlag
    rw [hl, hr]
    omega

theorem intFinSum_flat_eq (F : Nat → Nat → Int) (k : Nat) (hk : 0 < k) :
    ∀ m, intFinSum (fun idx => F (idx / k) (idx % k)) (m * k) =
         intFinSum (fun i => intFinSum (fun j => F i j) k) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    rw [Nat.succ_mul]
    have hsp : ∀ a b (g : Nat → Int), intFinSum g (a + b) = intFinSum g a + intFinSum (fun j => g (a + j)) b := by
      intro a b g
      induction b with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : a + (r + 1) = (a + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr]
        omega
    rw [hsp (m * k) k, intFinSum_flat_eq F k hk m]
    simp only [intFinSum]
    have hrow : intFinSum (fun j => F ((m * k + j) / k) ((m * k + j) % k)) k = intFinSum (fun j => F m j) k := by
      apply intFinSum_congr k
      intro j hj
      rw [Nat.add_comm, Nat.add_mul_div_right j m hk, Nat.div_eq_of_lt hj, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hrow]

theorem intFinSum2_cauchy_schwarz (A B : Nat → Nat → Int) (m k : Nat) (hk : 0 < k) :
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) k) m) <=
    intFinSum (fun i => intFinSum (fun j => A i j * A i j) k) m *
    intFinSum (fun i => intFinSum (fun j => B i j * B i j) k) m := by
  rw [← intFinSum_flat_eq (fun i j => A i j * B i j) k hk m,
      ← intFinSum_flat_eq (fun i j => A i j * A i j) k hk m,
      ← intFinSum_flat_eq (fun i j => B i j * B i j) k hk m]
  exact intFinSum_cauchy_schwarz (fun idx => A (idx / k) (idx % k)) (fun idx => B (idx / k) (idx % k)) (m * k)

/-! ### Part 3: Gowers `U^2`, `U^3` Norms & Exact Sharp 3-AP / 4-AP Control on `F_5^n` -/

def L2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) (5 ^ n)

def f5Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int :=
  f x * f (f5Add n x h)

def f5Corr (n : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun x => f5Deriv n f h x) (5 ^ n)

def U2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => f5Corr n f h * f5Corr n f h) (5 ^ n)

def U3_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h1 => U2_f5 n (f5Deriv n f h1)) (5 ^ n)

def T3_f5 (n : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d))) (5 ^ n)) (5 ^ n)

def T4_f5 (n : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n)) (5 ^ n)

theorem expand_pair_3ap_f5 (n : Nat) (g1 g2 : Nat → Int) :
    intFinSum (fun x =>
      intFinSum (fun d => g1 (f5Add n x d) * g2 (f5Add n x (f5Scale2 n d))) (5 ^ n) *
      intFinSum (fun d => g1 (f5Add n x d) * g2 (f5Add n x (f5Scale2 n d))) (5 ^ n)) (5 ^ n) =
    intFinSum (fun h => f5Corr n g1 h * f5Corr n g2 (f5Scale2 n h)) (5 ^ n) := by
  have hexp : ∀ x, x < 5 ^ n →
      intFinSum (fun d => g1 (f5Add n x d) * g2 (f5Add n x (f5Scale2 n d))) (5 ^ n) *
      intFinSum (fun d => g1 (f5Add n x d) * g2 (f5Add n x (f5Scale2 n d))) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun d =>
        f5Deriv n g1 h (f5Add n x d) * f5Deriv n g2 (f5Scale2 n h) (f5Add n x (f5Scale2 n d))) (5 ^ n)) (5 ^ n) := by
    intro x _
    rw [← intFinSum_mul_right]
    have hin : ∀ d, d < 5 ^ n →
        (g1 (f5Add n x d) * g2 (f5Add n x (f5Scale2 n d))) *
        intFinSum (fun d' => g1 (f5Add n x d') * g2 (f5Add n x (f5Scale2 n d'))) (5 ^ n) =
        intFinSum (fun h => f5Deriv n g1 h (f5Add n x d) * f5Deriv n g2 (f5Scale2 n h) (f5Add n x (f5Scale2 n d))) (5 ^ n) := by
      intro d _
      rw [← intFinSum_f5Add_eq n (fun d' => g1 (f5Add n x d') * g2 (f5Add n x (f5Scale2 n d'))) d, ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro h _
      unfold f5Deriv
      have hm1 : f5Add n x (f5Add n h d) = f5Add n (f5Add n x d) h := by
        rw [f5Add_comm n h d, f5Add_assoc]
      have hm2 : f5Add n x (f5Scale2 n (f5Add n h d)) = f5Add n (f5Add n x (f5Scale2 n d)) (f5Scale2 n h) := by
        rw [f5Scale2_add, f5Add_comm n (f5Scale2 n h), f5Add_assoc]
      rw [hm1, hm2]
      grind
    rw [intFinSum_congr (5 ^ n) hin, intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) hexp, intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro h _
  rw [intFinSum_swap]
  have hsh : ∀ d, d < 5 ^ n →
      intFinSum (fun x => f5Deriv n g1 h (f5Add n x d) * f5Deriv n g2 (f5Scale2 n h) (f5Add n x (f5Scale2 n d))) (5 ^ n) =
      intFinSum (fun y => f5Deriv n g1 h y * f5Deriv n g2 (f5Scale2 n h) (f5Add n y d)) (5 ^ n) := by
    intro d _
    have hc : ∀ x, x < 5 ^ n →
        f5Deriv n g1 h (f5Add n x d) * f5Deriv n g2 (f5Scale2 n h) (f5Add n x (f5Scale2 n d)) =
        f5Deriv n g1 h (f5Add n x d) * f5Deriv n g2 (f5Scale2 n h) (f5Add n (f5Add n x d) d) := by
      intro x _
      rw [f5Scale2_eq_add_self n d, f5Add_assoc]
    rw [intFinSum_congr (5 ^ n) hc]
    exact intFinSum_f5Add_eq n (fun y => f5Deriv n g1 h y * f5Deriv n g2 (f5Scale2 n h) (f5Add n y d)) d
  rw [intFinSum_congr (5 ^ n) hsh, intFinSum_swap]
  have hfac : ∀ y, y < 5 ^ n →
      intFinSum (fun d => f5Deriv n g1 h y * f5Deriv n g2 (f5Scale2 n h) (f5Add n y d)) (5 ^ n) =
      f5Deriv n g1 h y * f5Corr n g2 (f5Scale2 n h) := by
    intro y _
    rw [intFinSum_mul_left]
    have hc : (fun d => f5Deriv n g2 (f5Scale2 n h) (f5Add n y d)) =
              (fun d => f5Deriv n g2 (f5Scale2 n h) (f5Add n d y)) := by
      funext d
      rw [f5Add_comm]
    rw [hc, intFinSum_f5Add_eq n (f5Deriv n g2 (f5Scale2 n h)) y]
    rfl
  rw [intFinSum_congr (5 ^ n) hfac, intFinSum_mul_right]
  rfl

theorem expand_triple_4ap_f5 (n : Nat) (f1 f2 f3 : Nat → Int) :
    intFinSum (fun x =>
      intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n) *
      intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n)) (5 ^ n) =
    intFinSum (fun h1 => intFinSum (fun y =>
      f5Deriv n f1 h1 y *
      intFinSum (fun d => f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                          f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d))) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
  have hexp : ∀ x, x < 5 ^ n →
      intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n) *
      intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun d =>
        f5Deriv n f1 h1 (f5Add n x d) *
        f5Deriv n f2 (f5Scale2 n h1) (f5Add n x (f5Scale2 n d)) *
        f5Deriv n f3 (f5Scale3 n h1) (f5Add n x (f5Scale3 n d))) (5 ^ n)) (5 ^ n) := by
    intro x _
    rw [← intFinSum_mul_right]
    have hin : ∀ d, d < 5 ^ n →
        (f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) *
        intFinSum (fun d' => f1 (f5Add n x d') * f2 (f5Add n x (f5Scale2 n d')) * f3 (f5Add n x (f5Scale3 n d'))) (5 ^ n) =
        intFinSum (fun h1 =>
          f5Deriv n f1 h1 (f5Add n x d) *
          f5Deriv n f2 (f5Scale2 n h1) (f5Add n x (f5Scale2 n d)) *
          f5Deriv n f3 (f5Scale3 n h1) (f5Add n x (f5Scale3 n d))) (5 ^ n) := by
      intro d _
      rw [← intFinSum_f5Add_eq n (fun d' => f1 (f5Add n x d') * f2 (f5Add n x (f5Scale2 n d')) * f3 (f5Add n x (f5Scale3 n d'))) d,
          ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      unfold f5Deriv
      have hm1 : f5Add n x (f5Add n h1 d) = f5Add n (f5Add n x d) h1 := by
        rw [f5Add_comm n h1 d, f5Add_assoc]
      have hm2 : f5Add n x (f5Scale2 n (f5Add n h1 d)) = f5Add n (f5Add n x (f5Scale2 n d)) (f5Scale2 n h1) := by
        rw [f5Scale2_add, f5Add_comm n (f5Scale2 n h1), f5Add_assoc]
      have hm3 : f5Add n x (f5Scale3 n (f5Add n h1 d)) = f5Add n (f5Add n x (f5Scale3 n d)) (f5Scale3 n h1) := by
        rw [f5Scale3_add, f5Add_comm n (f5Scale3 n h1), f5Add_assoc]
      rw [hm1, hm2, hm3]
      grind
    rw [intFinSum_congr (5 ^ n) hin, intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) hexp, intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro h1 _
  rw [intFinSum_swap]
  have hsh : ∀ d, d < 5 ^ n →
      intFinSum (fun x => f5Deriv n f1 h1 (f5Add n x d) *
                          f5Deriv n f2 (f5Scale2 n h1) (f5Add n x (f5Scale2 n d)) *
                          f5Deriv n f3 (f5Scale3 n h1) (f5Add n x (f5Scale3 n d))) (5 ^ n) =
      intFinSum (fun y => f5Deriv n f1 h1 y *
                          (f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                           f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d)))) (5 ^ n) := by
    intro d _
    have hc : ∀ x, x < 5 ^ n →
        f5Deriv n f1 h1 (f5Add n x d) * f5Deriv n f2 (f5Scale2 n h1) (f5Add n x (f5Scale2 n d)) *
        f5Deriv n f3 (f5Scale3 n h1) (f5Add n x (f5Scale3 n d)) =
        f5Deriv n f1 h1 (f5Add n x d) *
        (f5Deriv n f2 (f5Scale2 n h1) (f5Add n (f5Add n x d) d) *
         f5Deriv n f3 (f5Scale3 n h1) (f5Add n (f5Add n x d) (f5Scale2 n d))) := by
      intro x _
      have hm2 : f5Add n x (f5Scale2 n d) = f5Add n (f5Add n x d) d := by
        rw [f5Scale2_eq_add_self, f5Add_assoc]
      have hm3 : f5Add n x (f5Scale3 n d) = f5Add n (f5Add n x d) (f5Scale2 n d) := by
        rw [f5Scale3_eq_add_scale2, f5Add_comm n (f5Scale2 n d) d, f5Add_assoc]
      rw [hm2, hm3]
      grind
    rw [intFinSum_congr (5 ^ n) hc]
    exact intFinSum_f5Add_eq n
      (fun y => f5Deriv n f1 h1 y * (f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) * f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d)))) d
  rw [intFinSum_congr (5 ^ n) hsh, intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro y _
  rw [intFinSum_mul_left]

theorem sum_deriv_sq_f5 (n : Nat) (f : Nat → Int) :
    intFinSum (fun h1 => intFinSum (fun y => f5Deriv n f h1 y * f5Deriv n f h1 y) (5 ^ n)) (5 ^ n) =
      L2_f5 n f * L2_f5 n f := by
  rw [intFinSum_swap]
  have hin : ∀ y, y < 5 ^ n →
      intFinSum (fun h1 => f5Deriv n f h1 y * f5Deriv n f h1 y) (5 ^ n) = (f y * f y) * L2_f5 n f := by
    intro y _
    have hc : ∀ h1, h1 < 5 ^ n → f5Deriv n f h1 y * f5Deriv n f h1 y = (f y * f y) * (f (f5Add n h1 y) * f (f5Add n h1 y)) := by
      intro h1 _
      unfold f5Deriv
      rw [f5Add_comm n y h1]
      grind
    rw [intFinSum_congr (5 ^ n) hc, intFinSum_mul_left, intFinSum_f5Add_eq n (fun z => f z * f z) y]
    rfl
  rw [intFinSum_congr (5 ^ n) hin, intFinSum_mul_right]
  rfl

/-- **THEOREM 1 (EXACT SHARP 3-AP GENERALIZED VON NEUMANN ON `F_5^n`)**:
    `(T3_f5 n f0 f1 f2)^4 <= (L2_f5 n f0)^2 * U2_f5 n f1 * U2_f5 n f2`. -/
theorem f5_gen_von_neumann_3ap (n : Nat) (f0 f1 f2 : Nat → Int) :
    let t := T3_f5 n f0 f1 f2
    (t * t) * (t * t) <= (L2_f5 n f0 * L2_f5 n f0) * U2_f5 n f1 * U2_f5 n f2 := by
  dsimp only
  have hstep1 : T3_f5 n f0 f1 f2 * T3_f5 n f0 f1 f2 <=
      L2_f5 n f0 * intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n) := by
    have hrew : T3_f5 n f0 f1 f2 =
        intFinSum (fun x => f0 x * intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d))) (5 ^ n)) (5 ^ n) := by
      unfold T3_f5
      apply intFinSum_congr (5 ^ n)
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d _
      grind
    rw [hrew, ← expand_pair_3ap_f5 n f1 f2]
    exact intFinSum_cauchy_schwarz f0 (fun x => intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d))) (5 ^ n)) (5 ^ n)
  have hstep2 :
      (intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n)) *
      (intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n)) <=
      U2_f5 n f1 * U2_f5 n f2 := by
    have hcs := intFinSum_cauchy_schwarz (f5Corr n f1) (fun h => f5Corr n f2 (f5Scale2 n h)) (5 ^ n)
    rw [intFinSum_f5Scale2_eq n (fun h => f5Corr n f2 h * f5Corr n f2 h)] at hcs
    exact hcs
  have hnn : 0 <= T3_f5 n f0 f1 f2 * T3_f5 n f0 f1 f2 := int_sq_nonneg _
  have hsq1 := Int.mul_le_mul hstep1 hstep1 hnn (Int.le_trans hnn hstep1)
  have hre : (L2_f5 n f0 * intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n)) *
             (L2_f5 n f0 * intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n)) =
             (L2_f5 n f0 * L2_f5 n f0) *
             (intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n) *
              intFinSum (fun h => f5Corr n f1 h * f5Corr n f2 (f5Scale2 n h)) (5 ^ n)) := by grind
  rw [hre] at hsq1
  have hm2 := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg (L2_f5 n f0))
  have hassoc : (L2_f5 n f0 * L2_f5 n f0) * (U2_f5 n f1 * U2_f5 n f2) =
                (L2_f5 n f0 * L2_f5 n f0) * U2_f5 n f1 * U2_f5 n f2 := by grind
  rw [← hassoc]
  exact Int.le_trans hsq1 hm2

/-- **MAIN M03 THEOREM (EXACT SHARP 4-AP GENERALIZED VON NEUMANN ON `F_5^n` — `U^3` CONTROL)**:
    For EVERY dimension `n : Nat` and EVERY signed functions `f0, f1, f2, f3 : Nat → Int`:
      `(T4_f5 n f0 f1 f2 f3)^8 <= (L2_f5 n f0)^4 * (L2_f5 n f1)^4 * U3_f5 n f2 * U3_f5 n f3`! -/
theorem f5_gen_von_neumann_4ap (n : Nat) (f0 f1 f2 f3 : Nat → Int) :
    let t  := T4_f5 n f0 f1 f2 f3
    let t4 := (t * t) * (t * t)
    let a4 := (L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0)
    let b4 := (L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1)
    t4 * t4 <= a4 * b4 * U3_f5 n f2 * U3_f5 n f3 := by
  dsimp only
  have h5pos : 0 < 5 ^ n := Nat.pow_pos (by omega)
  let S1 := intFinSum (fun h1 => intFinSum (fun y =>
              f5Deriv n f1 h1 y *
              intFinSum (fun d => f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                                  f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d))) (5 ^ n)) (5 ^ n)) (5 ^ n)
  let S2 := intFinSum (fun h1 => intFinSum (fun h2 =>
              f5Corr n (f5Deriv n f2 (f5Scale2 n h1)) h2 *
              f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2)) (5 ^ n)) (5 ^ n)
  have hstep1 : T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3 <= L2_f5 n f0 * S1 := by
    have hrew : T4_f5 n f0 f1 f2 f3 =
        intFinSum (fun x => f0 x * intFinSum (fun d =>
          f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n)) (5 ^ n) := by
      unfold T4_f5
      apply intFinSum_congr (5 ^ n)
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d _
      grind
    rw [hrew]
    have hcs := intFinSum_cauchy_schwarz f0 (fun x => intFinSum (fun d =>
      f1 (f5Add n x d) * f2 (f5Add n x (f5Scale2 n d)) * f3 (f5Add n x (f5Scale3 n d))) (5 ^ n)) (5 ^ n)
    rw [expand_triple_4ap_f5 n f1 f2 f3] at hcs
    exact hcs
  have hstep2 : S1 * S1 <= (L2_f5 n f1 * L2_f5 n f1) * S2 := by
    have hcs := intFinSum2_cauchy_schwarz
      (fun h1 y => f5Deriv n f1 h1 y)
      (fun h1 y => intFinSum (fun d => f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                                       f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d))) (5 ^ n))
      (5 ^ n) (5 ^ n) h5pos
    rw [sum_deriv_sq_f5 n f1] at hcs
    have hr : intFinSum (fun h1 => intFinSum (fun y =>
        intFinSum (fun d => f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                            f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d))) (5 ^ n) *
        intFinSum (fun d => f5Deriv n f2 (f5Scale2 n h1) (f5Add n y d) *
                            f5Deriv n f3 (f5Scale3 n h1) (f5Add n y (f5Scale2 n d))) (5 ^ n)) (5 ^ n)) (5 ^ n) = S2 := by
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      exact expand_pair_3ap_f5 n (f5Deriv n f2 (f5Scale2 n h1)) (f5Deriv n f3 (f5Scale3 n h1))
    rw [hr] at hcs
    exact hcs
  have hstep3 : S2 * S2 <= U3_f5 n f2 * U3_f5 n f3 := by
    have hcs := intFinSum2_cauchy_schwarz
      (fun h1 h2 => f5Corr n (f5Deriv n f2 (f5Scale2 n h1)) h2)
      (fun h1 h2 => f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2))
      (5 ^ n) (5 ^ n) h5pos
    have hu2 : intFinSum (fun h1 => intFinSum (fun h2 =>
        f5Corr n (f5Deriv n f2 (f5Scale2 n h1)) h2 * f5Corr n (f5Deriv n f2 (f5Scale2 n h1)) h2) (5 ^ n)) (5 ^ n) = U3_f5 n f2 :=
      intFinSum_f5Scale2_eq n (fun h1 => U2_f5 n (f5Deriv n f2 h1))
    have hu3 : intFinSum (fun h1 => intFinSum (fun h2 =>
        f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2) *
        f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2)) (5 ^ n)) (5 ^ n) = U3_f5 n f3 := by
      have hin : ∀ h1, h1 < 5 ^ n →
          intFinSum (fun h2 => f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2) *
                               f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) (f5Scale2 n h2)) (5 ^ n) =
          U2_f5 n (f5Deriv n f3 (f5Scale3 n h1)) :=
        fun h1 _ => intFinSum_f5Scale2_eq n (fun h2 => f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) h2 *
                                                        f5Corr n (f5Deriv n f3 (f5Scale3 n h1)) h2)
      rw [intFinSum_congr (5 ^ n) hin]
      exact intFinSum_f5Scale3_eq n (fun h1 => U2_f5 n (f5Deriv n f3 h1))
    rw [hu2, hu3] at hcs
    exact hcs
  have hnn0 : 0 <= T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3 := int_sq_nonneg _
  have h1sq : (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) <=
      (L2_f5 n f0 * L2_f5 n f0) * (S1 * S1) := by
    have hm := Int.mul_le_mul hstep1 hstep1 hnn0 (Int.le_trans hnn0 hstep1)
    have hr : (L2_f5 n f0 * S1) * (L2_f5 n f0 * S1) = (L2_f5 n f0 * L2_f5 n f0) * (S1 * S1) := by grind
    rw [hr] at hm
    exact hm
  have h12 : (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) <=
      ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1)) * S2 := by
    have hm := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg (L2_f5 n f0))
    have hr : (L2_f5 n f0 * L2_f5 n f0) * ((L2_f5 n f1 * L2_f5 n f1) * S2) =
              ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1)) * S2 := by grind
    rw [hr] at hm
    exact Int.le_trans h1sq hm
  have hnn4 : 0 <= (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) := int_sq_nonneg _
  have h12sq := Int.mul_le_mul h12 h12 hnn4 (Int.le_trans hnn4 h12)
  have hre2 :
      (((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1)) * S2) *
      (((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1)) * S2) =
      (((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0)) *
       ((L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1))) * (S2 * S2) := by grind
  rw [hre2] at h12sq
  have hnn_ab : 0 <= ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0)) *
                     ((L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1)) :=
    Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have hfin := Int.mul_le_mul_of_nonneg_left hstep3 hnn_ab
  have hassoc :
      (((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0)) *
       ((L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1))) * (U3_f5 n f2 * U3_f5 n f3) =
      ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0)) *
      ((L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1)) * U3_f5 n f2 * U3_f5 n f3 := by grind
  rw [← hassoc]
  exact Int.le_trans h12sq hfin

end Erdos142.F5Gowers4AP
