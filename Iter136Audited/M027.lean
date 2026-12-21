set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M027 — Exact `F_5^n` Fourier Analysis, `U^2` Inverse Theorem & Large-Spectrum Bound over `Z[ζ_5]`

- **Original atlas filename:** `F5_Zeta5_U2_InverseCore.lean`
- **Namespace:** `Erdos142.F5Zeta5U2Inverse`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to proof-engineering and API/syntax issues (a redundant
`refine` after `simp [conj]` in `galoisNorm_mul_conj_eq_sq`, single-line `;`
tactics parsed inside `by omega`, `c5FinSum_swap` base case, nonlinear mod-5
arithmetic in `f5Dot_add_right` and `f5Dot_neg_right`, over-broad `simp` in
`f5_parseval_galoisNorm`, and Lean 4.36.0's `Int.ofNat_pos` rename). No
mathematical defects were found in any of the 61 original theorem statements.
All 61 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by a general nonvacuity theorem
(`nonvacuity_f5_u2_inverse`) confirming that the hypotheses of
`f5_u2_inverse_exists` are jointly satisfiable for every dimension `n : Nat`.

**Exact formal boundary:** This module machine-checks exact finite harmonic
analysis on `F_5^n` encoded over the 5th cyclotomic integer ring `Z[ζ_5]` via
the Galois-averaged squared modulus `galoisNorm u = |u(ζ_5)|^2 + |u(ζ_5^2)|^2`:
(1) ring, conjugation, and Galois-2 norm identities including
`galoisNorm u ^ 2 - galoisNorm (u ^ 2) = galoisNorm (u * σ_2(u)) >= 0`;
(2) `F_5^n` character orthogonality, Fourier inversion, Plancherel, Parseval,
and autocorrelation Fourier transform `hat(Corr(f)) = hat(f) * conj(hat(f))`;
(3) the exact `U^2`-to-Fourier `ℓ^4` Galois-norm identity, the exact `U^2`
inverse theorem `M <= galoisNorm (hat5Int n f γ) * L2_f5 n f`, and the
Bogolyubov-Chang Parseval large-spectrum bound
`specCard5 n A eta * eta <= 2 * 5^n * |A|`. These are classical finite Fourier
analysis results reformulated algebraically over `Z[ζ_5]`; higher-order
Gowers `U^k` (`k >= 3`) inverse theory and asymptotic `r_k(N)` bounds are
outside this module's scope.
-/

namespace Erdos142.F5Zeta5U2Inverse

/-! ### Part 1: Exact 5th Cyclotomic Ring `Z[ζ_5]` & Galois-2 Norm Inequality -/

structure Cyc5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq

namespace Cyc5

def zero : Cyc5 := ⟨0, 0, 0, 0⟩
def one  : Cyc5 := ⟨1, 0, 0, 0⟩
def z1   : Cyc5 := ⟨0, 1, 0, 0⟩
def z2   : Cyc5 := ⟨0, 0, 1, 0⟩
def z3   : Cyc5 := ⟨0, 0, 0, 1⟩
def z4   : Cyc5 := ⟨-1, -1, -1, -1⟩
def ofInt (c : Int) : Cyc5 := ⟨c, 0, 0, 0⟩

def add (u v : Cyc5) : Cyc5 := ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3⟩

def mul (u v : Cyc5) : Cyc5 :=
  let c0 := u.a0 * v.a0
  let c1 := u.a0 * v.a1 + u.a1 * v.a0
  let c2 := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3 := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4 := u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1
  let c5 := u.a2 * v.a3 + u.a3 * v.a2
  let c6 := u.a3 * v.a3
  ⟨c0 + c5 - c4, c1 + c6 - c4, c2 - c4, c3 - c4⟩

def conj (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a1, -u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

/-- Galois automorphism `σ_2 : ζ ↦ ζ^2` on `Z[ζ_5]`. -/
def galois2 (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a2, u.a3 - u.a2, u.a1 - u.a2, -u.a2⟩

/-- Exact Galois-averaged squared modulus `|u(ζ)|^2 + |u(ζ^2)|^2 = 2*(u*conj u).a0 - (u*conj u).a2`. -/
def galoisNorm (u : Cyc5) : Int :=
  let p := mul u (conj u)
  2 * p.a0 - p.a2

theorem add_zero (u : Cyc5) : add u zero = u := by
  cases u
  simp [add, zero]

theorem zero_add (u : Cyc5) : add zero u = u := by
  cases u
  simp [add, zero]

theorem add_comm (u v : Cyc5) : add u v = add v u := by
  cases u
  cases v
  simp [add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_zero (u : Cyc5) : mul u zero = zero := by
  cases u
  simp [mul, zero]

theorem zero_mul (u : Cyc5) : mul zero u = zero := by
  cases u
  simp [mul, zero]

theorem mul_comm (u v : Cyc5) : mul u v = mul v u := by
  cases u
  cases v
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc5) : mul (mul u v) w = mul u (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc5) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc5) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc5) : conj (add u v) = add (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc5) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem galoisNorm_nonneg (u : Cyc5) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 =>
    unfold galoisNorm mul conj
    dsimp only
    have h1 := int_sq_nonneg (a0 - a1)
    have h2 := int_sq_nonneg (a0 - a2)
    have h3 := int_sq_nonneg (a0 - a3)
    have h4 := int_sq_nonneg (a1 - a2)
    have h5 := int_sq_nonneg (a1 - a3)
    have h6 := int_sq_nonneg (a2 - a3)
    have h7 := int_sq_nonneg a0
    have h8 := int_sq_nonneg a1
    have h9 := int_sq_nonneg a2
    have h10 := int_sq_nonneg a3
    have hid :
        2 * (2 * (a0 * (a0 - a1) + (a2 * (a2 - a1) + a3 * (a3 - a1)) -
                  (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1)) -
             (a0 * (a3 - a1) + a1 * -a1 + a2 * (a0 - a1) -
              (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1))) =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) +
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 := by grind
    omega

/-- Exact identity: `galoisNorm (mul u (conj u)) = galoisNorm (mul u u)`. -/
theorem galoisNorm_mul_conj_eq_sq (u : Cyc5) :
    galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul]
    have hcc : conj (conj u) = u := by
      cases u
      simp [conj]
    rw [hcc]
    rw [mul_comm (conj u) u, mul_assoc u (conj u), ← mul_assoc (conj u) u (conj u),
        mul_comm (conj u) u, mul_assoc u (conj u) (conj u), ← mul_assoc u u]
  rw [h1]

/-- Exact Galois-norm identity in `Z[ζ_5]`:
    `galoisNorm u * galoisNorm u - galoisNorm (mul u u) = galoisNorm (mul u (galois2 u))`. -/
theorem galoisNorm_sq_sub_sq_eq (u : Cyc5) :
    galoisNorm u * galoisNorm u - galoisNorm (mul u u) = galoisNorm (mul u (galois2 u)) := by
  cases u
  unfold galoisNorm mul conj galois2
  dsimp only
  grind

/-- Corollary: `galoisNorm (mul u u) <= galoisNorm u * galoisNorm u` for every `u : Cyc5`. -/
theorem galoisNorm_mul_self_le (u : Cyc5) :
    galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 := galoisNorm_sq_sub_sq_eq u
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => one
  | 1 => z1
  | 2 => z2
  | 3 => z3
  | _ => z4

theorem zetaPow_mod (r : Nat) : zetaPow (r % 5) = zetaPow r := by
  unfold zetaPow
  simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 5, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 5, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 5, Nat.mod_lt r2 (by omega)⟩
  dsimp only at hf
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 5, conj (zetaPow r.val) = zetaPow (5 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (4 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 5, Nat.mod_lt r (by omega)⟩
  dsimp only at h1
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (4 * r), ← zetaPow_mod (5 - r % 5)]
  have hm : (5 - r % 5) % 5 = (4 * r) % 5 := by omega
  rw [hm]

end Cyc5

/-! ### Part 2: `F_5^n` Finite Sums, Parseval & Exact Autocorrelation Transform -/

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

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

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem c5FinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_zero : ∀ k, c5FinSum (fun _ => Cyc5.zero) k = Cyc5.zero
  | 0 => rfl
  | k + 1 => by simp [c5FinSum, c5FinSum_zero k, Cyc5.add_zero]

theorem c5FinSum_add (f g : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.add (f i) (g i)) k = Cyc5.add (c5FinSum f k) (c5FinSum g k)
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_add f g k]
    cases c5FinSum f k
    cases c5FinSum g k
    cases f k
    cases g k
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul c (f i)) k = Cyc5.mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, Cyc5.mul_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_left c f k, Cyc5.mul_add]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul (f i) c) k = Cyc5.mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, Cyc5.zero_mul]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_right c f k, Cyc5.add_mul]

theorem c5FinSum_conj (f : Nat → Cyc5) :
    ∀ k, Cyc5.conj (c5FinSum f k) = c5FinSum (fun i => Cyc5.conj (f i)) k
  | 0 => by simp [c5FinSum, Cyc5.conj, Cyc5.zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [Cyc5.conj_add, c5FinSum_conj f k]

theorem c5FinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, c5FinSum (fun i => c5FinSum (fun j => F i j) k) m =
           c5FinSum (fun j => c5FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c5FinSum]
    rw [c5FinSum_zero]
  | m + 1, k => by
    simp only [c5FinSum]
    rw [c5FinSum_swap F m k,
        c5FinSum_add (fun j => c5FinSum (fun i => F i j) m) (fun j => F m j) k]

theorem c5FinSum_indicator (g : Nat → Cyc5) (x0 : Nat) :
    ∀ M, x0 < M → c5FinSum (fun y => if y = x0 then g y else Cyc5.zero) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [c5FinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : c5FinSum (fun y => if y = M then g y else Cyc5.zero) M = Cyc5.zero := by
        calc c5FinSum (fun y => if y = M then g y else Cyc5.zero) M
            = c5FinSum (fun _ => Cyc5.zero) M := c5FinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = Cyc5.zero := c5FinSum_zero M
      simp [hz, Cyc5.zero_add]
    · simp [heq, c5FinSum_indicator g x0 M (by omega), Cyc5.add_zero]

theorem c5FinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, c5FinSum f (5 * m) = c5FinSum (fun r => c5FinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    simp only [c5FinSum]
    rw [c5FinSum_base5_split f m]
    simp only [c5FinSum, Cyc5.zero_add]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    cases c5FinSum (fun q => f (0 + 5 * q)) m
    cases c5FinSum (fun q => f (1 + 5 * q)) m
    cases c5FinSum (fun q => f (2 + 5 * q)) m
    cases c5FinSum (fun q => f (3 + 5 * q)) m
    cases c5FinSum (fun q => f (4 + 5 * q)) m
    cases f (5 * m)
    cases f (5 * m + 1)
    cases f (5 * m + 2)
    cases f (5 * m + 3)
    cases f (5 * m + 4)
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 5) * (x % 5) + f5Dot n (a / 5) (x / 5)) % 5

def chi5 (n a x : Nat) : Cyc5 := Cyc5.zetaPow (f5Dot n a x)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add, Nat.pow_succ]
    have := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp at hx
    simp [f5Add, hx]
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

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Add_neg_self n (x / 5)]
    omega

theorem f5Add_sub_cancel (n z x : Nat) (hz : z < 5 ^ n) : f5Add n x (f5Sub n z x) = z := by
  unfold f5Sub
  rw [f5Add_comm n z (f5Neg n x), ← f5Add_assoc, f5Add_neg_self, f5Add_comm, f5Add_zero_right n z hz]

theorem f5Sub_eq_zero_iff (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    f5Sub n a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have h1 := f5Add_sub_cancel n a b ha
    rw [h0, f5Add_zero_right n b hb] at h1
    exact h1.symm
  · intro heq
    subst heq
    exact f5Add_neg_self n a

theorem f5Dot_comm : ∀ n a x, f5Dot n a x = f5Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Dot]
    rw [f5Dot_comm n (a / 5) (x / 5), Nat.mul_comm (a % 5) (x % 5)]

private theorem mod5_dot_add_aux (a x y d1 d2 : Nat) :
    (a * ((x + y) % 5) + (d1 + d2) % 5) % 5 =
      ((a * x + d1) % 5 + (a * y + d2) % 5) % 5 := by
  have h1 : (a * ((x + y) % 5)) % 5 = (a * (x + y)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a * ((x + y) % 5) + (d1 + d2) % 5) % 5 = (a * (x + y) + (d1 + d2)) % 5 := by
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
  have h3 : ((a * x + d1) % 5 + (a * y + d2) % 5) % 5 = ((a * x + d1) + (a * y + d2)) % 5 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h2, h3]
  have heq : a * (x + y) + (d1 + d2) = (a * x + d1) + (a * y + d2) := by
    rw [Nat.mul_add]
    omega
  rw [heq]

theorem f5Dot_add_right : ∀ n a x y, f5Dot n a (f5Add n x y) = (f5Dot n a x + f5Dot n a y) % 5
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f5Add, f5Dot]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    rw [hm, hd, f5Dot_add_right n (a / 5) (x / 5) (y / 5)]
    exact mod5_dot_add_aux (a % 5) (x % 5) (y % 5) (f5Dot n (a / 5) (x / 5)) (f5Dot n (a / 5) (y / 5))

private theorem mod5_dot_neg_aux (a x d : Nat) :
    (a * ((4 * x) % 5) + (4 * d) % 5) % 5 = (4 * ((a * x + d) % 5)) % 5 := by
  have h1 : (a * ((4 * x) % 5)) % 5 = (a * (4 * x)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a * ((4 * x) % 5) + (4 * d) % 5) % 5 = (a * (4 * x) + 4 * d) % 5 := by
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
  have h3 : (4 * ((a * x + d) % 5)) % 5 = (4 * (a * x + d)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2, h3]
  have heq : a * (4 * x) + 4 * d = 4 * (a * x + d) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  rw [heq]

theorem f5Dot_neg_right : ∀ n a x, f5Dot n a (f5Neg n x) = (4 * f5Dot n a x) % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Neg, f5Dot]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Dot_neg_right n (a / 5) (x / 5)]
    have hx4 : (5 - x % 5) % 5 = (4 * (x % 5)) % 5 := by omega
    rw [hx4]
    exact mod5_dot_neg_aux (a % 5) (x % 5) (f5Dot n (a / 5) (x / 5))

theorem chi5_comm (n a x : Nat) : chi5 n a x = chi5 n x a := by
  unfold chi5
  rw [f5Dot_comm]

theorem chi5_add_right (n a x y : Nat) :
    chi5 n a (f5Add n x y) = Cyc5.mul (chi5 n a x) (chi5 n a y) := by
  unfold chi5
  rw [f5Dot_add_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]

theorem chi5_conj (n a x : Nat) : Cyc5.conj (chi5 n a x) = chi5 n a (f5Neg n x) := by
  unfold chi5
  rw [f5Dot_neg_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_conj]

theorem chi5_sub_left (n a b x : Nat) :
    chi5 n (f5Sub n a b) x = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) := by
  rw [chi5_comm, chi5_comm n a x, chi5_comm n b x, f5Sub, chi5_add_right, chi5_conj]

theorem c5FinSum_f5Add_eq :
    ∀ n (f : Nat → Cyc5) (t : Nat), c5FinSum (fun x => f (f5Add n x t)) (5 ^ n) = c5FinSum f (5 ^ n)
  | 0, f, t => by simp [c5FinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, c5FinSum_base5_split, c5FinSum_base5_split]
    have hinner : ∀ r, r < 5 → c5FinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
                               c5FinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Add (n + 1) (r + 5 * q) t) = f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
        intro q _
        simp only [f5Add]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [c5FinSum_congr (5 ^ n) hc]
      exact c5FinSum_f5Add_eq n (fun q => f ((r + t % 5) % 5 + 5 * q)) (t / 5)
    rw [c5FinSum_congr 5 hinner]
    let S : Nat → Cyc5 := fun r => c5FinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change c5FinSum (fun r => S ((r + t % 5) % 5)) 5 = c5FinSum S 5
    match ht with
    | Or.inl h0 =>
      simp only [h0, Nat.add_zero]
      apply c5FinSum_congr 5
      intro r hr
      have hrm : r % 5 = r := by omega
      rw [hrm]
    | Or.inr (Or.inl h1) =>
      simp only [h1, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      simp only [h4, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem chi5_sum_single_1d :
    ∀ d : Fin 5, c5FinSum (fun r => Cyc5.zetaPow (d.val * r)) 5 =
      if d.val = 0 then Cyc5.ofInt 5 else Cyc5.zero := by
  decide

theorem chi5_sum_single :
    ∀ n c, c < 5 ^ n → c5FinSum (fun x => chi5 n c x) (5 ^ n) =
      if c = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c5FinSum, chi5, f5Dot, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.zero_add, Cyc5.one]
  | n + 1, c, hc => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, c5FinSum_base5_split]
    have hsplit : ∀ r, r < 5 →
        c5FinSum (fun q => chi5 (n + 1) c (r + 5 * q)) (5 ^ n) =
        Cyc5.mul (Cyc5.zetaPow ((c % 5) * r)) (c5FinSum (fun q => chi5 n (c / 5) q) (5 ^ n)) := by
      intro r hr
      rw [← c5FinSum_mul_left]
      apply c5FinSum_congr (5 ^ n)
      intro q _
      unfold chi5
      simp only [f5Dot]
      have hm : (r + 5 * q) % 5 = r := by omega
      have hd : (r + 5 * q) / 5 = q := by omega
      rw [hm, hd, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]
    rw [c5FinSum_congr 5 hsplit, c5FinSum_mul_right,
        chi5_sum_single n (c / 5) (by rw [Nat.pow_succ] at hc; omega)]
    have h1d := chi5_sum_single_1d ⟨c % 5, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 5 = 0
    · by_cases hcd : c / 5 = 0
      · have hc0 : c = 0 := by omega
        simp only [hc0, ite_true, Cyc5.ofInt, Cyc5.mul]
        have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc5.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc5.zero_mul]

theorem f5_orthogonality (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    c5FinSum (fun x => Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x))) (5 ^ n) =
      if a = b then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
  have hc : ∀ x, x < 5 ^ n →
      Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) = chi5 n (f5Sub n a b) x :=
    fun x _ => (chi5_sub_left n a b x).symm
  rw [c5FinSum_congr (5 ^ n) hc, chi5_sum_single n (f5Sub n a b) (f5Add_lt n _ _)]
  by_cases hab : a = b
  · have h0 := (f5Sub_eq_zero_iff n a b ha hb).mpr hab
    rw [h0]
    simp [hab]
  · have hnz : f5Sub n a b ≠ 0 := fun h0 => hab ((f5Sub_eq_zero_iff n a b ha hb).mp h0)
    simp [hab, hnz]

def hat5 (n : Nat) (f : Nat → Cyc5) (gam : Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.mul (f x) (chi5 n gam x)) (5 ^ n)

def hat5Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc5 :=
  hat5 n (fun x => Cyc5.ofInt (f x)) gam

theorem f5_inversion (n x : Nat) (f : Nat → Cyc5) (hx : x < 5 ^ n) :
    c5FinSum (fun gam => Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f x) := by
  unfold hat5
  have h1 : ∀ gam, gam < 5 ^ n →
      Cyc5.mul (c5FinSum (fun y => Cyc5.mul (f y) (chi5 n gam y)) (5 ^ n)) (Cyc5.conj (chi5 n gam x)) =
      c5FinSum (fun y => Cyc5.mul (f y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) := by
    intro gam _
    rw [← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro y _
    rw [chi5_comm n gam y, chi5_comm n gam x, Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ y, y < 5 ^ n →
      c5FinSum (fun gam => Cyc5.mul (f y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) =
      if y = x then Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f y) else Cyc5.zero := by
    intro y hy
    rw [c5FinSum_mul_left, f5_orthogonality n y x hy hx]
    split
    · exact Cyc5.mul_comm _ _
    · exact Cyc5.mul_zero _
  rw [c5FinSum_congr (5 ^ n) h2,
      c5FinSum_indicator (fun y => Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f y)) x (5 ^ n) hx]

theorem f5_plancherel (n : Nat) (f g : Nat → Cyc5) :
    c5FinSum (fun gam => Cyc5.mul (hat5 n f gam) (Cyc5.conj (hat5 n g gam))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (c5FinSum (fun x => Cyc5.mul (f x) (Cyc5.conj (g x))) (5 ^ n)) := by
  have h1 : ∀ gam, gam < 5 ^ n →
      Cyc5.mul (hat5 n f gam) (Cyc5.conj (hat5 n g gam)) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) := by
    intro gam _
    unfold hat5
    rw [c5FinSum_conj, ← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    rw [Cyc5.conj_mul, ← Cyc5.mul_assoc, Cyc5.mul_comm _ (Cyc5.conj (g x)), Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun gam => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.mul (f x) (Cyc5.conj (g x))) := by
    intro x hx
    rw [c5FinSum_mul_left, f5_inversion n x f hx, Cyc5.mul_comm (Cyc5.conj (g x)), Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_left]

def L2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) (5 ^ n)

def f5Corr (n : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun x => f x * f (f5Add n x h)) (5 ^ n)

def U2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => f5Corr n f h * f5Corr n f h) (5 ^ n)

theorem f5_parseval_galoisNorm (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) =
      2 * (5 ^ n : Int) * L2_f5 n f := by
  have hp := f5_plancherel n (fun x => Cyc5.ofInt (f x)) (fun x => Cyc5.ofInt (f x))
  have hlin : ∀ (F : Nat → Cyc5) k,
      2 * (c5FinSum F k).a0 - (c5FinSum F k).a2 = intFinSum (fun i => 2 * (F i).a0 - (F i).a2) k := by
    intro F k
    induction k with
    | zero => simp [c5FinSum, intFinSum, Cyc5.zero]
    | succ r ihr =>
      simp only [c5FinSum, intFinSum, Cyc5.add, ← ihr]
      omega
  have hl := hlin (fun gam => Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam))) (5 ^ n)
  have hrhs : c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (Cyc5.ofInt (f x)))) (5 ^ n) =
              Cyc5.ofInt (L2_f5 n f) := by
    unfold L2_f5
    have haux : ∀ k, c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (Cyc5.ofInt (f x)))) k =
                     Cyc5.ofInt (intFinSum (fun x => f x * f x) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c5FinSum, intFinSum]
        rw [ihr]
        simp [Cyc5.ofInt, Cyc5.mul, Cyc5.conj, Cyc5.add]
    exact haux (5 ^ n)
  have hsum_eq :
      c5FinSum (fun gam => Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (L2_f5 n f)) := by
    unfold hat5Int
    rw [hp, hrhs]
  rw [hsum_eq] at hl
  have hval :
      2 * (Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (L2_f5 n f))).a0 -
      (Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (L2_f5 n f))).a2 =
      2 * (5 ^ n : Int) * L2_f5 n f := by
    simp only [Cyc5.ofInt, Cyc5.mul]
    grind
  rw [hval] at hl
  exact hl.symm

/-- Exact autocorrelation Fourier transform:
    `hat5Int n (f5Corr n f) γ = hat5Int n f γ * conj (hat5Int n f γ)`. -/
theorem f5_corr_hat (n gam : Nat) (f : Nat → Int) :
    hat5Int n (f5Corr n f) gam = Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam)) := by
  have hcorr_c5 : ∀ h, Cyc5.ofInt (f5Corr n f h) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.ofInt (f (f5Add n x h)))) (5 ^ n) := by
    intro h
    unfold f5Corr
    have haux : ∀ k, Cyc5.ofInt (intFinSum (fun x => f x * f (f5Add n x h)) k) =
                     c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.ofInt (f (f5Add n x h)))) k := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [intFinSum, c5FinSum]
        rw [← ihr]
        simp [Cyc5.ofInt, Cyc5.mul, Cyc5.add]
    exact haux (5 ^ n)
  unfold hat5Int hat5
  have h1 : ∀ h, h < 5 ^ n →
      Cyc5.mul (Cyc5.ofInt (f5Corr n f h)) (chi5 n gam h) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
                                  (Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h)))) (5 ^ n) := by
    intro h hh
    rw [hcorr_c5 h, ← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    have hchi : Cyc5.mul (Cyc5.conj (chi5 n gam x)) (chi5 n gam (f5Add n x h)) = chi5 n gam h := by
      rw [chi5_conj, ← chi5_add_right, ← f5Add_assoc, f5Add_comm n (f5Neg n x) x, f5Add_neg_self,
          f5Add_comm, f5Add_zero_right n h hh]
    rw [← hchi]
    rw [Cyc5.mul_assoc (Cyc5.ofInt (f x)) (Cyc5.ofInt (f (f5Add n x h))),
        ← Cyc5.mul_assoc (Cyc5.ofInt (f (f5Add n x h))) (Cyc5.conj (chi5 n gam x)),
        Cyc5.mul_comm (Cyc5.ofInt (f (f5Add n x h))) (Cyc5.conj (chi5 n gam x)),
        Cyc5.mul_assoc (Cyc5.conj (chi5 n gam x)) (Cyc5.ofInt (f (f5Add n x h))),
        ← Cyc5.mul_assoc (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x))]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun h => Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
                                  (Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h)))) (5 ^ n) =
      Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
               (c5FinSum (fun y => Cyc5.mul (Cyc5.ofInt (f y)) (chi5 n gam y)) (5 ^ n)) := by
    intro x _
    rw [c5FinSum_mul_left]
    have hc : (fun h => Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h))) =
              (fun h => Cyc5.mul (Cyc5.ofInt (f (f5Add n h x))) (chi5 n gam (f5Add n h x))) := by
      funext h
      rw [f5Add_comm]
    rw [hc, c5FinSum_f5Add_eq n (fun y => Cyc5.mul (Cyc5.ofInt (f y)) (chi5 n gam y)) x]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_right, Cyc5.mul_comm, c5FinSum_conj]
  congr 1
  apply c5FinSum_congr (5 ^ n)
  intro x _
  rw [Cyc5.conj_mul]
  simp [Cyc5.ofInt, Cyc5.conj]

/-! ### Part 3: Main Theorems — `U^2 = ℓ^4`, Sharp `U^2` Inverse & Large-Spectrum Bound on `F_5^n` -/

/-- Exact `F_5^n` `U^2`-to-Fourier `ℓ^4` Galois-norm identity:
    `∑_{γ < 5^n} galoisNorm ((hat5Int n f γ)^2) = 2 * 5^n * U2_f5 n f`. -/
theorem f5_u2_eq_galois_l4 (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc5.galoisNorm (Cyc5.mul (hat5Int n f gam) (hat5Int n f gam))) (5 ^ n) =
      2 * (5 ^ n : Int) * U2_f5 n f := by
  have hp := f5_parseval_galoisNorm n (f5Corr n f)
  change intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n (f5Corr n f) gam)) (5 ^ n) =
    2 * (5 ^ n : Int) * U2_f5 n f at hp
  rw [← hp]
  apply intFinSum_congr (5 ^ n)
  intro gam _
  rw [f5_corr_hat n gam f, Cyc5.galoisNorm_mul_conj_eq_sq]

theorem int_weighted_max_exists (w v : Nat → Int) (M : Int) (k : Nat)
    (hw : ∀ i, i < k → 0 <= w i) (hw_pos : 0 < intFinSum w k)
    (hM : M <= intFinSum (fun i => w i * v i) k) :
    ∃ i, i < k ∧ M <= intFinSum w k * v i := by
  by_cases hex : ∃ i, i < k ∧ M <= intFinSum w k * v i
  · exact hex
  · exfalso
    have hall : ∀ i, i < k → intFinSum w k * v i < M := by
      intro i hi
      by_cases hle : M <= intFinSum w k * v i
      · exact absurd ⟨i, hi, hle⟩ hex
      · omega
    have hstrict : ∀ m, m <= k → 0 < intFinSum w m →
        intFinSum (fun i => w i * (intFinSum w k * v i)) m < intFinSum (fun i => w i * M) m := by
      intro m
      induction m with
      | zero =>
        intro _ h0
        simp [intFinSum] at h0
      | succ j ih =>
        intro hj hpos
        simp only [intFinSum] at hpos ⊢
        have hle_pre :
            intFinSum (fun i => w i * (intFinSum w k * v i)) j <= intFinSum (fun i => w i * M) j :=
          intFinSum_mono j (fun i hi =>
            Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (hall i (Nat.lt_trans hi hj)))
              (hw i (Nat.lt_trans hi hj)))
        by_cases hwj : 0 < w j
        · have hlast := Int.mul_lt_mul_of_pos_left (hall j hj) hwj
          omega
        · have hwj0 : w j = 0 := by
            have := hw j hj
            omega
          have h1 := ih (Nat.le_of_lt hj) (by omega)
          simp [hwj0]
          exact h1
    have hlt := hstrict k (Nat.le_refl k) hw_pos
    have hl : intFinSum (fun i => w i * (intFinSum w k * v i)) k =
              intFinSum w k * intFinSum (fun i => w i * v i) k := by
      rw [← intFinSum_mul_left (intFinSum w k)]
      apply intFinSum_congr k
      intro i _
      grind
    rw [hl, intFinSum_mul_right M w k] at hlt
    have hge := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt hw_pos)
    omega

/-- Exact sharp `U^2` inverse theorem on `F_5^n` over `Z[ζ_5]` (constant = 1):
    If `0 < L2_f5 n f` and `M <= U2_f5 n f`, then there exists a frequency `γ < 5^n`
    satisfying `M <= Cyc5.galoisNorm (hat5Int n f γ) * L2_f5 n f`. -/
theorem f5_u2_inverse_exists (n : Nat) (f : Nat → Int) (M : Int)
    (hL2 : 0 < L2_f5 n f) (hM : M <= U2_f5 n f) :
    ∃ gam, gam < 5 ^ n ∧ M <= Cyc5.galoisNorm (hat5Int n f gam) * L2_f5 n f := by
  have h5_pos : ∀ k : Nat, (0 : Int) < (5 ^ k : Int) := by
    intro k
    induction k with
    | zero => decide
    | succ j ih =>
      rw [Int.pow_succ]
      omega
  have h25_pos : (0 : Int) < 2 * (5 ^ n : Int) := by
    have h5 := h5_pos n
    omega
  have hparse := f5_parseval_galoisNorm n f
  have hw_pos : 0 < intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h25_pos hL2
  have hM2 : 2 * (5 ^ n : Int) * M <=
             intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam) * Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt h25_pos)
    rw [← f5_u2_eq_galois_l4 n f] at h1
    have h2 : intFinSum (fun gam => Cyc5.galoisNorm (Cyc5.mul (hat5Int n f gam) (hat5Int n f gam))) (5 ^ n) <=
              intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam) * Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) :=
      intFinSum_mono (5 ^ n) (fun gam _ => Cyc5.galoisNorm_mul_self_le (hat5Int n f gam))
    exact Int.le_trans h1 h2
  match int_weighted_max_exists
          (fun gam => Cyc5.galoisNorm (hat5Int n f gam))
          (fun gam => Cyc5.galoisNorm (hat5Int n f gam))
          (2 * (5 ^ n : Int) * M) (5 ^ n)
          (fun gam _ => Cyc5.galoisNorm_nonneg _) hw_pos hM2 with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    refine ⟨gam, hgam, ?_⟩
    have hre : 2 * (5 ^ n : Int) * L2_f5 n f * Cyc5.galoisNorm (hat5Int n f gam) =
               2 * (5 ^ n : Int) * (Cyc5.galoisNorm (hat5Int n f gam) * L2_f5 n f) := by grind
    rw [hre] at hineq
    by_cases hle : M <= Cyc5.galoisNorm (hat5Int n f gam) * L2_f5 n f
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left
        (by omega : Cyc5.galoisNorm (hat5Int n f gam) * L2_f5 n f < M) h25_pos
      omega

/-- General nonvacuity witness for `f5_u2_inverse_exists`: for every dimension `n`,
    the constant-1 function satisfies `0 < L2_f5 n f` and `1 <= U2_f5 n f`. -/
theorem nonvacuity_f5_u2_inverse (n : Nat) :
    ∃ (f : Nat → Int) (M : Int), 0 < L2_f5 n f ∧ 0 < M ∧ M <= U2_f5 n f := by
  have hsum_const : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
    intro c k
    induction k with
    | zero => simp [intFinSum]
    | succ j ih =>
      simp only [intFinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hcast]
      grind
  have h5_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (n := n) (by omega : 0 < 5))
  refine ⟨fun _ => 1, 1, ?_, by omega, ?_⟩
  · unfold L2_f5
    have h1 := hsum_const 1 (5 ^ n)
    have h2 : intFinSum (fun _ => (1 : Int) * 1) (5 ^ n) = intFinSum (fun _ => (1 : Int)) (5 ^ n) :=
      intFinSum_congr (5 ^ n) (fun _ _ => by omega)
    rw [h2, h1]
    omega
  · unfold U2_f5 f5Corr
    have hcorr : intFinSum (fun _ => (1 : Int) * 1) (5 ^ n) = ((5 ^ n : Nat) : Int) := by
      have h1 := hsum_const 1 (5 ^ n)
      have h2 : intFinSum (fun _ => (1 : Int) * 1) (5 ^ n) = intFinSum (fun _ => (1 : Int)) (5 ^ n) :=
        intFinSum_congr (5 ^ n) (fun _ _ => by omega)
      rw [h2, h1]
      omega
    have hu2 : intFinSum (fun _ => intFinSum (fun _ => (1 : Int) * 1) (5 ^ n) *
                                   intFinSum (fun _ => (1 : Int) * 1) (5 ^ n)) (5 ^ n) =
               ((5 ^ n : Nat) : Int) * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) := by
      have h1 := hsum_const (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) (5 ^ n)
      have h2 : intFinSum (fun _ => intFinSum (fun _ => (1 : Int) * 1) (5 ^ n) *
                                    intFinSum (fun _ => (1 : Int) * 1) (5 ^ n)) (5 ^ n) =
                intFinSum (fun _ => ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) (5 ^ n) :=
        intFinSum_congr (5 ^ n) (fun _ _ => by rw [hcorr])
      rw [h2, h1]
    rw [hu2]
    have hge1 : (1 : Int) <= ((5 ^ n : Nat) : Int) := by omega
    have hsq : (1 : Int) * 1 <= ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) :=
      Int.mul_le_mul hge1 hge1 (by omega) (by omega)
    have hcu : (1 : Int) * 1 <= ((5 ^ n : Nat) : Int) * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) :=
      Int.mul_le_mul hge1 (by omega) (by omega) (by omega)
    omega

/-- Exact `F_5^n` Bogolyubov-Chang large-spectrum bound:
    `specCard5 n A eta * eta <= 2 * 5^n * |A|`. -/
def indInt (b : Bool) : Int := if b then 1 else 0

def specCard5 (n : Nat) (A : Nat → Bool) (eta : Int) : Int :=
  intFinSum (fun gam => if eta <= Cyc5.galoisNorm (hat5Int n (fun x => indInt (A x)) gam) then 1 else 0) (5 ^ n)

theorem f5_large_spectrum_bound (n : Nat) (A : Nat → Bool) (eta : Int) :
    specCard5 n A eta * eta <= 2 * (5 ^ n : Int) * intFinSum (fun x => indInt (A x)) (5 ^ n) := by
  have hsq_eq : L2_f5 n (fun x => indInt (A x)) = intFinSum (fun x => indInt (A x)) (5 ^ n) := by
    unfold L2_f5
    apply intFinSum_congr (5 ^ n)
    intro x _
    cases hx : A x <;> simp [hx, indInt]
  rw [← hsq_eq, ← f5_parseval_galoisNorm n (fun x => indInt (A x))]
  unfold specCard5
  rw [← intFinSum_mul_right eta]
  apply intFinSum_mono (5 ^ n)
  intro gam _
  by_cases h : eta <= Cyc5.galoisNorm (hat5Int n (fun x => indInt (A x)) gam)
  · simp [h]
  · simp [h]
    exact Cyc5.galoisNorm_nonneg _

end Erdos142.F5Zeta5U2Inverse
