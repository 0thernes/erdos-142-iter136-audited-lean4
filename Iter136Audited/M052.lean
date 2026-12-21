set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M052 — Finite Heisenberg Nilgroup `Heis_3(Z/pZ)` and Exact `U^2` vs `U^3` Separation over `Z[ζ_7]`

- **Original atlas filename:** `HostKra_Z2_NilFactor_Oracle.lean`
- **Namespace:** `Erdos142.HostKraZ2NilFactor`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic/elaboration errors only (rewrite ordering on `Nat.add_mod`
and `Nat.mul_mod` in `Heis3`, an internal proof-step typo `h.x` instead of `2 * h.x`
in the quotient term inside `Heis3.comm_eq_central`, inline `;` tactic sequencing
after `:= by` in `Cyc7` and `chi7` proofs, broken local induction layout inside
`heisZ2_u2_minimal`, and `Nat`-to-`Int` power coercion mismatches in
`heisZ2_u3_maximal`). No mathematical defects were found in any of the 52 original
theorem statements. All 52 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, accompanied by 8 supplementary
completeness and non-vacuity theorems:
- `Heis3.mul_one`, `Heis3.one_mul` (identity laws completing the group axioms),
- `Heis3.nonabelian_of_ge_two` (proving `Heis_3(Z/pZ)` is genuinely non-abelian for
  all `p >= 2`, hence exact step-2 nilpotent rather than abelian),
- `Cyc7.galoisNorm_nonneg` and `Cyc7.galoisNorm_eq_zero_iff` (confirming that
  `Cyc7.galoisNorm u` is the positive-definite Galois trace
  `(1/2) Tr_{Q(ζ_7)/Q}(u * conj u) = sum_{k=1}^3 |σ_k(u)|^2 >= 0`, vanishing iff `u = 0`),
- `constOne_u2_eq`, `constOne_u3_eq`, and `heisZ2_u2_u3_separation` (machine-checking
  the constant-1 baselines `U2_2D(1) = 3 * 7^(6*n)` and `U3_2D(1) = 3 * 7^(8*n)` and
  the exact `7^(2*n)` separation ratio between the `U^2` and `U^3` energies of
  `heisZ2(x, y) = ζ_7^{x · y}` on `F_7^n x F_7^n`).

**Exact formal boundary:** This module formalizes (1) the exact finite 2-step
Heisenberg nilgroup `Heis_3(Z/pZ)` (`p > 0`), its central commutator identity,
2-step nilpotency `[[g, h], k] = 1`, non-abelianity for `p >= 2`, Hall-Petresco
polynomial power formula `h^j`, and third finite-difference vanishing of quadratic
Heisenberg orbit phases; and (2) exact cyclotomic arithmetic in `Z[ζ_7]` together
with the flat Fourier spectrum, minimal Gowers `U^2` energy (`3 * 7^(4*n)` vs
constant-1 `3 * 7^(6*n)`), and maximal Gowers `U^3` energy (`3 * 7^(8*n)` equal to
constant-1) for the canonical bilinear quadratic phase `heisZ2(x, y) = ζ_7^{x · y}`
on `F_7^n x F_7^n`, measured via the positive-definite Galois trace `Cyc7.galoisNorm`.
It does not formalize continuous 2-step nilmanifolds `G/Γ`, the Host-Kra ergodic
`Z_2` structure theorem, the inverse `U^3` theorem, or asymptotic bounds for
`r_k(N)`.
-/

namespace Erdos142.HostKraZ2NilFactor

/-! ### Part 1: Exact Finite 2-Step Heisenberg Nilgroup `Heis_3(Z/pZ)` & Hall-Petresco Orbits -/

structure Heis3 (p : Nat) where
  x : Nat
  y : Nat
  z : Nat
  hx : x < p
  hy : y < p
  hz : z < p
  deriving DecidableEq

namespace Heis3

private theorem mod_add_l (a b p : Nat) : (a % p + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_r (a b p : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_mul_l (a b p : Nat) : (a % p * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_mul_r (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_add_congr {a1 a2 b1 b2 p : Nat}
    (ha : a1 % p = a2 % p) (hb : b1 % p = b2 % p) :
    (a1 + b1) % p = (a2 + b2) % p := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_mul_congr {a1 a2 b1 b2 p : Nat}
    (ha : a1 % p = a2 % p) (hb : b1 % p = b2 % p) :
    (a1 * b1) % p = (a2 * b2) % p := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

def one (p : Nat) (hp : 0 < p) : Heis3 p := ⟨0, 0, 0, hp, hp, hp⟩

def mul {p : Nat} (hp : 0 < p) (g h : Heis3 p) : Heis3 p :=
  ⟨(g.x + h.x) % p, (g.y + h.y) % p, (g.z + h.z + g.x * h.y) % p,
   Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

def inv {p : Nat} (hp : 0 < p) (g : Heis3 p) : Heis3 p :=
  ⟨(p - g.x) % p, (p - g.y) % p, (p - g.z + g.x * g.y) % p,
   Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

def comm {p : Nat} (hp : 0 < p) (g h : Heis3 p) : Heis3 p :=
  mul hp (mul hp g h) (mul hp (inv hp g) (inv hp h))

def pow {p : Nat} (hp : 0 < p) (h : Heis3 p) : Nat → Heis3 p
  | 0 => one p hp
  | j + 1 => mul hp (pow hp h j) h

theorem ext {p : Nat} {g h : Heis3 p}
    (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g
  cases h
  simp only at hx hy hz
  subst hx
  subst hy
  subst hz
  rfl

theorem mul_one {p : Nat} (hp : 0 < p) (g : Heis3 p) : mul hp g (one p hp) = g := by
  apply ext
  · simp only [mul, one, Nat.add_zero]
    exact Nat.mod_eq_of_lt g.hx
  · simp only [mul, one, Nat.add_zero]
    exact Nat.mod_eq_of_lt g.hy
  · simp only [mul, one, Nat.add_zero, Nat.mul_zero]
    exact Nat.mod_eq_of_lt g.hz

theorem one_mul {p : Nat} (hp : 0 < p) (g : Heis3 p) : mul hp (one p hp) g = g := by
  apply ext
  · simp only [mul, one, Nat.zero_add]
    exact Nat.mod_eq_of_lt g.hx
  · simp only [mul, one, Nat.zero_add]
    exact Nat.mod_eq_of_lt g.hy
  · simp only [mul, one, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact Nat.mod_eq_of_lt g.hz

theorem mul_assoc {p : Nat} (hp : 0 < p) (g h k : Heis3 p) :
    mul hp (mul hp g h) k = mul hp g (mul hp h k) := by
  apply ext
  · simp only [mul]
    rw [mod_add_l, mod_add_r, Nat.add_assoc]
  · simp only [mul]
    rw [mod_add_l, mod_add_r, Nat.add_assoc]
  · simp only [mul]
    have hL :
        ((g.z + h.z + g.x * h.y) % p + k.z + (g.x + h.x) % p * k.y) % p =
        (g.z + h.z + g.x * h.y + k.z + (g.x + h.x) * k.y) % p := by
      exact mod_add_congr (mod_add_l _ _ _) (mod_mul_l _ _ _)
    have hR :
        (g.z + (h.z + k.z + h.x * k.y) % p + g.x * ((h.y + k.y) % p)) % p =
        (g.z + (h.z + k.z + h.x * k.y) + g.x * (h.y + k.y)) % p := by
      exact mod_add_congr (mod_add_r _ _ _) (mod_mul_r _ _ _)
    rw [hL, hR]
    congr 1
    grind

theorem mul_inv_self {p : Nat} (hp : 0 < p) (g : Heis3 p) : mul hp g (inv hp g) = one p hp := by
  apply ext
  · simp only [mul, inv, one]
    rw [mod_add_r, Nat.add_sub_of_le (Nat.le_of_lt g.hx), Nat.mod_self]
  · simp only [mul, inv, one]
    rw [mod_add_r, Nat.add_sub_of_le (Nat.le_of_lt g.hy), Nat.mod_self]
  · simp only [mul, inv, one]
    have hL :
        (g.z + (p - g.z + g.x * g.y) % p + g.x * ((p - g.y) % p)) % p =
        (g.z + (p - g.z + g.x * g.y) + g.x * (p - g.y)) % p := by
      exact mod_add_congr (mod_add_r _ _ _) (mod_mul_r _ _ _)
    rw [hL]
    have h1 : g.z + (p - g.z + g.x * g.y) + g.x * (p - g.y) = (1 + g.x) * p := by
      have hz := Nat.le_of_lt g.hz
      have hy := Nat.le_of_lt g.hy
      have hxy : g.x * g.y + g.x * (p - g.y) = g.x * p := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hy]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h1, Nat.mul_mod_left]

theorem inv_mul_self {p : Nat} (hp : 0 < p) (g : Heis3 p) : mul hp (inv hp g) g = one p hp := by
  apply ext
  · simp only [mul, inv, one]
    rw [mod_add_l, Nat.sub_add_cancel (Nat.le_of_lt g.hx), Nat.mod_self]
  · simp only [mul, inv, one]
    rw [mod_add_l, Nat.sub_add_cancel (Nat.le_of_lt g.hy), Nat.mod_self]
  · simp only [mul, inv, one]
    have hL :
        ((p - g.z + g.x * g.y) % p + g.z + (p - g.x) % p * g.y) % p =
        (p - g.z + g.x * g.y + g.z + (p - g.x) * g.y) % p := by
      exact mod_add_congr (mod_add_l _ _ _) (mod_mul_l _ _ _)
    rw [hL]
    have h1 : p - g.z + g.x * g.y + g.z + (p - g.x) * g.y = (1 + g.y) * p := by
      have hz := Nat.le_of_lt g.hz
      have hx := Nat.le_of_lt g.hx
      have hxy : g.x * g.y + (p - g.x) * g.y = p * g.y := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hx]
      have hre : p * g.y = g.y * p := Nat.mul_comm p g.y
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h1, Nat.mul_mod_left]

/-- **EXACT HEISENBERG COMMUTATOR FORMULA**:
    `[g, h] = (0, 0, (g.x * h.y + (p - (h.x * g.y) % p)) % p)` (always lies in the center!). -/
theorem comm_eq_central {p : Nat} (hp : 0 < p) (g h : Heis3 p) :
    comm hp g h = ⟨0, 0, (g.x * h.y + (p - (h.x * g.y) % p)) % p, hp, hp, Nat.mod_lt _ hp⟩ := by
  apply ext
  · simp only [comm, mul, inv]
    have hL :
        ((g.x + h.x) % p + ((p - g.x) % p + (p - h.x) % p) % p) % p =
        (g.x + h.x + (p - g.x + (p - h.x))) % p := by
      rw [mod_add_l, mod_add_r]
      exact mod_add_congr rfl (by rw [mod_add_l, mod_add_r])
    rw [hL]
    have hsum : g.x + h.x + (p - g.x + (p - h.x)) = 2 * p := by
      have := g.hx
      have := h.hx
      omega
    rw [hsum, Nat.mul_mod_left]
  · simp only [comm, mul, inv]
    have hL :
        ((g.y + h.y) % p + ((p - g.y) % p + (p - h.y) % p) % p) % p =
        (g.y + h.y + (p - g.y + (p - h.y))) % p := by
      rw [mod_add_l, mod_add_r]
      exact mod_add_congr rfl (by rw [mod_add_l, mod_add_r])
    rw [hL]
    have hsum : g.y + h.y + (p - g.y + (p - h.y)) = 2 * p := by
      have := g.hy
      have := h.hy
      omega
    rw [hsum, Nat.mul_mod_left]
  · simp only [comm, mul, inv]
    have hL :
        ((g.z + h.z + g.x * h.y) % p +
            ((p - g.z + g.x * g.y) % p + (p - h.z + h.x * h.y) % p +
              (p - g.x) % p * ((p - h.y) % p)) % p +
          (g.x + h.x) % p * (((p - g.y) % p + (p - h.y) % p) % p)) % p =
        (g.z + h.z + g.x * h.y +
            (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y)) +
          (g.x + h.x) * (p - g.y + (p - h.y))) % p := by
      have hmid :
          ((p - g.z + g.x * g.y) % p + (p - h.z + h.x * h.y) % p +
            (p - g.x) % p * ((p - h.y) % p)) % p =
          (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y)) % p := by
        exact mod_add_congr
          (by rw [mod_add_l, mod_add_r])
          (by rw [mod_mul_l, mod_mul_r])
      have hterm1 :
          ((g.z + h.z + g.x * h.y) % p +
            ((p - g.z + g.x * g.y) % p + (p - h.z + h.x * h.y) % p +
              (p - g.x) % p * ((p - h.y) % p)) % p) % p =
          (g.z + h.z + g.x * h.y +
            (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y))) % p := by
        exact mod_add_congr (Nat.mod_mod _ p) (by rw [Nat.mod_mod, hmid])
      have hterm2 :
          ((g.x + h.x) % p * (((p - g.y) % p + (p - h.y) % p) % p)) % p =
          ((g.x + h.x) * (p - g.y + (p - h.y))) % p := by
        exact mod_mul_congr (Nat.mod_mod _ p) (by rw [Nat.mod_mod, mod_add_l, mod_add_r])
      exact mod_add_congr hterm1 hterm2
    rw [hL]
    have hsum_mod :
        (g.z + h.z + g.x * h.y +
            (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y)) +
          (g.x + h.x) * (p - g.y + (p - h.y)) + h.x * g.y) % p = (g.x * h.y) % p := by
      have hgx := Nat.le_of_lt g.hx
      have hgy := Nat.le_of_lt g.hy
      have hgz := Nat.le_of_lt g.hz
      have hhx := Nat.le_of_lt h.hx
      have hhy := Nat.le_of_lt h.hy
      have hhz := Nat.le_of_lt h.hz
      have hdiv :
          g.z + h.z + g.x * h.y +
              (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y)) +
            (g.x + h.x) * (p - g.y + (p - h.y)) + h.x * g.y =
          g.x * h.y + (2 + p + g.x + 2 * h.x - h.y) * p := by
        have hint :
            ((g.z + h.z + g.x * h.y +
                (p - g.z + g.x * g.y + (p - h.z + h.x * h.y) + (p - g.x) * (p - h.y)) +
              (g.x + h.x) * (p - g.y + (p - h.y)) + h.x * g.y : Nat) : Int) =
            ((g.x * h.y + (2 + p + g.x + 2 * h.x - h.y) * p : Nat) : Int) := by
          have h1 : ((p - g.z : Nat) : Int) = (p : Int) - g.z := Int.ofNat_sub hgz
          have h2 : ((p - h.z : Nat) : Int) = (p : Int) - h.z := Int.ofNat_sub hhz
          have h3 : ((p - g.x : Nat) : Int) = (p : Int) - g.x := Int.ofNat_sub hgx
          have h4 : ((p - g.y : Nat) : Int) = (p : Int) - g.y := Int.ofNat_sub hgy
          have h5 : ((p - h.y : Nat) : Int) = (p : Int) - h.y := Int.ofNat_sub hhy
          have h6 : ((2 + p + g.x + 2 * h.x - h.y : Nat) : Int) =
              ((2 + p + g.x + 2 * h.x : Nat) : Int) - h.y := Int.ofNat_sub (by omega)
          simp only [Int.natCast_add, Int.natCast_mul]
          rw [h1, h2, h3, h4, h5, h6]
          simp only [Int.natCast_add, Int.natCast_mul]
          grind
        exact Int.ofNat.inj hint
      rw [hdiv, Nat.add_mul_mod_self_right]
    have hadd_cancel : ∀ A B C, (A + C) % p = B % p → A % p = (B + (p - C % p)) % p := by
      intro A B C heq
      have h1 : (A + C + (p - C % p)) % p = (B + (p - C % p)) % p := by
        rw [Nat.add_mod (A + C), heq, ← Nat.add_mod]
      have h2 : A + C + (p - C % p) = A + (C / p + 1) * p := by
        have := Nat.div_add_mod C p
        have := Nat.mod_lt C hp
        grind
      rw [h2, Nat.add_mul_mod_self_right] at h1
      exact h1
    exact hadd_cancel _ (g.x * h.y) (h.x * g.y) hsum_mod

/-- **EXACT 2-STEP NILPOTENCY OF `Heis_3(Z/pZ)`**: `[[g, h], k] = 1` FOR ALL `g, h, k`! -/
theorem nilpotent_step2 {p : Nat} (hp : 0 < p) (g h k : Heis3 p) :
    comm hp (comm hp g h) k = one p hp := by
  rw [comm_eq_central, comm_eq_central]
  apply ext <;> simp [one]

/-- Non-vacuity / exact step-2 nilpotency witness: for every `p >= 2`, `Heis_3(Z/pZ)` is
    genuinely non-abelian, with `[e_x, e_y] = e_z ≠ 1`. -/
theorem nonabelian_of_ge_two {p : Nat} (hp2 : 2 ≤ p) :
    ∃ g h : Heis3 p, comm (by omega) g h ≠ one p (by omega) := by
  have hp : 0 < p := by omega
  have h1p : 1 < p := by omega
  refine ⟨⟨1, 0, 0, h1p, hp, hp⟩, ⟨0, 1, 0, hp, h1p, hp⟩, ?_⟩
  rw [comm_eq_central]
  intro heq
  have hz : (1 * 1 + (p - 0 * 0 % p)) % p = 0 := congrArg Heis3.z heq
  have h1 : (1 * 1 + (p - 0 * 0 % p)) % p = 1 := by
    simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt h1p
  omega

/-- **EXACT HALL-PETRESCO POWER / POLYNOMIAL-ORBIT FORMULA**:
    `h^j = (j*a mod p, j*b mod p, (j*c + (j*(j-1)/2)*a*b) mod p)`! -/
theorem pow_eq_poly {p : Nat} (hp : 0 < p) (h : Heis3 p) :
    ∀ j, pow hp h j = ⟨(j * h.x) % p, (j * h.y) % p, (j * h.z + (j * (j - 1) / 2) * (h.x * h.y)) % p,
                       Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩
  | 0 => by apply ext <;> simp [pow, one]
  | j + 1 => by
    rw [pow, pow_eq_poly hp h j]
    apply ext
    · simp only [mul]
      rw [mod_add_l]
      congr 1
      grind
    · simp only [mul]
      rw [mod_add_l]
      congr 1
      grind
    · simp only [mul]
      have hL :
          ((j * h.z + j * (j - 1) / 2 * (h.x * h.y)) % p + h.z + (j * h.x) % p * h.y) % p =
          (j * h.z + j * (j - 1) / 2 * (h.x * h.y) + h.z + j * h.x * h.y) % p := by
        exact mod_add_congr (mod_add_l _ _ _) (mod_mul_l _ _ _)
      rw [hL]
      congr 1
      have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
        cases j with
        | zero => simp
        | succ m =>
          have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
          rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
          simp
      simp only [Nat.add_sub_cancel]
      rw [htri]
      grind

/-- Exact 3rd Finite-Difference Vanishing (`Δ^3 = 0`) of EVERY Heisenberg Orbit Phase! -/
theorem heis_orbit_phase_deriv3_zero (a b c : Int) (j d : Int) :
    let P : Int → Int := fun t => 2 * c * t + t * (t - 1) * a * b
    P (j + 3 * d) - 3 * P (j + 2 * d) + 3 * P (j + d) - P j = 0 := by
  dsimp only
  grind

end Heis3

/-! ### Part 2: Exact Exponential `7^(2*n)` Host-Kra `Z_2` Separation (`U^2` vs `U^3`) over `Z[ζ_7]` -/

structure Cyc7 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  deriving DecidableEq

namespace Cyc7

def zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0⟩
def one  : Cyc7 := ⟨1, 0, 0, 0, 0, 0⟩
def z1   : Cyc7 := ⟨0, 1, 0, 0, 0, 0⟩
def z2   : Cyc7 := ⟨0, 0, 1, 0, 0, 0⟩
def z3   : Cyc7 := ⟨0, 0, 0, 1, 0, 0⟩
def z4   : Cyc7 := ⟨0, 0, 0, 0, 1, 0⟩
def z5   : Cyc7 := ⟨0, 0, 0, 0, 0, 1⟩
def z6   : Cyc7 := ⟨-1, -1, -1, -1, -1, -1⟩
def ofInt (c : Int) : Cyc7 := ⟨c, 0, 0, 0, 0, 0⟩

def add (u v : Cyc7) : Cyc7 :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3, u.a4 + v.a4, u.a5 + v.a5⟩

def mul (u v : Cyc7) : Cyc7 :=
  let c0  := u.a0 * v.a0
  let c1  := u.a0 * v.a1 + u.a1 * v.a0
  let c2  := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3  := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4  := u.a0 * v.a4 + u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1 + u.a4 * v.a0
  let c5  := u.a0 * v.a5 + u.a1 * v.a4 + u.a2 * v.a3 + u.a3 * v.a2 + u.a4 * v.a1 + u.a5 * v.a0
  let c6  := u.a1 * v.a5 + u.a2 * v.a4 + u.a3 * v.a3 + u.a4 * v.a2 + u.a5 * v.a1
  let c7  := u.a2 * v.a5 + u.a3 * v.a4 + u.a4 * v.a3 + u.a5 * v.a2
  let c8  := u.a3 * v.a5 + u.a4 * v.a4 + u.a5 * v.a3
  let c9  := u.a4 * v.a5 + u.a5 * v.a4
  let c10 := u.a5 * v.a5
  ⟨c0 + c7 - c6, c1 + c8 - c6, c2 + c9 - c6, c3 + c10 - c6, c4 - c6, c5 - c6⟩

def conj (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a1, -u.a1, u.a5 - u.a1, u.a4 - u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

/-- Positive-definite Galois trace `(1/2) Tr_{Q(ζ_7)/Q}(u * conj u) = ∑_{k=1}^3 |σ_k(u)|^2`. -/
def galoisNorm (u : Cyc7) : Int :=
  let p := mul u (conj u)
  3 * p.a0 - p.a2 - p.a3

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

private theorem int_sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

theorem add_zero (u : Cyc7) : add u zero = u := by cases u; simp [add, zero]
theorem zero_add (u : Cyc7) : add zero u = u := by cases u; simp [add, zero]
theorem mul_zero (u : Cyc7) : mul u zero = zero := by cases u; simp [mul, zero]
theorem zero_mul (u : Cyc7) : mul zero u = zero := by cases u; simp [mul, zero]
theorem mul_one (u : Cyc7) : mul u one = u := by cases u; simp [mul, one]
theorem one_mul (u : Cyc7) : mul one u = u := by cases u; simp [mul, one]

theorem mul_comm (u v : Cyc7) : mul u v = mul v u := by
  cases u
  cases v
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc7) : mul (mul u v) w = mul u (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc7) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc7) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

def zetaPow (r : Nat) : Cyc7 :=
  match r % 7 with
  | 0 => one
  | 1 => z1
  | 2 => z2
  | 3 => z3
  | 4 => z4
  | 5 => z5
  | _ => z6

theorem zetaPow_mod (r : Nat) : zetaPow (r % 7) = zetaPow r := by
  unfold zetaPow
  simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 7, conj (zetaPow r.val) = zetaPow (7 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (6 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 7, Nat.mod_lt r (by omega)⟩
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (6 * r), ← zetaPow_mod (7 - r % 7)]
  have hm : (7 - r % 7) % 7 = (6 * r) % 7 := by omega
  rw [hm]

theorem zetaPow_mul_conj (r : Nat) : mul (zetaPow r) (conj (zetaPow r)) = one := by
  rw [zetaPow_conj, ← zetaPow_add]
  have h7 : (r + 6 * r) % 7 = 0 := by omega
  rw [← zetaPow_mod, h7]
  rfl

theorem galoisNorm_mul_zetaPow (r : Nat) (u : Cyc7) :
    galoisNorm (mul (zetaPow r) u) = galoisNorm u := by
  unfold galoisNorm
  have h1 : mul (mul (zetaPow r) u) (conj (mul (zetaPow r) u)) = mul u (conj u) := by
    rw [conj_mul, mul_assoc, mul_comm u, mul_assoc, ← mul_assoc (zetaPow r) (conj (zetaPow r)),
        zetaPow_mul_conj, one_mul, mul_comm (conj u)]
  rw [h1]

theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 3 * (c * c) := by
  unfold galoisNorm mul conj ofInt
  dsimp only
  grind

theorem galoisNorm_zero : galoisNorm zero = 0 := by decide

theorem galoisNorm_nonneg (u : Cyc7) : 0 ≤ galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 a5 =>
    have hid :
        2 * galoisNorm ⟨a0, a1, a2, a3, a4, a5⟩ =
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 +
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
        (a1 - a5) * (a1 - a5) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5) +
        (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) +
        (a4 - a5) * (a4 - a5) := by
      unfold galoisNorm mul conj
      dsimp only
      grind
    have h0 := int_sq_nonneg a0
    have h1 := int_sq_nonneg a1
    have h2 := int_sq_nonneg a2
    have h3 := int_sq_nonneg a3
    have h4 := int_sq_nonneg a4
    have h5 := int_sq_nonneg a5
    have h01 := int_sq_nonneg (a0 - a1)
    have h02 := int_sq_nonneg (a0 - a2)
    have h03 := int_sq_nonneg (a0 - a3)
    have h04 := int_sq_nonneg (a0 - a4)
    have h05 := int_sq_nonneg (a0 - a5)
    have h12 := int_sq_nonneg (a1 - a2)
    have h13 := int_sq_nonneg (a1 - a3)
    have h14 := int_sq_nonneg (a1 - a4)
    have h15 := int_sq_nonneg (a1 - a5)
    have h23 := int_sq_nonneg (a2 - a3)
    have h24 := int_sq_nonneg (a2 - a4)
    have h25 := int_sq_nonneg (a2 - a5)
    have h34 := int_sq_nonneg (a3 - a4)
    have h35 := int_sq_nonneg (a3 - a5)
    have h45 := int_sq_nonneg (a4 - a5)
    omega

theorem galoisNorm_eq_zero_iff (u : Cyc7) : galoisNorm u = 0 ↔ u = zero := by
  constructor
  · intro h
    cases u with
    | mk a0 a1 a2 a3 a4 a5 =>
      have hid :
          2 * galoisNorm ⟨a0, a1, a2, a3, a4, a5⟩ =
          a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 +
          (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
          (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5) +
          (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
          (a1 - a5) * (a1 - a5) +
          (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5) +
          (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) +
          (a4 - a5) * (a4 - a5) := by
        unfold galoisNorm mul conj
        dsimp only
        grind
      have h0 := int_sq_nonneg a0
      have h1 := int_sq_nonneg a1
      have h2 := int_sq_nonneg a2
      have h3 := int_sq_nonneg a3
      have h4 := int_sq_nonneg a4
      have h5 := int_sq_nonneg a5
      have h01 := int_sq_nonneg (a0 - a1)
      have h02 := int_sq_nonneg (a0 - a2)
      have h03 := int_sq_nonneg (a0 - a3)
      have h04 := int_sq_nonneg (a0 - a4)
      have h05 := int_sq_nonneg (a0 - a5)
      have h12 := int_sq_nonneg (a1 - a2)
      have h13 := int_sq_nonneg (a1 - a3)
      have h14 := int_sq_nonneg (a1 - a4)
      have h15 := int_sq_nonneg (a1 - a5)
      have h23 := int_sq_nonneg (a2 - a3)
      have h24 := int_sq_nonneg (a2 - a4)
      have h25 := int_sq_nonneg (a2 - a5)
      have h34 := int_sq_nonneg (a3 - a4)
      have h35 := int_sq_nonneg (a3 - a5)
      have h45 := int_sq_nonneg (a4 - a5)
      have hz0 : a0 = 0 := int_sq_eq_zero a0 (by omega)
      have hz1 : a1 = 0 := int_sq_eq_zero a1 (by omega)
      have hz2 : a2 = 0 := int_sq_eq_zero a2 (by omega)
      have hz3 : a3 = 0 := int_sq_eq_zero a3 (by omega)
      have hz4 : a4 = 0 := int_sq_eq_zero a4 (by omega)
      have hz5 : a5 = 0 := int_sq_eq_zero a5 (by omega)
      subst hz0
      subst hz1
      subst hz2
      subst hz3
      subst hz4
      subst hz5
      rfl
  · intro h
    subst h
    exact galoisNorm_zero

end Cyc7

private theorem natCast_seven_pow : ∀ n, ((7 ^ n : Nat) : Int) = (7 : Int) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_seven_pow n]
    rfl

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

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

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c7FinSum_zero : ∀ k, c7FinSum (fun _ => Cyc7.zero) k = Cyc7.zero
  | 0 => rfl
  | k + 1 => by simp [c7FinSum, c7FinSum_zero k, Cyc7.add_zero]

theorem c7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul c (f i)) k = Cyc7.mul c (c7FinSum f k)
  | 0 => by simp [c7FinSum, Cyc7.mul_zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_left c f k, Cyc7.mul_add]

theorem c7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul (f i) c) k = Cyc7.mul (c7FinSum f k) c
  | 0 => by simp [c7FinSum, Cyc7.zero_mul]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_right c f k, Cyc7.add_mul]

theorem c7FinSum_const_one : ∀ k, c7FinSum (fun _ => Cyc7.one) k = Cyc7.ofInt (k : Int)
  | 0 => rfl
  | k + 1 => by
    rw [c7FinSum, c7FinSum_const_one k]
    simp [Cyc7.ofInt, Cyc7.one, Cyc7.add]

theorem c7FinSum_indicator (g : Nat → Cyc7) (x0 : Nat) :
    ∀ M, x0 < M → c7FinSum (fun y => if y = x0 then g y else Cyc7.zero) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [c7FinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : c7FinSum (fun y => if y = M then g y else Cyc7.zero) M = Cyc7.zero := by
        calc c7FinSum (fun y => if y = M then g y else Cyc7.zero) M
            = c7FinSum (fun _ => Cyc7.zero) M := c7FinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = Cyc7.zero := c7FinSum_zero M
      simp [hz, Cyc7.zero_add]
    · simp [heq, c7FinSum_indicator g x0 M (by omega), Cyc7.add_zero]

theorem c7FinSum_base7_split (f : Nat → Cyc7) :
    ∀ m, c7FinSum f (7 * m) = c7FinSum (fun r => c7FinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [c7FinSum, Cyc7.add_zero]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [c7FinSum]
    rw [c7FinSum_base7_split f m]
    simp only [c7FinSum, Cyc7.zero_add]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1' : 1 + 7 * m = 7 * m + 1 := by omega
    have h2' : 2 + 7 * m = 7 * m + 2 := by omega
    have h3' : 3 + 7 * m = 7 * m + 3 := by omega
    have h4' : 4 + 7 * m = 7 * m + 4 := by omega
    have h5' : 5 + 7 * m = 7 * m + 5 := by omega
    have h6' : 6 + 7 * m = 7 * m + 6 := by omega
    rw [h0, h1', h2', h3', h4', h5', h6']
    cases c7FinSum (fun q => f (0 + 7 * q)) m
    cases c7FinSum (fun q => f (1 + 7 * q)) m
    cases c7FinSum (fun q => f (2 + 7 * q)) m
    cases c7FinSum (fun q => f (3 + 7 * q)) m
    cases c7FinSum (fun q => f (4 + 7 * q)) m
    cases c7FinSum (fun q => f (5 + 7 * q)) m
    cases c7FinSum (fun q => f (6 + 7 * q)) m
    cases f (7 * m)
    cases f (7 * m + 1)
    cases f (7 * m + 2)
    cases f (7 * m + 3)
    cases f (7 * m + 4)
    cases f (7 * m + 5)
    cases f (7 * m + 6)
    simp [Cyc7.add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def f7Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (7 - x % 7) % 7 + 7 * f7Neg n (x / 7)

def f7Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 7) * (x % 7) + f7Dot n (a / 7) (x / 7)) % 7

def chi7 (n a x : Nat) : Cyc7 := Cyc7.zetaPow (f7Dot n a x)

private theorem f7Neg_zero : ∀ k, f7Neg k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [f7Neg, f7Neg_zero k]

private theorem f7Add_zero_right : ∀ k u, u < 7 ^ k → f7Add k u 0 = u
  | 0, u, hu => by
    simp at hu
    simp [f7Add, hu]
  | q + 1, u, hu => by
    simp only [f7Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f7Add_zero_right q (u / 7) (by rw [Nat.pow_succ] at hu; omega)]
    omega

private theorem f7Dot_zero_left : ∀ k, f7Dot k 0 0 = 0
  | 0 => rfl
  | k + 1 => by simp [f7Dot, f7Dot_zero_left k]

theorem f7Neg_lt : ∀ n x, f7Neg n x < 7 ^ n
  | 0, _ => by simp [f7Neg]
  | n + 1, x => by
    simp only [f7Neg, Nat.pow_succ]
    have := f7Neg_lt n (x / 7)
    omega

theorem f7Add_lt : ∀ n x y, f7Add n x y < 7 ^ n
  | 0, _, _ => by simp [f7Add]
  | n + 1, x, y => by
    simp only [f7Add, Nat.pow_succ]
    have := f7Add_lt n (x / 7) (y / 7)
    omega

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add]
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem f7Add_neg_self : ∀ n x, f7Add n x (f7Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Add, f7Neg]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Add_neg_self n (x / 7)]
    omega

theorem f7Add_eq_zero_iff (n x b : Nat) (hx : x < 7 ^ n) (hb : b < 7 ^ n) :
    f7Add n x b = 0 ↔ x = f7Neg n b := by
  let _ := hb
  have hassoc : ∀ k u v w, f7Add k (f7Add k u v) w = f7Add k u (f7Add k v w) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      rfl
    | succ q ih =>
      intro u v w
      simp only [f7Add]
      have hm1 : ((u % 7 + v % 7) % 7 + 7 * f7Add q (u / 7) (v / 7)) % 7 = (u % 7 + v % 7) % 7 := by omega
      have hd1 : ((u % 7 + v % 7) % 7 + 7 * f7Add q (u / 7) (v / 7)) / 7 = f7Add q (u / 7) (v / 7) := by omega
      have hm2 : ((v % 7 + w % 7) % 7 + 7 * f7Add q (v / 7) (w / 7)) % 7 = (v % 7 + w % 7) % 7 := by omega
      have hd2 : ((v % 7 + w % 7) % 7 + 7 * f7Add q (v / 7) (w / 7)) / 7 = f7Add q (v / 7) (w / 7) := by omega
      rw [hm1, hd1, hm2, hd2, ih (u / 7) (v / 7) (w / 7)]
      omega
  constructor
  · intro h0
    have h1 : f7Add n (f7Add n x b) (f7Neg n b) = x := by
      rw [hassoc, f7Add_neg_self, f7Add_zero_right n x hx]
    rw [h0, f7Add_comm, f7Add_zero_right n (f7Neg n b) (f7Neg_lt n b)] at h1
    exact h1.symm
  · intro heq
    subst heq
    rw [f7Add_comm, f7Add_neg_self]

theorem f7Dot_comm : ∀ n a x, f7Dot n a x = f7Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_comm n (a / 7) (x / 7), Nat.mul_comm (a % 7) (x % 7)]

theorem f7Dot_add_right : ∀ n a x y, f7Dot n a (f7Add n x y) = (f7Dot n a x + f7Dot n a y) % 7
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f7Add, f7Dot]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hm, hd, f7Dot_add_right n (a / 7) (x / 7) (y / 7)]
    have hadd : ∀ u v w : Fin 7, (u.val * ((v.val + w.val) % 7)) % 7 = (u.val * v.val + u.val * w.val) % 7 := by
      decide
    have h1 := hadd ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨x % 7, Nat.mod_lt x (by omega)⟩ ⟨y % 7, Nat.mod_lt y (by omega)⟩
    dsimp only at h1
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((a % 7 * (x % 7) + _) % 7), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega

theorem f7Dot_neg_right : ∀ n a x, f7Dot n a (f7Neg n x) = (6 * f7Dot n a x) % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Neg, f7Dot]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Dot_neg_right n (a / 7) (x / 7)]
    have hneg : ∀ u v : Fin 7, (u.val * ((7 - v.val) % 7)) % 7 = (6 * (u.val * v.val)) % 7 := by
      decide
    have h1 := hneg ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨x % 7, Nat.mod_lt x (by omega)⟩
    dsimp only at h1
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_mod 6, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]

theorem chi7_sum_single_1d :
    ∀ d : Fin 7, c7FinSum (fun r => Cyc7.zetaPow (d.val * r)) 7 =
      if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

theorem chi7_sum_single :
    ∀ n c, c < 7 ^ n →
      c7FinSum (fun x => chi7 n c x) (7 ^ n) =
        if c = 0 then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c7FinSum, chi7, f7Dot, Cyc7.zetaPow, Cyc7.ofInt, Cyc7.zero_add, Cyc7.one]
  | n + 1, c, hc => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, c7FinSum_base7_split]
    have hsplit : ∀ r, r < 7 →
        c7FinSum (fun q => chi7 (n + 1) c (r + 7 * q)) (7 ^ n) =
        Cyc7.mul (Cyc7.zetaPow ((c % 7) * r)) (c7FinSum (fun q => chi7 n (c / 7) q) (7 ^ n)) := by
      intro r hr
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n)
      intro q _
      unfold chi7
      simp only [f7Dot]
      have hm : (r + 7 * q) % 7 = r := by omega
      have hd : (r + 7 * q) / 7 = q := by omega
      rw [hm, hd, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]
    rw [c7FinSum_congr 7 hsplit, c7FinSum_mul_right,
        chi7_sum_single n (c / 7) (by rw [Nat.pow_succ] at hc; omega)]
    have h1d := chi7_sum_single_1d ⟨c % 7, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 7 = 0
    · by_cases hcd : c / 7 = 0
      · have hc0 : c = 0 := by omega
        simp only [hc0, ite_true, Cyc7.ofInt, Cyc7.mul]
        have hp : (7 : Int) * (7 ^ n : Int) = (7 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

/-- The canonical Host-Kra `Z_2` Heisenberg vertical cocycle `f_n(x, y) = ζ_7^{x · y}` on `F_7^n × F_7^n`. -/
def heisZ2 (n x y : Nat) : Cyc7 := chi7 n x y

def hat2D_heisZ2 (n a b : Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun y => Cyc7.mul (heisZ2 n x y) (Cyc7.mul (chi7 n a x) (chi7 n b y))) (7 ^ n)) (7 ^ n)

def deriv2D (n : Nat) (g : Nat → Nat → Cyc7) (hx hy x y : Nat) : Cyc7 :=
  Cyc7.mul (g x y) (Cyc7.conj (g (f7Add n x hx) (f7Add n y hy)))

def corr2D (n : Nat) (g : Nat → Nat → Cyc7) (hx hy : Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun y => deriv2D n g hx hy x y) (7 ^ n)) (7 ^ n)

def U2_2D (n : Nat) (g : Nat → Nat → Cyc7) : Int :=
  intFinSum (fun hx => intFinSum (fun hy => Cyc7.galoisNorm (corr2D n g hx hy)) (7 ^ n)) (7 ^ n)

def U3_2D (n : Nat) (g : Nat → Nat → Cyc7) : Int :=
  intFinSum (fun hx1 => intFinSum (fun hy1 => U2_2D n (deriv2D n g hx1 hy1)) (7 ^ n)) (7 ^ n)

/-- **MAIN B20 THEOREM 1 (EXACT FLAT FOURIER SPECTRUM OF HOST-KRA `Z_2` COCYCLE `heisZ2`)**:
    `hat2D_heisZ2 n a b = ofInt (7^n) * conj (chi7 n a b)` for ALL `(a, b) ∈ F_7^n × F_7^n`. -/
theorem heisZ2_exact_fourier (n a b : Nat) (hb : b < 7 ^ n) :
    hat2D_heisZ2 n a b = Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.conj (chi7 n a b)) := by
  unfold hat2D_heisZ2 heisZ2
  have hx : ∀ x, x < 7 ^ n →
      c7FinSum (fun y => Cyc7.mul (chi7 n x y) (Cyc7.mul (chi7 n a x) (chi7 n b y))) (7 ^ n) =
      if x = f7Neg n b then Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.conj (chi7 n a b)) else Cyc7.zero := by
    intro x hx_lt
    have h1 : ∀ y, y < 7 ^ n →
        Cyc7.mul (chi7 n x y) (Cyc7.mul (chi7 n a x) (chi7 n b y)) =
        Cyc7.mul (chi7 n a x) (chi7 n (f7Add n x b) y) := by
      intro y _
      unfold chi7
      rw [f7Dot_comm n (f7Add n x b) y, f7Dot_add_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_add,
          f7Dot_comm n y x, f7Dot_comm n y b,
          ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add]
      congr 1
      omega
    rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_mul_left, chi7_sum_single n (f7Add n x b) (f7Add_lt n _ _)]
    by_cases heq : x = f7Neg n b
    · subst heq
      have h0 := (f7Add_eq_zero_iff n (f7Neg n b) b (f7Neg_lt n b) hb).mpr rfl
      simp only [h0, ite_true, Cyc7.mul_comm]
      congr 1
      unfold chi7
      rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]
    · have hnz : f7Add n x b ≠ 0 := fun h0 => heq ((f7Add_eq_zero_iff n x b hx_lt hb).mp h0)
      simp [heq, hnz, Cyc7.mul_zero]
  rw [c7FinSum_congr (7 ^ n) hx,
      c7FinSum_indicator (fun _ => Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.conj (chi7 n a b)))
        (f7Neg n b) (7 ^ n) (f7Neg_lt n b)]

/-- **MAIN B20 THEOREM 2 (EXACT MINIMAL `U^2` NORM OF `heisZ2`: `U2_2D = 3 * 7^(4*n)`)**:
    Compared to maximal `U2_2D(1) = 3 * 7^(6*n)`, `heisZ2` is exponentially `U^2`-pseudorandom (`7^(-2*n)`). -/
theorem heisZ2_u2_minimal (n : Nat) :
    U2_2D n (heisZ2 n) = 3 * (7 ^ (4 * n) : Int) := by
  have hneg0 : ∀ u, u < 7 ^ n → (f7Neg n u = 0 ↔ u = 0) := by
    intro u hu
    constructor
    · intro h0
      have h1 := f7Add_neg_self n u
      rw [h0, f7Add_zero_right n u hu] at h1
      exact h1
    · intro h0
      subst h0
      exact f7Neg_zero n
  have hcorr : ∀ hx hy, hx < 7 ^ n → hy < 7 ^ n →
      corr2D n (heisZ2 n) hx hy =
        if hx = 0 ∧ hy = 0 then Cyc7.ofInt (7 ^ (2 * n) : Int) else Cyc7.zero := by
    intro hx hy hhx hhy
    unfold corr2D deriv2D heisZ2
    have h1 : ∀ x y, x < 7 ^ n → y < 7 ^ n →
        Cyc7.mul (chi7 n x y) (Cyc7.conj (chi7 n (f7Add n x hx) (f7Add n y hy))) =
        Cyc7.mul (Cyc7.conj (chi7 n hx hy)) (Cyc7.mul (chi7 n (f7Neg n hy) x) (chi7 n (f7Neg n hx) y)) := by
      intro x y _ _
      unfold chi7
      rw [Cyc7.zetaPow_conj, Cyc7.zetaPow_conj, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add,
          ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_mod (f7Dot n x y + _),
          ← Cyc7.zetaPow_mod (6 * f7Dot n hx hy + _)]
      congr 1
      rw [f7Dot_add_right, f7Dot_comm n (f7Add n x hx) y, f7Dot_add_right,
          f7Dot_comm n (f7Add n x hx) hy, f7Dot_add_right,
          f7Dot_comm n y x, f7Dot_comm n y hx, f7Dot_comm n hy x, f7Dot_comm n hy hx,
          f7Dot_comm n (f7Neg n hy) x, f7Dot_neg_right, f7Dot_comm n (f7Neg n hx) y, f7Dot_neg_right,
          f7Dot_comm n x hy, f7Dot_comm n y hx]
      omega
    rw [c7FinSum_congr (7 ^ n) (fun x hx_lt => c7FinSum_congr (7 ^ n) (fun y hy_lt => h1 x y hx_lt hy_lt))]
    have hfac : ∀ x, x < 7 ^ n →
        c7FinSum (fun y => Cyc7.mul (Cyc7.conj (chi7 n hx hy))
          (Cyc7.mul (chi7 n (f7Neg n hy) x) (chi7 n (f7Neg n hx) y))) (7 ^ n) =
        Cyc7.mul (Cyc7.conj (chi7 n hx hy))
          (Cyc7.mul (chi7 n (f7Neg n hy) x) (c7FinSum (fun y => chi7 n (f7Neg n hx) y) (7 ^ n))) := by
      intro x _
      rw [c7FinSum_mul_left, c7FinSum_mul_left]
    rw [c7FinSum_congr (7 ^ n) hfac, c7FinSum_mul_left, c7FinSum_mul_right,
        chi7_sum_single n (f7Neg n hy) (f7Neg_lt n hy),
        chi7_sum_single n (f7Neg n hx) (f7Neg_lt n hx)]
    by_cases px : hx = 0
    · by_cases py : hy = 0
      · subst px
        subst py
        have hn0 := (hneg0 0 hhx).mpr rfl
        have hchi0 : Cyc7.conj (chi7 n 0 0) = Cyc7.one := by
          unfold chi7
          rw [f7Dot_zero_left n]
          decide
        rw [hn0, hchi0, Cyc7.one_mul]
        simp only [ite_true, and_self, Cyc7.ofInt, Cyc7.mul]
        have hp : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
          rw [← Int.pow_add]
          congr 1
          omega
        simp [hp]
      · have hny : f7Neg n hy ≠ 0 := fun h => py ((hneg0 hy hhy).mp h)
        simp [px, py, hny, Cyc7.zero_mul, Cyc7.mul_zero]
    · have hnx : f7Neg n hx ≠ 0 := fun h => px ((hneg0 hx hhx).mp h)
      simp [px, hnx, Cyc7.mul_zero]
  unfold U2_2D
  have hgn : ∀ hx, hx < 7 ^ n →
      intFinSum (fun hy => Cyc7.galoisNorm (corr2D n (heisZ2 n) hx hy)) (7 ^ n) =
      if hx = 0 then 3 * (7 ^ (4 * n) : Int) else 0 := by
    intro hx hhx
    have hy_e : ∀ hy, hy < 7 ^ n →
        Cyc7.galoisNorm (corr2D n (heisZ2 n) hx hy) =
        if hy = 0 then (if hx = 0 then 3 * (7 ^ (4 * n) : Int) else 0) else 0 := by
      intro hy hhy
      rw [hcorr hx hy hhx hhy]
      by_cases px : hx = 0 <;> by_cases py : hy = 0
      · simp only [px, py, and_self, ite_true, Cyc7.galoisNorm_ofInt]
        have hp : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (4 * n) : Int) := by
          rw [← Int.pow_add]
          congr 1
          omega
        rw [hp]
      · simp [px, py, Cyc7.galoisNorm_zero]
      · simp [px, py, Cyc7.galoisNorm_zero]
      · simp [px, py, Cyc7.galoisNorm_zero]
    rw [intFinSum_congr (7 ^ n) hy_e,
        intFinSum_indicator (fun _ => if hx = 0 then 3 * (7 ^ (4 * n) : Int) else 0)
          0 (7 ^ n) (Nat.pow_pos (by omega))]
  rw [intFinSum_congr (7 ^ n) hgn,
      intFinSum_indicator (fun _ => 3 * (7 ^ (4 * n) : Int)) 0 (7 ^ n) (Nat.pow_pos (by omega))]

/-- **MAIN B20 THEOREM 3 (EXACT MAXIMAL `U^3` NORM OF `heisZ2`: `U3_2D = 3 * 7^(8*n)`)**:
    100% MAXIMAL `U^3` norm — completing the exact exponential `7^(2*n)` Host-Kra `Z_2` separation! -/
theorem heisZ2_u3_maximal (n : Nat) :
    U3_2D n (heisZ2 n) = 3 * (7 ^ (8 * n) : Int) := by
  have hd2_const : ∀ hx1 hy1 hx2 hy2 x y,
      deriv2D n (deriv2D n (heisZ2 n) hx1 hy1) hx2 hy2 x y =
      Cyc7.zetaPow (f7Dot n hx1 hy2 + f7Dot n hx2 hy1) := by
    intro hx1 hy1 hx2 hy2 x y
    unfold deriv2D heisZ2 chi7
    rw [Cyc7.conj_mul, Cyc7.zetaPow_conj, Cyc7.zetaPow_conj, Cyc7.zetaPow_conj, Cyc7.zetaPow_conj,
        ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add,
        ← Cyc7.zetaPow_mod (_ + _), ← Cyc7.zetaPow_mod (f7Dot n hx1 hy2 + _)]
    congr 1
    rw [f7Dot_add_right n (f7Add n x hx1) y hy1,
        f7Dot_comm n (f7Add n x hx1) y, f7Dot_add_right, f7Dot_comm n y x, f7Dot_comm n y hx1,
        f7Dot_comm n (f7Add n x hx1) hy1, f7Dot_add_right, f7Dot_comm n hy1 x, f7Dot_comm n hy1 hx1,
        f7Dot_add_right n (f7Add n x hx2) y hy2,
        f7Dot_comm n (f7Add n x hx2) y, f7Dot_add_right, f7Dot_comm n y x, f7Dot_comm n y hx2,
        f7Dot_comm n (f7Add n x hx2) hy2, f7Dot_add_right, f7Dot_comm n hy2 x, f7Dot_comm n hy2 hx2,
        f7Dot_add_right n (f7Add n (f7Add n x hx2) hx1) (f7Add n y hy2) hy1,
        f7Dot_add_right n (f7Add n (f7Add n x hx2) hx1) y hy2,
        f7Dot_comm n (f7Add n (f7Add n x hx2) hx1) y, f7Dot_add_right, f7Dot_add_right,
        f7Dot_comm n y x, f7Dot_comm n y hx2, f7Dot_comm n y hx1,
        f7Dot_comm n (f7Add n (f7Add n x hx2) hx1) hy2, f7Dot_add_right, f7Dot_add_right,
        f7Dot_comm n hy2 x, f7Dot_comm n hy2 hx2, f7Dot_comm n hy2 hx1,
        f7Dot_comm n (f7Add n (f7Add n x hx2) hx1) hy1, f7Dot_add_right, f7Dot_add_right,
        f7Dot_comm n hy1 x, f7Dot_comm n hy1 hx2, f7Dot_comm n hy1 hx1]
    omega
  have hgn_const : ∀ hx1 hy1 hx2 hy2,
      Cyc7.galoisNorm (corr2D n (deriv2D n (heisZ2 n) hx1 hy1) hx2 hy2) = 3 * (7 ^ (4 * n) : Int) := by
    intro hx1 hy1 hx2 hy2
    unfold corr2D
    have h1 :
        c7FinSum (fun x => c7FinSum (fun y => deriv2D n (deriv2D n (heisZ2 n) hx1 hy1) hx2 hy2 x y) (7 ^ n)) (7 ^ n) =
        Cyc7.mul (Cyc7.zetaPow (f7Dot n hx1 hy2 + f7Dot n hx2 hy1)) (Cyc7.ofInt (7 ^ (2 * n) : Int)) := by
      have hc : ∀ x, x < 7 ^ n →
          c7FinSum (fun y => deriv2D n (deriv2D n (heisZ2 n) hx1 hy1) hx2 hy2 x y) (7 ^ n) =
          Cyc7.mul (Cyc7.zetaPow (f7Dot n hx1 hy2 + f7Dot n hx2 hy1)) (Cyc7.ofInt (7 ^ n : Int)) := by
        intro x _
        rw [c7FinSum_congr (7 ^ n) (fun y _ => by rw [hd2_const, ← Cyc7.mul_one (Cyc7.zetaPow _)]),
            c7FinSum_mul_left, c7FinSum_const_one, natCast_seven_pow]
      rw [c7FinSum_congr (7 ^ n) hc]
      have hconst : ∀ m,
          c7FinSum (fun _ => Cyc7.mul (Cyc7.zetaPow (f7Dot n hx1 hy2 + f7Dot n hx2 hy1)) (Cyc7.ofInt (7 ^ n : Int))) m =
          Cyc7.mul (Cyc7.zetaPow (f7Dot n hx1 hy2 + f7Dot n hx2 hy1)) (Cyc7.ofInt ((m : Int) * (7 ^ n : Int))) := by
        intro m
        induction m with
        | zero =>
          simp only [c7FinSum, Int.natCast_zero, Int.zero_mul]
          exact (Cyc7.mul_zero _).symm
        | succ q ih =>
          simp only [c7FinSum, ih, ← Cyc7.mul_add]
          congr 1
          simp [Cyc7.ofInt, Cyc7.add]
          grind
      rw [hconst (7 ^ n), natCast_seven_pow]
      have hp : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
        rw [← Int.pow_add]
        congr 1
        omega
      rw [hp]
    rw [h1, Cyc7.galoisNorm_mul_zetaPow, Cyc7.galoisNorm_ofInt]
    have hp : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (4 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hp]
  unfold U3_2D U2_2D
  simp only [hgn_const, intFinSum_const, natCast_seven_pow]
  have hp : (7 ^ n : Int) * ((7 ^ n : Int) * ((7 ^ n : Int) * ((7 ^ n : Int) * (3 * (7 ^ (4 * n) : Int))))) =
            3 * (7 ^ (8 * n) : Int) := by
    have h4 : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (4 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    have h8 : (7 ^ (4 * n) : Int) * (7 ^ (4 * n) : Int) = (7 ^ (8 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    grind
  exact hp

/-- Baseline constant-1 `U^2` energy on `F_7^n × F_7^n`: `U2_2D n 1 = 3 * 7^(6*n)`. -/
theorem constOne_u2_eq (n : Nat) :
    U2_2D n (fun _ _ => Cyc7.one) = 3 * (7 ^ (6 * n) : Int) := by
  have hcorr : ∀ hx hy, corr2D n (fun _ _ => Cyc7.one) hx hy = Cyc7.ofInt (7 ^ (2 * n) : Int) := by
    intro hx hy
    unfold corr2D deriv2D
    have h1 : Cyc7.mul Cyc7.one (Cyc7.conj Cyc7.one) = Cyc7.one := by decide
    simp only [h1, c7FinSum_const_one, natCast_seven_pow]
    have hconst : ∀ m, c7FinSum (fun _ => Cyc7.ofInt (7 ^ n : Int)) m =
        Cyc7.ofInt ((m : Int) * (7 ^ n : Int)) := by
      intro m
      induction m with
      | zero => simp [c7FinSum, Cyc7.ofInt, Cyc7.zero]
      | succ q ih =>
        rw [c7FinSum, ih]
        simp only [Cyc7.ofInt, Cyc7.add]
        congr 1
        grind
    rw [hconst (7 ^ n), natCast_seven_pow]
    have hp : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hp]
  unfold U2_2D
  simp only [hcorr, Cyc7.galoisNorm_ofInt, intFinSum_const, natCast_seven_pow]
  have h2 : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (4 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have h6 : (7 ^ n : Int) * ((7 ^ n : Int) * (3 * (7 ^ (4 * n) : Int))) = 3 * (7 ^ (6 * n) : Int) := by
    have hsum : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ (4 * n) : Int) = (7 ^ (6 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    grind
  rw [h2, h6]

/-- Baseline constant-1 `U^3` energy on `F_7^n × F_7^n`: `U3_2D n 1 = 3 * 7^(8*n)`. -/
theorem constOne_u3_eq (n : Nat) :
    U3_2D n (fun _ _ => Cyc7.one) = 3 * (7 ^ (8 * n) : Int) := by
  have hd : ∀ hx1 hy1, deriv2D n (fun _ _ => Cyc7.one) hx1 hy1 = fun _ _ => Cyc7.one := by
    intro hx1 hy1
    funext x y
    unfold deriv2D
    exact (by decide : Cyc7.mul Cyc7.one (Cyc7.conj Cyc7.one) = Cyc7.one)
  unfold U3_2D
  simp only [hd, constOne_u2_eq, intFinSum_const, natCast_seven_pow]
  have h8 : (7 ^ n : Int) * ((7 ^ n : Int) * (3 * (7 ^ (6 * n) : Int))) = 3 * (7 ^ (8 * n) : Int) := by
    have hsum : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ (6 * n) : Int) = (7 ^ (8 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    grind
  exact h8

/-- Exact `7^(2*n)` Host-Kra `Z_2` separation summary comparing `heisZ2 n` directly to `1`:
    `heisZ2 n` has `U^2` energy suppressed by exactly `7^(2*n)` relative to `1`, while its
    `U^3` energy equals that of `1`. -/
theorem heisZ2_u2_u3_separation (n : Nat) :
    U2_2D n (heisZ2 n) * (7 ^ (2 * n) : Int) = U2_2D n (fun _ _ => Cyc7.one) ∧
    U3_2D n (heisZ2 n) = U3_2D n (fun _ _ => Cyc7.one) := by
  rw [heisZ2_u2_minimal, constOne_u2_eq, heisZ2_u3_maximal, constOne_u3_eq]
  refine ⟨?_, rfl⟩
  have h6 : (7 ^ (4 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (6 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  grind

end Erdos142.HostKraZ2NilFactor
