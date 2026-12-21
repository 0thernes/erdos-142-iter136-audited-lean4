set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M019 — Exact Meshulam Quantitative Roth Bound on `F_3^n` over `Z[ω]`

- **Original atlas filename:** `F3_Exact_Meshulam_Roth.lean`
- **Namespace:** `Erdos142.MeshulamF3`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to Lean 4 tactic/syntax issues (unreduced struct projections in
`omega`, nonlinear mod-3 arithmetic, `let`-binding opacity, single-line semicolon
parsing, an unfinished proof stub `nlinarith_not_used` in `meshulam_aux_ineqs`,
a stray identifier `hat3_aux :` in `hat3_eq_fibers`, and Lean 4.36 API name
`Int.ofNat_pos`). No mathematical defects were found in any of the 69 original
theorem statements. All 69 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, accompanied by a concrete non-vacuity
witness (`nonvacuity_capset_f3_2`) exhibiting a 4-element cap set in `F_3^2`.

**Exact formal boundary:** This module formalizes from scratch in pure integer and
Eisenstein-integer (`Z[ω]`, `ω^2 + ω + 1 = 0`) arithmetic: (1) the exact ring and
norm properties of `Z[ω]`, including the sharp 3-fiber hyperplane norm inequality;
(2) base-3 vector-space arithmetic, character orthogonality, Parseval's identity,
and the exact cubic Fourier identity `∑_γ hat(1_A)(γ)^3 = 3^n * |A|` for cap sets
on `F_3^n`; (3) affine hyperplane slicing via trit insertion/removal; and (4) the
full inductive proof of Meshulam's quantitative cap-set bound `(n + 1) * |A| <= 2 * 3^n`
for every dimension `n : Nat` and every 3-AP-free subset `A ⊆ F_3^n`. This formalizes
Meshulam's classical 1995 `F_3^n` cap-set theorem only; it does not formalize the
Ellenberg-Gijswijt exponential bound or integer-setting `r_3(N)` bounds.
-/

namespace Erdos142.MeshulamF3

/-! ### Part 1: Exact Eisenstein Integer Ring `Z[ω]` (`ω^2 + ω + 1 = 0`) -/

/-- Eisenstein integer `a + b * ω` where `ω^2 + ω + 1 = 0`. -/
structure Eis where
  a : Int
  b : Int
  deriving DecidableEq

namespace Eis

def zero : Eis := ⟨0, 0⟩
def one  : Eis := ⟨1, 0⟩
def om   : Eis := ⟨0, 1⟩
def om2  : Eis := ⟨-1, -1⟩

def add (z1 z2 : Eis) : Eis := ⟨z1.a + z2.a, z1.b + z2.b⟩
def sub (z1 z2 : Eis) : Eis := ⟨z1.a - z2.a, z1.b - z2.b⟩
def neg (z : Eis) : Eis := ⟨-z.a, -z.b⟩

def mul (z1 z2 : Eis) : Eis :=
  ⟨z1.a * z2.a - z1.b * z2.b, z1.a * z2.b + z1.b * z2.a - z1.b * z2.b⟩

def conj (z : Eis) : Eis := ⟨z.a - z.b, -z.b⟩
def smul (c : Int) (z : Eis) : Eis := ⟨c * z.a, c * z.b⟩

/-- Exact squared modulus `|a + b*ω|^2 = a^2 - a*b + b^2 >= 0`. -/
def norm (z : Eis) : Int := z.a * z.a - z.a * z.b + z.b * z.b

/-- Exact doubled real part `2 * Re(a + b*ω) = 2*a - b`. -/
def twoRe (z : Eis) : Int := 2 * z.a - z.b

theorem add_zero (z : Eis) : add z zero = z := by
  cases z
  simp [add, zero]

theorem zero_add (z : Eis) : add zero z = z := by
  cases z
  simp [add, zero]

theorem add_comm (z1 z2 : Eis) : add z1 z2 = add z2 z1 := by
  cases z1
  cases z2
  simp [add]
  constructor <;> omega

theorem add_assoc (z1 z2 z3 : Eis) : add (add z1 z2) z3 = add z1 (add z2 z3) := by
  cases z1
  cases z2
  cases z3
  simp [add]
  constructor <;> omega

theorem mul_zero (z : Eis) : mul z zero = zero := by
  cases z
  simp [mul, zero]

theorem zero_mul (z : Eis) : mul zero z = zero := by
  cases z
  simp [mul, zero]

theorem mul_one (z : Eis) : mul z one = z := by
  cases z
  simp [mul, one]

theorem one_mul (z : Eis) : mul one z = z := by
  cases z
  simp [mul, one]

theorem mul_comm (z1 z2 : Eis) : mul z1 z2 = mul z2 z1 := by
  cases z1
  cases z2
  simp [mul]
  constructor <;> grind

theorem mul_assoc (z1 z2 z3 : Eis) : mul (mul z1 z2) z3 = mul z1 (mul z2 z3) := by
  cases z1
  cases z2
  cases z3
  simp [mul]
  constructor <;> grind

theorem mul_add (z1 z2 z3 : Eis) : mul z1 (add z2 z3) = add (mul z1 z2) (mul z1 z3) := by
  cases z1
  cases z2
  cases z3
  simp [mul, add]
  constructor <;> grind

theorem add_mul (z1 z2 z3 : Eis) : mul (add z1 z2) z3 = add (mul z1 z3) (mul z2 z3) := by
  cases z1
  cases z2
  cases z3
  simp [mul, add]
  constructor <;> grind

theorem mul_conj (z : Eis) : mul z (conj z) = ⟨norm z, 0⟩ := by
  cases z
  simp [mul, conj, norm]
  constructor <;> grind

theorem norm_mul (z1 z2 : Eis) : norm (mul z1 z2) = norm z1 * norm z2 := by
  cases z1
  cases z2
  simp [mul, norm]
  grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem norm_nonneg (z : Eis) : 0 <= norm z := by
  cases z with
  | mk a b =>
    dsimp only [norm]
    have h1 := int_sq_nonneg (2 * a - b)
    have h2 := int_sq_nonneg b
    have hid : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
    omega

theorem twoRe_sq_le_4norm (z : Eis) : twoRe z * twoRe z <= 4 * norm z := by
  cases z with
  | mk a b =>
    dsimp only [twoRe, norm]
    have h2 := int_sq_nonneg b
    have hid : 4 * (a * a - a * b + b * b) - (2 * a - b) * (2 * a - b) = 3 * (b * b) := by grind
    omega

theorem twoRe_add (z1 z2 : Eis) : twoRe (add z1 z2) = twoRe z1 + twoRe z2 := by
  cases z1
  cases z2
  simp [twoRe, add]
  omega

theorem conj_add (z1 z2 : Eis) : conj (add z1 z2) = add (conj z1) (conj z2) := by
  cases z1
  cases z2
  simp [conj, add]
  omega

theorem conj_mul (z1 z2 : Eis) : conj (mul z1 z2) = mul (conj z1) (conj z2) := by
  cases z1
  cases z2
  simp [conj, mul]
  constructor <;> grind

def cube (z : Eis) : Eis := mul (mul z z) z

theorem twoRe_cube_sq_le (z : Eis) :
    twoRe (cube z) * twoRe (cube z) <= 4 * (norm z * norm z * norm z) := by
  have h1 := twoRe_sq_le_4norm (cube z)
  have h2 : norm (cube z) = norm z * norm z * norm z := by
    unfold cube
    rw [norm_mul, norm_mul]
  rw [h2] at h1
  exact h1

/-- Exact Sharp Eisenstein Hyperplane Inequality:
    For ANY `c0, c1, c2, M : Int` with `c0 <= M`, `c1 <= M`, `c2 <= M`:
      `norm (c0 + c1*ω + c2*ω²) <= (3 * M - (c0 + c1 + c2))^2`. -/
theorem hyperplane_norm_le (c0 c1 c2 M : Int)
    (h0 : c0 <= M) (h1 : c1 <= M) (h2 : c2 <= M) :
    norm ⟨c0 - c2, c1 - c2⟩ <= (3 * M - (c0 + c1 + c2)) * (3 * M - (c0 + c1 + c2)) := by
  dsimp only [norm]
  have hd01 : 0 <= (M - c0) * (M - c1) := Int.mul_nonneg (by omega) (by omega)
  have hd12 : 0 <= (M - c1) * (M - c2) := Int.mul_nonneg (by omega) (by omega)
  have hd20 : 0 <= (M - c2) * (M - c0) := Int.mul_nonneg (by omega) (by omega)
  have hid :
      (3 * M - (c0 + c1 + c2)) * (3 * M - (c0 + c1 + c2)) -
      ((c0 - c2) * (c0 - c2) - (c0 - c2) * (c1 - c2) + (c1 - c2) * (c1 - c2)) =
      3 * ((M - c0) * (M - c1) + (M - c1) * (M - c2) + (M - c2) * (M - c0)) := by grind
  omega

end Eis

/-! ### Part 2: Finite Sums over `Int` and `Eis` + Zero-Sqrt Cross-Term Squaring -/

def indInt (b : Bool) : Int := if b then 1 else 0

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def eisFinSum (f : Nat → Eis) : Nat → Eis
  | 0 => Eis.zero
  | k + 1 => Eis.add (eisFinSum f k) (f k)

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

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem eisFinSum_congr {f g : Nat → Eis} :
    ∀ k, (∀ i, i < k → f i = g i) → eisFinSum f k = eisFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [eisFinSum]
    rw [eisFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem eisFinSum_zero : ∀ k, eisFinSum (fun _ => Eis.zero) k = Eis.zero
  | 0 => rfl
  | k + 1 => by simp [eisFinSum, eisFinSum_zero k, Eis.add_zero]

theorem eisFinSum_add (f g : Nat → Eis) :
    ∀ k, eisFinSum (fun i => Eis.add (f i) (g i)) k = Eis.add (eisFinSum f k) (eisFinSum g k)
  | 0 => by simp [eisFinSum, Eis.add_zero]
  | k + 1 => by
    simp only [eisFinSum]
    rw [eisFinSum_add f g k]
    cases eisFinSum f k
    cases eisFinSum g k
    cases f k
    cases g k
    simp [Eis.add]
    constructor <;> omega

theorem eisFinSum_mul_left (c : Eis) (f : Nat → Eis) :
    ∀ k, eisFinSum (fun i => Eis.mul c (f i)) k = Eis.mul c (eisFinSum f k)
  | 0 => by simp [eisFinSum, Eis.mul_zero]
  | k + 1 => by
    simp only [eisFinSum]
    rw [eisFinSum_mul_left c f k, Eis.mul_add]

theorem eisFinSum_mul_right (c : Eis) (f : Nat → Eis) :
    ∀ k, eisFinSum (fun i => Eis.mul (f i) c) k = Eis.mul (eisFinSum f k) c
  | 0 => by simp [eisFinSum, Eis.zero_mul]
  | k + 1 => by
    simp only [eisFinSum]
    rw [eisFinSum_mul_right c f k, Eis.add_mul]

theorem eisFinSum_conj (f : Nat → Eis) :
    ∀ k, Eis.conj (eisFinSum f k) = eisFinSum (fun i => Eis.conj (f i)) k
  | 0 => by simp [eisFinSum, Eis.conj, Eis.zero]
  | k + 1 => by
    simp only [eisFinSum]
    rw [Eis.conj_add, eisFinSum_conj f k]

theorem eisFinSum_twoRe (f : Nat → Eis) :
    ∀ k, Eis.twoRe (eisFinSum f k) = intFinSum (fun i => Eis.twoRe (f i)) k
  | 0 => by simp [eisFinSum, intFinSum, Eis.twoRe, Eis.zero]
  | k + 1 => by
    simp only [eisFinSum, intFinSum]
    rw [Eis.twoRe_add, eisFinSum_twoRe f k]

theorem eisFinSum_swap (F : Nat → Nat → Eis) :
    ∀ m k, eisFinSum (fun i => eisFinSum (fun j => F i j) k) m =
           eisFinSum (fun j => eisFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [eisFinSum]
    rw [eisFinSum_zero]
  | m + 1, k => by
    simp only [eisFinSum]
    rw [eisFinSum_swap F m k, eisFinSum_add (fun j => eisFinSum (fun i => F i j) m) (fun j => F m j) k]

private theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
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

private theorem eisFinSum_indicator (g : Nat → Eis) (x0 : Nat) :
    ∀ M, x0 < M → eisFinSum (fun i => if i = x0 then g i else Eis.zero) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [eisFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : eisFinSum (fun i => if i = M then g i else Eis.zero) M = Eis.zero := by
        calc eisFinSum (fun i => if i = M then g i else Eis.zero) M
            = eisFinSum (fun _ => Eis.zero) M := eisFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = Eis.zero := eisFinSum_zero M
      simp [hz, Eis.zero_add]
    · simp [heq, eisFinSum_indicator g x0 M (by omega), Eis.add_zero]

/-- **ZERO-SQRT CROSS-TERM SQUARING LEMMA OVER `Int`**:
    If `∀ i < k, (u i)^2 <= B * (v i)^2` (`0 <= B`, `0 <= v i`), then `(∑ u i)^2 <= B * (∑ v i)^2`! -/
theorem int_le_of_sq_le_sq {x y : Int} (hy : 0 <= y) (hsq : x * x <= y * y) : x <= y := by
  by_cases h : x <= y
  · exact h
  · exfalso
    have hgt : y < x := by omega
    have hmul : y * y < x * x := by
      have h1 : y * y <= y * x := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hy
      have h2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hgt (by omega)
      omega
    omega

theorem sq_sum_le_of_sq_le (u v : Nat → Int) (B : Int) (hB : 0 <= B) :
    ∀ k, (∀ i, i < k → 0 <= v i) → (∀ i, i < k → u i * u i <= B * (v i * v i)) →
      intFinSum u k * intFinSum u k <= B * (intFinSum v k * intFinSum v k)
  | 0, _, _ => by simp [intFinSum]
  | k + 1, hv, huv => by
    have ih := sq_sum_le_of_sq_le u v B hB k
      (fun i hi => hv i (Nat.lt_succ_of_lt hi)) (fun i hi => huv i (Nat.lt_succ_of_lt hi))
    have hlast := huv k (Nat.lt_succ_self k)
    have hvk := hv k (Nat.lt_succ_self k)
    have hsum_v_nn : 0 <= intFinSum v k := by
      rw [← intFinSum_zero k]
      exact intFinSum_mono k (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    -- Cross term: `u k * (∑ u i) <= B * v k * (∑ v i)` via squaring both sides
    have hcross : u k * intFinSum u k <= B * (v k * intFinSum v k) := by
      apply int_le_of_sq_le_sq (Int.mul_nonneg hB (Int.mul_nonneg hvk hsum_v_nn))
      have hsq_l : (u k * intFinSum u k) * (u k * intFinSum u k) =
                   (u k * u k) * (intFinSum u k * intFinSum u k) := by grind
      have hsq_r : (B * (v k * intFinSum v k)) * (B * (v k * intFinSum v k)) =
                   (B * (v k * v k)) * (B * (intFinSum v k * intFinSum v k)) := by grind
      rw [hsq_l, hsq_r]
      exact Int.mul_le_mul hlast ih (Eis.int_sq_nonneg _) (Int.mul_nonneg hB (Eis.int_sq_nonneg _))
    simp only [intFinSum]
    have hl : (intFinSum u k + u k) * (intFinSum u k + u k) =
              intFinSum u k * intFinSum u k + 2 * (u k * intFinSum u k) + u k * u k := by grind
    have hr : B * ((intFinSum v k + v k) * (intFinSum v k + v k)) =
              B * (intFinSum v k * intFinSum v k) + 2 * (B * (v k * intFinSum v k)) +
              B * (v k * v k) := by grind
    rw [hl, hr]
    omega

/-! ### Part 3: Base-3 Vector Space `F_3^n`, Characters & Eisenstein Fourier Analysis -/

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)

def f3Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 3) * (x % 3) + f3Dot n (a / 3) (x / 3)) % 3

def omPow (r : Nat) : Eis :=
  match r % 3 with
  | 0 => Eis.one
  | 1 => Eis.om
  | _ => Eis.om2

def chi3 (n a x : Nat) : Eis := omPow (f3Dot n a x)

private theorem f3Dot_lt : ∀ n a x, f3Dot n a x < 3
  | 0, _, _ => by simp [f3Dot]
  | n + 1, a, x => by
    simp only [f3Dot]
    exact Nat.mod_lt _ (by omega)

theorem omPow_add (r1 r2 : Nat) : omPow (r1 + r2) = Eis.mul (omPow r1) (omPow r2) := by
  unfold omPow
  have h1 : r1 % 3 = 0 ∨ r1 % 3 = 1 ∨ r1 % 3 = 2 := by omega
  have h2 : r2 % 3 = 0 ∨ r2 % 3 = 1 ∨ r2 % 3 = 2 := by omega
  rw [Nat.add_mod]
  match h1, h2 with
  | Or.inl a, Or.inl b => simp [a, b, Eis.mul, Eis.one]
  | Or.inl a, Or.inr (Or.inl b) => simp [a, b, Eis.mul, Eis.one, Eis.om]
  | Or.inl a, Or.inr (Or.inr b) => simp [a, b, Eis.mul, Eis.one, Eis.om2]
  | Or.inr (Or.inl a), Or.inl b => simp [a, b, Eis.mul, Eis.one, Eis.om]
  | Or.inr (Or.inl a), Or.inr (Or.inl b) => simp [a, b, Eis.mul, Eis.om, Eis.om2]
  | Or.inr (Or.inl a), Or.inr (Or.inr b) => simp [a, b, Eis.mul, Eis.om, Eis.om2, Eis.one]
  | Or.inr (Or.inr a), Or.inl b => simp [a, b, Eis.mul, Eis.one, Eis.om2]
  | Or.inr (Or.inr a), Or.inr (Or.inl b) => simp [a, b, Eis.mul, Eis.om, Eis.om2, Eis.one]
  | Or.inr (Or.inr a), Or.inr (Or.inr b) => simp [a, b, Eis.mul, Eis.om, Eis.om2]

theorem omPow_mod (r : Nat) : omPow (r % 3) = omPow r := by
  unfold omPow
  simp

theorem omPow_conj (r : Nat) : Eis.conj (omPow r) = omPow (2 * r) := by
  unfold omPow
  have h : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  match h with
  | Or.inl h0 =>
    have h2 : (2 * r) % 3 = 0 := by omega
    simp [h0, h2, Eis.conj, Eis.one]
  | Or.inr (Or.inl h1) =>
    have h2 : (2 * r) % 3 = 2 := by omega
    simp [h1, h2, Eis.conj, Eis.om, Eis.om2]
  | Or.inr (Or.inr h2) =>
    have h4 : (2 * r) % 3 = 1 := by omega
    simp [h2, h4, Eis.conj, Eis.om, Eis.om2]

theorem f3Add_lt : ∀ n x y, f3Add n x y < 3 ^ n
  | 0, _, _ => by simp [f3Add]
  | n + 1, x, y => by
    simp only [f3Add, Nat.pow_succ]
    have ih := f3Add_lt n (x / 3) (y / 3)
    omega

theorem f3Add_self3 : ∀ n x, f3Add n (f3Add n x x) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f3Add]
    have hm : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) % 3 = (x % 3 + x % 3) % 3 := by omega
    have hd : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) / 3 = f3Add n (x / 3) (x / 3) := by omega
    rw [hm, hd, f3Add_self3 n (x / 3)]
    have h0 : ((x % 3 + x % 3) % 3 + x % 3) % 3 = 0 := by omega
    rw [h0]

theorem f3Dot_add_right : ∀ n a x y, f3Dot n a (f3Add n x y) = (f3Dot n a x + f3Dot n a y) % 3
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f3Add, f3Dot]
    have hm : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by omega
    have hd : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) / 3 = f3Add n (x / 3) (y / 3) := by omega
    rw [hm, hd, f3Dot_add_right n (a / 3) (x / 3) (y / 3)]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha with ha0 | ha1 | ha2
    · rw [ha0]
      omega
    · rw [ha1]
      omega
    · rw [ha2]
      omega

theorem f3Dot_comm : ∀ n a x, f3Dot n a x = f3Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f3Dot]
    rw [f3Dot_comm n (a / 3) (x / 3), Nat.mul_comm (a % 3) (x % 3)]

theorem f3Dot_zero_left : ∀ n x, f3Dot n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by simp [f3Dot, f3Dot_zero_left n (x / 3)]

theorem chi3_add_right (n a x y : Nat) :
    chi3 n a (f3Add n x y) = Eis.mul (chi3 n a x) (chi3 n a y) := by
  unfold chi3
  rw [f3Dot_add_right, omPow_mod, omPow_add]

theorem chi3_zero_left (n x : Nat) : chi3 n 0 x = Eis.one := by
  unfold chi3
  rw [f3Dot_zero_left]
  rfl

theorem chi3_conj (n a x : Nat) : Eis.conj (chi3 n a x) = chi3 n a (f3Add n x x) := by
  unfold chi3
  rw [f3Dot_add_right, omPow_mod, omPow_conj]
  have h2 : 2 * f3Dot n a x = f3Dot n a x + f3Dot n a x := by omega
  rw [h2]

theorem eisFinSum_mod3_split (f : Nat → Eis) :
    ∀ m, eisFinSum f (3 * m) =
         Eis.add (Eis.add (eisFinSum (fun i => f (3 * i)) m)
                          (eisFinSum (fun i => f (3 * i + 1)) m))
                          (eisFinSum (fun i => f (3 * i + 2)) m)
  | 0 => by simp [eisFinSum, Eis.add_zero]
  | m + 1 => by
    have h1 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [h1]
    simp only [eisFinSum]
    rw [eisFinSum_mod3_split f m]
    cases eisFinSum (fun i => f (3 * i)) m
    cases eisFinSum (fun i => f (3 * i + 1)) m
    cases eisFinSum (fun i => f (3 * i + 2)) m
    cases f (3 * m)
    cases f (3 * m + 1)
    cases f (3 * m + 2)
    simp [Eis.add]
    constructor <;> omega

theorem chi3_sum_single :
    ∀ n x, x < 3 ^ n →
      eisFinSum (fun gam => chi3 n gam x) (3 ^ n) =
        if x = 0 then ⟨(3 ^ n : Int), 0⟩ else Eis.zero
  | 0, x, hx => by
    have h0 : x = 0 := by
      simp at hx
      omega
    subst h0
    simp [eisFinSum, chi3, f3Dot, omPow, Eis.zero_add, Eis.one]
  | n + 1, x, hx => by
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h3, eisFinSum_mod3_split]
    have hx3 : x / 3 < 3 ^ n := by
      rw [Nat.pow_succ] at hx
      omega
    have hsplit : ∀ r, r < 3 → ∀ i, i < 3 ^ n →
        chi3 (n + 1) (3 * i + r) x = Eis.mul (omPow (r * (x % 3))) (chi3 n i (x / 3)) := by
      intro r hr i _
      unfold chi3
      simp only [f3Dot]
      have hm : (3 * i + r) % 3 = r := by omega
      have hd : (3 * i + r) / 3 = i := by omega
      rw [hm, hd, omPow_mod, omPow_add]
    have hsplit0 : ∀ i, i < 3 ^ n →
        chi3 (n + 1) (3 * i) x = Eis.mul (omPow (0 * (x % 3))) (chi3 n i (x / 3)) :=
      fun i hi => by simpa using hsplit 0 (by omega) i hi
    rw [eisFinSum_congr (3 ^ n) hsplit0,
        eisFinSum_congr (3 ^ n) (hsplit 1 (by omega)),
        eisFinSum_congr (3 ^ n) (hsplit 2 (by omega)),
        eisFinSum_mul_left, eisFinSum_mul_left, eisFinSum_mul_left,
        chi3_sum_single n (x / 3) hx3]
    have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    match hxm with
    | Or.inl h0 =>
      rw [h0]
      simp only [Nat.mul_zero, omPow, Eis.one_mul]
      by_cases hxd : x / 3 = 0
      · have hx0 : x = 0 := by omega
        simp only [hx0, ite_true, Eis.add, Int.add_zero]
        have hp : (3 ^ n : Int) + (3 ^ n : Int) + (3 ^ n : Int) = (3 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        rw [hp]
      · have hxn : x ≠ 0 := by omega
        simp [hxn, hxd, Eis.add, Eis.zero]
    | Or.inr (Or.inl h1) =>
      have hxn : x ≠ 0 := by omega
      rw [h1]
      simp only [hxn, ite_false]
      rw [← Eis.add_mul, ← Eis.add_mul]
      have hzero_om : Eis.add (Eis.add (omPow 0) (omPow 1)) (omPow 2) = Eis.zero := by decide
      rw [hzero_om, Eis.zero_mul]
    | Or.inr (Or.inr h2) =>
      have hxn : x ≠ 0 := by omega
      rw [h2]
      simp only [hxn, ite_false]
      rw [← Eis.add_mul, ← Eis.add_mul]
      have hzero_om : Eis.add (Eis.add (omPow 0) (omPow 2)) (omPow 4) = Eis.zero := by decide
      rw [hzero_om, Eis.zero_mul]

/-- Exact Eisenstein Fourier transform of indicator `A : Nat → Bool` on `F_3^n`. -/
def hat3 (n : Nat) (A : Nat → Bool) (gam : Nat) : Eis :=
  eisFinSum (fun x => if A x then chi3 n gam x else Eis.zero) (3 ^ n)

def setCardInt (M : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun x => indInt (A x)) M

theorem hat3_zero (n : Nat) (A : Nat → Bool) : hat3 n A 0 = ⟨setCardInt (3 ^ n) A, 0⟩ := by
  unfold hat3 setCardInt
  have haux : ∀ k, eisFinSum (fun x => if A x then chi3 n 0 x else Eis.zero) k =
                   ⟨intFinSum (fun x => indInt (A x)) k, 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [eisFinSum, intFinSum]
      rw [ih, chi3_zero_left]
      cases A m <;> simp [indInt, Eis.add, Eis.one, Eis.zero]
  exact haux (3 ^ n)

/-- **EXACT EISENSTEIN PARSEVAL IDENTITY ON `F_3^n`**:
    `∑_{γ < 3^n} norm(hat3 n A γ) = 3^n * |A|`. -/
theorem f3_parseval (n : Nat) (A : Nat → Bool) :
    intFinSum (fun gam => Eis.norm (hat3 n A gam)) (3 ^ n) = (3 ^ n : Int) * setCardInt (3 ^ n) A := by
  have hsum_eis : eisFinSum (fun gam => Eis.mul (hat3 n A gam) (Eis.conj (hat3 n A gam))) (3 ^ n) =
                  ⟨(3 ^ n : Int) * setCardInt (3 ^ n) A, 0⟩ := by
    have hexp : ∀ gam, gam < 3 ^ n →
        Eis.mul (hat3 n A gam) (Eis.conj (hat3 n A gam)) =
        eisFinSum (fun x => eisFinSum (fun y =>
          if A x && A y then chi3 n gam (f3Add n x (f3Add n y y)) else Eis.zero) (3 ^ n)) (3 ^ n) := by
      intro gam _
      unfold hat3
      rw [eisFinSum_conj, ← eisFinSum_mul_right]
      apply eisFinSum_congr (3 ^ n)
      intro x _
      rw [← eisFinSum_mul_left]
      apply eisFinSum_congr (3 ^ n)
      intro y _
      cases A x <;> cases A y
      · simp [Eis.zero_mul]
      · simp [Eis.zero_mul]
      · have hcz : Eis.conj Eis.zero = Eis.zero := rfl
        simp [hcz, Eis.mul_zero]
      · simp [chi3_conj, chi3_add_right]
    rw [eisFinSum_congr (3 ^ n) hexp, eisFinSum_swap]
    have hsw : ∀ x, x < 3 ^ n →
        eisFinSum (fun gam => eisFinSum (fun y =>
          if A x && A y then chi3 n gam (f3Add n x (f3Add n y y)) else Eis.zero) (3 ^ n)) (3 ^ n) =
        eisFinSum (fun y => eisFinSum (fun gam =>
          if A x && A y then chi3 n gam (f3Add n x (f3Add n y y)) else Eis.zero) (3 ^ n)) (3 ^ n) :=
      fun x _ => eisFinSum_swap _ (3 ^ n) (3 ^ n)
    rw [eisFinSum_congr (3 ^ n) hsw]
    have hdiag : ∀ x, x < 3 ^ n →
        eisFinSum (fun y => eisFinSum (fun gam =>
          if A x && A y then chi3 n gam (f3Add n x (f3Add n y y)) else Eis.zero) (3 ^ n)) (3 ^ n) =
        if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero := by
      intro x hx
      have hzero_iff : ∀ y, y < 3 ^ n → (f3Add n x (f3Add n y y) = 0 ↔ y = x) := by
        intro y hy
        constructor
        · intro hz
          have haux : ∀ m u v, u < 3 ^ m → v < 3 ^ m → f3Add m u (f3Add m v v) = 0 → v = u := by
            intro m
            induction m with
            | zero =>
              intro u v hu hv _
              simp at hu hv
              omega
            | succ k ihk =>
              intro u v hu hv h0
              simp only [f3Add] at h0
              have hm : ((v % 3 + v % 3) % 3 + 3 * f3Add k (v / 3) (v / 3)) % 3 = (v % 3 + v % 3) % 3 := by omega
              have hd : ((v % 3 + v % 3) % 3 + 3 * f3Add k (v / 3) (v / 3)) / 3 = f3Add k (v / 3) (v / 3) := by omega
              rw [hm, hd] at h0
              have hu3 : u / 3 < 3 ^ k := by
                rw [Nat.pow_succ] at hu
                omega
              have hv3 : v / 3 < 3 ^ k := by
                rw [Nat.pow_succ] at hv
                omega
              have hdiv_eq : v / 3 = u / 3 := ihk (u / 3) (v / 3) hu3 hv3 (by omega)
              have hmod_eq : v % 3 = u % 3 := by omega
              omega
          exact haux n x y hx hy hz
        · intro heq
          subst heq
          rw [← f3Add_self3 n y]
          have hcomm : ∀ m u v, f3Add m u v = f3Add m v u := by
            intro m
            induction m with
            | zero =>
              intro _ _
              rfl
            | succ k ihk =>
              intro u v
              simp only [f3Add]
              rw [Nat.add_comm (u % 3) (v % 3), ihk]
          exact hcomm n y (f3Add n y y)
      have hinner_y : ∀ y, y < 3 ^ n →
          eisFinSum (fun gam => if A x && A y then chi3 n gam (f3Add n x (f3Add n y y)) else Eis.zero) (3 ^ n) =
          if y = x then (if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) else Eis.zero := by
        intro y hy
        cases hAx : A x
        · simp [eisFinSum_zero]
        · cases hAy : A y
          · simp [eisFinSum_zero]
            by_cases heq : y = x
            · subst heq
              rw [hAx] at hAy
              contradiction
            · simp [heq]
          · simp only [Bool.and_self, ite_true]
            rw [chi3_sum_single n (f3Add n x (f3Add n y y)) (f3Add_lt n _ _)]
            by_cases heq : y = x
            · have hz := (hzero_iff y hy).mpr heq
              simp only [hz, ite_true]
              simp only [heq, ite_true]
            · have hnz : f3Add n x (f3Add n y y) ≠ 0 := fun hz => heq ((hzero_iff y hy).mp hz)
              simp only [hnz, ite_false]
              simp only [heq, ite_false]
      rw [eisFinSum_congr (3 ^ n) hinner_y]
      exact eisFinSum_indicator (fun _ => if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) x (3 ^ n) hx
    rw [eisFinSum_congr (3 ^ n) hdiag]
    unfold setCardInt
    have hfin : ∀ k, eisFinSum (fun x => if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) k =
                     ⟨(3 ^ n : Int) * intFinSum (fun x => indInt (A x)) k, 0⟩ := by
      intro k
      induction k with
      | zero => simp [eisFinSum, intFinSum, Eis.zero]
      | succ m ihm =>
        simp only [eisFinSum, intFinSum]
        rw [ihm]
        cases A m <;> simp [indInt, Eis.add, Eis.zero] <;> grind
    exact hfin (3 ^ n)
  have hlhs_a : (eisFinSum (fun gam => Eis.mul (hat3 n A gam) (Eis.conj (hat3 n A gam))) (3 ^ n)).a =
                intFinSum (fun gam => Eis.norm (hat3 n A gam)) (3 ^ n) := by
    have haux : ∀ k, (eisFinSum (fun gam => Eis.mul (hat3 n A gam) (Eis.conj (hat3 n A gam))) k).a =
                     intFinSum (fun gam => Eis.norm (hat3 n A gam)) k := by
      intro k
      induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [eisFinSum, intFinSum, Eis.add]
        rw [ihm, Eis.mul_conj]
    exact haux (3 ^ n)
  rw [← hlhs_a, hsum_eis]

/-- Cap-set predicate on `F_3^n`: every solution `(x, y, z) ∈ A^3` to `x + y + z = 0` is trivial (`x = y = z`). -/
def IsCapSet (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
    A x = true → A y = true → A z = true →
    f3Add n (f3Add n x y) z = 0 → x = y ∧ y = z

/-- **EXACT CAP-SET CUBIC FOURIER IDENTITY OVER `Z[ω]`**:
    If `IsCapSet n A`, then `∑_{γ < 3^n} (hat3 n A γ)^3 = ⟨3^n * |A|, 0⟩`! -/
theorem f3_capset_cube_sum (n : Nat) (A : Nat → Bool) (hcap : IsCapSet n A) :
    eisFinSum (fun gam => Eis.cube (hat3 n A gam)) (3 ^ n) = ⟨(3 ^ n : Int) * setCardInt (3 ^ n) A, 0⟩ := by
  have hexp : ∀ gam, gam < 3 ^ n →
      Eis.cube (hat3 n A gam) =
      eisFinSum (fun x => eisFinSum (fun y => eisFinSum (fun z =>
        if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
    intro gam _
    unfold Eis.cube hat3
    let f : Nat → Eis := fun x => if A x then chi3 n gam x else Eis.zero
    have hstep1 : Eis.mul (Eis.mul (eisFinSum f (3 ^ n)) (eisFinSum f (3 ^ n))) (eisFinSum f (3 ^ n)) =
        eisFinSum (fun x => Eis.mul (Eis.mul (f x) (eisFinSum f (3 ^ n))) (eisFinSum f (3 ^ n))) (3 ^ n) := by
      rw [← eisFinSum_mul_right, ← eisFinSum_mul_right]
    change Eis.mul (Eis.mul (eisFinSum f (3 ^ n)) (eisFinSum f (3 ^ n))) (eisFinSum f (3 ^ n)) = _
    rw [hstep1]
    apply eisFinSum_congr (3 ^ n)
    intro x _
    have hstep2 : Eis.mul (Eis.mul (f x) (eisFinSum f (3 ^ n))) (eisFinSum f (3 ^ n)) =
        eisFinSum (fun y => Eis.mul (Eis.mul (f x) (f y)) (eisFinSum f (3 ^ n))) (3 ^ n) := by
      rw [← eisFinSum_mul_left (f x), ← eisFinSum_mul_right]
    rw [hstep2]
    apply eisFinSum_congr (3 ^ n)
    intro y _
    rw [← eisFinSum_mul_left]
    apply eisFinSum_congr (3 ^ n)
    intro z _
    dsimp only [f]
    cases A x <;> cases A y <;> cases A z <;> simp [Eis.zero_mul, Eis.mul_zero, chi3_add_right]
  rw [eisFinSum_congr (3 ^ n) hexp, eisFinSum_swap]
  have hsw1 : ∀ x, x < 3 ^ n →
      eisFinSum (fun gam => eisFinSum (fun y => eisFinSum (fun z =>
        if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n)) (3 ^ n)) (3 ^ n) =
      eisFinSum (fun y => eisFinSum (fun z => eisFinSum (fun gam =>
        if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n)) (3 ^ n)) (3 ^ n) := by
    intro x _
    rw [eisFinSum_swap]
    apply eisFinSum_congr (3 ^ n)
    intro y _
    exact eisFinSum_swap _ (3 ^ n) (3 ^ n)
  rw [eisFinSum_congr (3 ^ n) hsw1]
  have hdiag : ∀ x, x < 3 ^ n →
      eisFinSum (fun y => eisFinSum (fun z => eisFinSum (fun gam =>
        if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n)) (3 ^ n)) (3 ^ n) =
      if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero := by
    intro x hx
    have hinner_y : ∀ y, y < 3 ^ n →
        eisFinSum (fun z => eisFinSum (fun gam =>
          if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n)) (3 ^ n) =
        if y = x then (if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) else Eis.zero := by
      intro y hy
      have hinner_z : ∀ z, z < 3 ^ n →
          eisFinSum (fun gam =>
            if A x && A y && A z then chi3 n gam (f3Add n (f3Add n x y) z) else Eis.zero) (3 ^ n) =
          if y = x ∧ z = x then (if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) else Eis.zero := by
        intro z hz
        cases hAx : A x
        · simp [eisFinSum_zero]
        · cases hAy : A y
          · by_cases hyx : y = x
            · subst hyx
              rw [hAx] at hAy
              contradiction
            · simp [hyx, eisFinSum_zero]
          · cases hAz : A z
            · by_cases hzx : z = x
              · subst hzx
                rw [hAx] at hAz
                contradiction
              · simp [hzx, eisFinSum_zero]
            · simp only [Bool.and_self, ite_true]
              rw [chi3_sum_single n (f3Add n (f3Add n x y) z) (f3Add_lt n _ _)]
              by_cases hsum0 : f3Add n (f3Add n x y) z = 0
              · have heq := hcap x y z hx hy hz hAx hAy hAz hsum0
                have hpair : y = x ∧ z = x := ⟨heq.1.symm, (heq.1.trans heq.2).symm⟩
                simp only [hsum0, ite_true]
                simp only [hpair.1, hpair.2, and_self, ite_true]
              · have hnot : ¬ (y = x ∧ z = x) := by
                  intro ⟨h1, h2⟩
                  subst h1
                  subst h2
                  exact hsum0 (f3Add_self3 n _)
                simp only [hsum0, ite_false]
                simp only [hnot, ite_false]
      rw [eisFinSum_congr (3 ^ n) hinner_z]
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true, true_and]
        exact eisFinSum_indicator (fun _ => if A y then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) y (3 ^ n) hx
      · simp only [hyx, false_and, ite_false, eisFinSum_zero]
    rw [eisFinSum_congr (3 ^ n) hinner_y]
    exact eisFinSum_indicator (fun _ => if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) x (3 ^ n) hx
  rw [eisFinSum_congr (3 ^ n) hdiag]
  unfold setCardInt
  have hfin : ∀ k, eisFinSum (fun x => if A x then ⟨(3 ^ n : Int), 0⟩ else Eis.zero) k =
                   ⟨(3 ^ n : Int) * intFinSum (fun x => indInt (A x)) k, 0⟩ := by
    intro k
    induction k with
    | zero => simp [eisFinSum, intFinSum, Eis.zero]
    | succ m ihm =>
      simp only [eisFinSum, intFinSum]
      rw [ihm]
      cases A m <;> simp [indInt, Eis.add, Eis.zero] <;> grind
  exact hfin (3 ^ n)

/-! ### Part 4: Base-3 Affine Hyperplane Slice Lift & Exact Meshulam Induction -/

def getTrit : Nat → Nat → Nat
  | 0, x => x % 3
  | k + 1, x => getTrit k (x / 3)

def removeTrit : Nat → Nat → Nat
  | 0, x => x / 3
  | k + 1, x => x % 3 + 3 * removeTrit k (x / 3)

def insertTrit : Nat → Nat → Nat → Nat
  | 0, d, y => d % 3 + 3 * y
  | k + 1, d, y => y % 3 + 3 * insertTrit k d (y / 3)

private theorem getTrit_lt : ∀ m x, getTrit m x < 3
  | 0, x => Nat.mod_lt x (by omega)
  | m + 1, x => getTrit_lt m (x / 3)

theorem insertTrit_lt : ∀ n k d y, k <= n → y < 3 ^ n → insertTrit k d y < 3 ^ (n + 1)
  | n, 0, d, y, _, hy => by
    simp only [insertTrit, Nat.pow_succ]
    omega
  | 0, k + 1, _, _, hk, _ => by omega
  | n + 1, k + 1, d, y, hk, hy => by
    simp only [insertTrit, Nat.pow_succ]
    have hy3 : y / 3 < 3 ^ n := by
      rw [Nat.pow_succ] at hy
      omega
    have ih := insertTrit_lt n k d (y / 3) (by omega) hy3
    omega

theorem removeTrit_insertTrit : ∀ k d y, removeTrit k (insertTrit k d y) = y
  | 0, d, y => by
    simp only [insertTrit, removeTrit]
    omega
  | k + 1, d, y => by
    simp only [insertTrit, removeTrit]
    have hm : (y % 3 + 3 * insertTrit k d (y / 3)) % 3 = y % 3 := by omega
    have hd : (y % 3 + 3 * insertTrit k d (y / 3)) / 3 = insertTrit k d (y / 3) := by omega
    rw [hm, hd, removeTrit_insertTrit k d (y / 3)]
    omega

theorem getTrit_insertTrit : ∀ k d y, getTrit k (insertTrit k d y) = d % 3
  | 0, d, y => by
    simp only [insertTrit, getTrit]
    omega
  | k + 1, d, y => by
    simp only [insertTrit, getTrit]
    have hd : (y % 3 + 3 * insertTrit k d (y / 3)) / 3 = insertTrit k d (y / 3) := by omega
    rw [hd, getTrit_insertTrit k d (y / 3)]

theorem insertTrit_removeTrit : ∀ k x, insertTrit k (getTrit k x) (removeTrit k x) = x
  | 0, x => by
    simp only [insertTrit, getTrit, removeTrit]
    omega
  | k + 1, x => by
    simp only [insertTrit, getTrit, removeTrit]
    have hm : (x % 3 + 3 * removeTrit k (x / 3)) % 3 = x % 3 := by omega
    have hd : (x % 3 + 3 * removeTrit k (x / 3)) / 3 = removeTrit k (x / 3) := by omega
    rw [hm, hd, insertTrit_removeTrit k (x / 3)]
    omega

theorem removeTrit_lt : ∀ n k x, k <= n → x < 3 ^ (n + 1) → removeTrit k x < 3 ^ n
  | n, 0, x, _, hx => by
    simp only [removeTrit]
    rw [Nat.pow_succ] at hx
    omega
  | 0, k + 1, _, hk, _ => by omega
  | n + 1, k + 1, x, hk, hx => by
    simp only [removeTrit, Nat.pow_succ]
    have hx3 : x / 3 < 3 ^ (n + 1) := by
      rw [Nat.pow_succ] at hx
      omega
    have ih := removeTrit_lt n k (x / 3) (by omega) hx3
    omega

private theorem f3Dot_succ (n a x : Nat) :
    f3Dot (n + 1) a x = ((a % 3) * (x % 3) + f3Dot n (a / 3) (x / 3)) % 3 := rfl

private theorem f3Add_succ (n x y : Nat) :
    f3Add (n + 1) x y = (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3) := rfl

theorem f3Dot_insertTrit : ∀ n k gam d y, k <= n →
    f3Dot (n + 1) gam (insertTrit k d y) = (getTrit k gam * (d % 3) + f3Dot n (removeTrit k gam) y) % 3
  | n, 0, gam, d, y, _ => by
    simp only [f3Dot, insertTrit, getTrit, removeTrit]
    have hm : (d % 3 + 3 * y) % 3 = d % 3 := by omega
    have hd : (d % 3 + 3 * y) / 3 = y := by omega
    rw [hm, hd]
  | 0, k + 1, _, _, _, hk => by omega
  | n + 1, k + 1, gam, d, y, hk => by
    dsimp only [insertTrit, getTrit, removeTrit]
    rw [f3Dot_succ (n + 1) gam, f3Dot_succ n (gam % 3 + 3 * removeTrit k (gam / 3))]
    have hm : (y % 3 + 3 * insertTrit k d (y / 3)) % 3 = y % 3 := by omega
    have hd : (y % 3 + 3 * insertTrit k d (y / 3)) / 3 = insertTrit k d (y / 3) := by omega
    have hmg : (gam % 3 + 3 * removeTrit k (gam / 3)) % 3 = gam % 3 := by omega
    have hdg : (gam % 3 + 3 * removeTrit k (gam / 3)) / 3 = removeTrit k (gam / 3) := by omega
    rw [hm, hd, hmg, hdg, f3Dot_insertTrit n k (gam / 3) d (y / 3) (by omega)]
    omega

theorem f3Add_insertTrit : ∀ n k d1 d2 y1 y2, k <= n →
    f3Add (n + 1) (insertTrit k d1 y1) (insertTrit k d2 y2) =
    insertTrit k (d1 + d2) (f3Add n y1 y2)
  | n, 0, d1, d2, y1, y2, _ => by
    simp only [f3Add, insertTrit]
    have hm1 : (d1 % 3 + 3 * y1) % 3 = d1 % 3 := by omega
    have hd1 : (d1 % 3 + 3 * y1) / 3 = y1 := by omega
    have hm2 : (d2 % 3 + 3 * y2) % 3 = d2 % 3 := by omega
    have hd2 : (d2 % 3 + 3 * y2) / 3 = y2 := by omega
    rw [hm1, hd1, hm2, hd2]
    omega
  | 0, k + 1, _, _, _, _, hk => by omega
  | n + 1, k + 1, d1, d2, y1, y2, hk => by
    dsimp only [insertTrit]
    rw [f3Add_succ (n + 1), f3Add_succ n y1 y2]
    have hm1 : (y1 % 3 + 3 * insertTrit k d1 (y1 / 3)) % 3 = y1 % 3 := by omega
    have hd1 : (y1 % 3 + 3 * insertTrit k d1 (y1 / 3)) / 3 = insertTrit k d1 (y1 / 3) := by omega
    have hm2 : (y2 % 3 + 3 * insertTrit k d2 (y2 / 3)) % 3 = y2 % 3 := by omega
    have hd2 : (y2 % 3 + 3 * insertTrit k d2 (y2 / 3)) / 3 = insertTrit k d2 (y2 / 3) := by omega
    have hms : ((y1 % 3 + y2 % 3) % 3 + 3 * f3Add n (y1 / 3) (y2 / 3)) % 3 = (y1 % 3 + y2 % 3) % 3 := by omega
    have hds : ((y1 % 3 + y2 % 3) % 3 + 3 * f3Add n (y1 / 3) (y2 / 3)) / 3 = f3Add n (y1 / 3) (y2 / 3) := by omega
    rw [hm1, hd1, hm2, hd2, hms, hds, f3Add_insertTrit n k d1 d2 (y1 / 3) (y2 / 3) (by omega)]

theorem exists_nonzero_trit : ∀ n gam, 0 < gam → gam < 3 ^ (n + 1) →
    ∃ k, k <= n ∧ getTrit k gam ≠ 0
  | 0, gam, hpos, hlt => by
    refine ⟨0, Nat.le_refl 0, ?_⟩
    simp only [getTrit]
    simp at hlt
    omega
  | n + 1, gam, hpos, hlt => by
    by_cases h0 : gam % 3 = 0
    · have hd_pos : 0 < gam / 3 := by omega
      have hd_lt : gam / 3 < 3 ^ (n + 1) := by
        rw [Nat.pow_succ] at hlt
        omega
      match exists_nonzero_trit n (gam / 3) hd_pos hd_lt with
      | ⟨k, hk, hnz⟩ => exact ⟨k + 1, Nat.succ_le_succ hk, hnz⟩
    · exact ⟨0, Nat.zero_le _, h0⟩

/-- Exact affine hyperplane lift `F_3^n → {x < 3^(n+1) : f3Dot (n+1) gam x = j}` at pivot trit `k`. -/
def liftHyp (n k gam j y : Nat) : Nat :=
  let gk := getTrit k gam
  let d := (gk * (j + 3 - f3Dot n (removeTrit k gam) y)) % 3
  insertTrit k d y

theorem liftHyp_dot (n k gam j y : Nat) (hk : k <= n) (hj : j < 3) (hgk : getTrit k gam ≠ 0) :
    f3Dot (n + 1) gam (liftHyp n k gam j y) = j := by
  unfold liftHyp
  rw [f3Dot_insertTrit n k gam _ y hk]
  have hg_lt : getTrit k gam < 3 := getTrit_lt k gam
  have hd_lt : f3Dot n (removeTrit k gam) y < 3 := f3Dot_lt n (removeTrit k gam) y
  have hg12 : getTrit k gam = 1 ∨ getTrit k gam = 2 := by omega
  rcases hg12 with hg1 | hg2
  · rw [hg1]
    omega
  · rw [hg2]
    omega

/-- Lifted hyperplane slice of a cap set in `F_3^(n+1)` is a cap set in `F_3^n`! -/
theorem hyperplane_slice_is_capset (n k gam j : Nat) (A : Nat → Bool)
    (hk : k <= n) (hj : j < 3) (hgk : getTrit k gam ≠ 0) (hcap : IsCapSet (n + 1) A) :
    IsCapSet n (fun y => A (liftHyp n k gam j y)) := by
  intro y1 y2 y3 hy1 hy2 hy3 hA1 hA2 hA3 hsum0
  let x1 := liftHyp n k gam j y1
  let x2 := liftHyp n k gam j y2
  let x3 := liftHyp n k gam j y3
  have hx1 : x1 < 3 ^ (n + 1) := insertTrit_lt n k _ y1 hk hy1
  have hx2 : x2 < 3 ^ (n + 1) := insertTrit_lt n k _ y2 hk hy2
  have hx3 : x3 < 3 ^ (n + 1) := insertTrit_lt n k _ y3 hk hy3
  have hsum_x : f3Add (n + 1) (f3Add (n + 1) x1 x2) x3 = 0 := by
    unfold x1 x2 x3 liftHyp
    rw [f3Add_insertTrit n k _ _ y1 y2 hk, f3Add_insertTrit n k _ _ (f3Add n y1 y2) y3 hk, hsum0]
    have hd_sum :
        ((getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y1)) % 3 +
         (getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y2)) % 3 +
         (getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y3)) % 3) % 3 = 0 := by
      have hdot0 :
          (f3Dot n (removeTrit k gam) y1 + f3Dot n (removeTrit k gam) y2 +
           f3Dot n (removeTrit k gam) y3) % 3 = 0 := by
        have h1 := f3Dot_add_right n (removeTrit k gam) (f3Add n y1 y2) y3
        rw [hsum0, f3Dot_comm n (removeTrit k gam) 0, f3Dot_zero_left,
            f3Dot_add_right n (removeTrit k gam) y1 y2] at h1
        omega
      have hd1 : f3Dot n (removeTrit k gam) y1 < 3 := f3Dot_lt n _ y1
      have hd2 : f3Dot n (removeTrit k gam) y2 < 3 := f3Dot_lt n _ y2
      have hd3 : f3Dot n (removeTrit k gam) y3 < 3 := f3Dot_lt n _ y3
      have hgk_lt : getTrit k gam < 3 := getTrit_lt k gam
      have hgk12 : getTrit k gam = 1 ∨ getTrit k gam = 2 := by omega
      rcases hgk12 with hg1 | hg2
      · rw [hg1]
        omega
      · rw [hg2]
        omega
    have hins0 : ∀ m r, r <= m → insertTrit r 0 0 = 0 := by
      intro m r
      induction r generalizing m with
      | zero =>
        intro _
        rfl
      | succ r' ihr =>
        intro hr
        cases m with
        | zero => omega
        | succ m' => simp only [insertTrit, Nat.zero_mod, Nat.zero_div, ihr m' (by omega)]
    have heq_d : insertTrit k
        ((getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y1)) % 3 +
         (getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y2)) % 3 +
         (getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) y3)) % 3) 0 =
        insertTrit k 0 0 := by
      have hmod_ins : ∀ r d y, insertTrit r (d % 3) y = insertTrit r d y := by
        intro r
        induction r with
        | zero =>
          intro d y
          simp [insertTrit]
        | succ r' ihr =>
          intro d y
          simp only [insertTrit]
          rw [ihr d (y / 3)]
      rw [← hmod_ins, hd_sum]
    rw [heq_d, hins0 n k hk]
  have heq_x := hcap x1 x2 x3 hx1 hx2 hx3 hA1 hA2 hA3 hsum_x
  have hy12 : y1 = y2 := by
    have h := congrArg (removeTrit k) heq_x.1
    unfold x1 x2 liftHyp at h
    rw [removeTrit_insertTrit, removeTrit_insertTrit] at h
    exact h
  have hy23 : y2 = y3 := by
    have h := congrArg (removeTrit k) heq_x.2
    unfold x2 x3 liftHyp at h
    rw [removeTrit_insertTrit, removeTrit_insertTrit] at h
    exact h
  exact ⟨hy12, hy23⟩

/-- Exact slice cardinality match:
    `∑_{x < 3^(n+1), f3Dot gam x = j} ind(A x) = setCardInt (3^n) (fun y => A (liftHyp n k gam j y))`. -/
theorem hyperplane_slice_card (n k gam j : Nat) (A : Nat → Bool)
    (hk : k <= n) (hj : j < 3) (hgk : getTrit k gam ≠ 0) :
    intFinSum (fun x => if f3Dot (n + 1) gam x = j then indInt (A x) else 0) (3 ^ (n + 1)) =
      setCardInt (3 ^ n) (fun y => A (liftHyp n k gam j y)) := by
  have haux : ∀ m, m <= 3 ^ n →
      intFinSum (fun y => indInt (A (liftHyp n k gam j y))) m =
      intFinSum (fun x => if removeTrit k x < m ∧ f3Dot (n + 1) gam x = j then indInt (A x) else 0) (3 ^ (n + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [intFinSum]
      symm
      calc intFinSum (fun x => if removeTrit k x < 0 ∧ f3Dot (n + 1) gam x = j then indInt (A x) else 0) (3 ^ (n + 1))
          = intFinSum (fun _ => (0 : Int)) (3 ^ (n + 1)) := intFinSum_congr (3 ^ (n + 1)) (fun x _ => by simp)
        _ = 0 := intFinSum_zero (3 ^ (n + 1))
    | succ r ihr =>
      intro hr
      simp only [intFinSum]
      rw [ihr (Nat.le_of_lt hr)]
      let x0 := liftHyp n k gam j r
      have hx0_lt : x0 < 3 ^ (n + 1) := insertTrit_lt n k _ r hk hr
      have hx0_rem : removeTrit k x0 = r := removeTrit_insertTrit k _ r
      have hx0_dot : f3Dot (n + 1) gam x0 = j := liftHyp_dot n k gam j r hk hj hgk
      have huniq : ∀ x, x < 3 ^ (n + 1) → removeTrit k x = r → f3Dot (n + 1) gam x = j → x = x0 := by
        intro x _ hrem hdot
        have hx_ins : x = insertTrit k (getTrit k x) r := by
          rw [← hrem, insertTrit_removeTrit]
        rw [hx_ins, f3Dot_insertTrit n k gam (getTrit k x) r hk] at hdot
        have htrit_lt : getTrit k x < 3 := getTrit_lt k x
        have hgk_lt : getTrit k gam < 3 := getTrit_lt k gam
        have hd_lt : f3Dot n (removeTrit k gam) r < 3 := f3Dot_lt n _ r
        have hgk12 : getTrit k gam = 1 ∨ getTrit k gam = 2 := by omega
        have htrit_eq : getTrit k x = (getTrit k gam * (j + 3 - f3Dot n (removeTrit k gam) r)) % 3 := by
          rcases hgk12 with hg1 | hg2
          · rw [hg1] at hdot ⊢
            omega
          · rw [hg2] at hdot ⊢
            omega
        rw [hx_ins, htrit_eq]
        rfl
      have hsplit : ∀ x, x < 3 ^ (n + 1) →
          (if removeTrit k x < r + 1 ∧ f3Dot (n + 1) gam x = j then indInt (A x) else 0) =
          (if removeTrit k x < r ∧ f3Dot (n + 1) gam x = j then indInt (A x) else 0) +
          (if x = x0 then indInt (A x) else 0) := by
        intro x hx
        by_cases hlt : removeTrit k x < r
        · have hne : x ≠ x0 := by
            intro h
            subst h
            rw [hx0_rem] at hlt
            omega
          simp [hlt, (by omega : removeTrit k x < r + 1), hne]
        · by_cases heq : removeTrit k x = r ∧ f3Dot (n + 1) gam x = j
          · have hxx0 : x = x0 := huniq x hx heq.1 heq.2
            rw [hxx0, hx0_rem, hx0_dot]
            simp
          · have hne : x ≠ x0 := by
              intro h
              subst h
              exact heq ⟨hx0_rem, hx0_dot⟩
            have hnot1 : ¬ (removeTrit k x < r + 1 ∧ f3Dot (n + 1) gam x = j) := by
              intro ⟨h1, h2⟩
              exact heq ⟨by omega, h2⟩
            simp [hlt, hnot1, hne]
      rw [intFinSum_congr (3 ^ (n + 1)) hsplit, intFinSum_add,
          intFinSum_indicator (fun x => indInt (A x)) x0 (3 ^ (n + 1)) hx0_lt]
  unfold setCardInt
  rw [haux (3 ^ n) (Nat.le_refl _)]
  apply intFinSum_congr (3 ^ (n + 1))
  intro x hx
  have hrem := removeTrit_lt n k x hk hx
  simp [hrem]

/-- Exact fiber decomposition of `hat3 (n+1) A gam = c0 + c1*ω + c2*ω²`. -/
theorem hat3_eq_fibers (n gam : Nat) (A : Nat → Bool) :
    let c0 := intFinSum (fun x => if f3Dot (n + 1) gam x = 0 then indInt (A x) else 0) (3 ^ (n + 1))
    let c1 := intFinSum (fun x => if f3Dot (n + 1) gam x = 1 then indInt (A x) else 0) (3 ^ (n + 1))
    let c2 := intFinSum (fun x => if f3Dot (n + 1) gam x = 2 then indInt (A x) else 0) (3 ^ (n + 1))
    hat3 (n + 1) A gam = ⟨c0 - c2, c1 - c2⟩ ∧ c0 + c1 + c2 = setCardInt (3 ^ (n + 1)) A := by
  dsimp only
  have haux : ∀ m,
      (eisFinSum (fun x => if A x then chi3 (n + 1) gam x else Eis.zero) m =
        ⟨intFinSum (fun x => if f3Dot (n + 1) gam x = 0 then indInt (A x) else 0) m -
         intFinSum (fun x => if f3Dot (n + 1) gam x = 2 then indInt (A x) else 0) m,
         intFinSum (fun x => if f3Dot (n + 1) gam x = 1 then indInt (A x) else 0) m -
         intFinSum (fun x => if f3Dot (n + 1) gam x = 2 then indInt (A x) else 0) m⟩) ∧
      (intFinSum (fun x => if f3Dot (n + 1) gam x = 0 then indInt (A x) else 0) m +
       intFinSum (fun x => if f3Dot (n + 1) gam x = 1 then indInt (A x) else 0) m +
       intFinSum (fun x => if f3Dot (n + 1) gam x = 2 then indInt (A x) else 0) m =
       intFinSum (fun x => indInt (A x)) m) := by
    intro m
    induction m with
    | zero => simp [eisFinSum, intFinSum, Eis.zero]
    | succ r ihr =>
      simp only [eisFinSum, intFinSum]
      rw [ihr.1]
      have hdot : f3Dot (n + 1) gam r = 0 ∨ f3Dot (n + 1) gam r = 1 ∨ f3Dot (n + 1) gam r = 2 := by
        have hlt := f3Dot_lt (n + 1) gam r
        omega
      have hsum_ih := ihr.2
      have h0f : indInt false = 0 := rfl
      have h1t : indInt true = 1 := rfl
      cases hAr : A r
      · simp only [h0f, ite_self, Bool.false_eq_true, ite_false, Eis.add_zero]
        constructor
        · simp
        · omega
      · match hdot with
        | Or.inl h0 =>
          have hc : chi3 (n + 1) gam r = Eis.one := by
            unfold chi3
            rw [h0]
            rfl
          simp only [h0, hc, h1t, ite_true, Eis.add, Eis.one,
                     (by decide : ¬ (0 = 1)), (by decide : ¬ (0 = 2)), ite_false]
          constructor
          · congr 1 <;> omega
          · omega
        | Or.inr (Or.inl h1) =>
          have hc : chi3 (n + 1) gam r = Eis.om := by
            unfold chi3
            rw [h1]
            rfl
          simp only [h1, hc, h1t, ite_true, Eis.add, Eis.om,
                     (by decide : ¬ (1 = 0)), (by decide : ¬ (1 = 2)), ite_false]
          constructor
          · congr 1 <;> omega
          · omega
        | Or.inr (Or.inr h2) =>
          have hc : chi3 (n + 1) gam r = Eis.om2 := by
            unfold chi3
            rw [h2]
            rfl
          simp only [h2, hc, h1t, ite_true, Eis.add, Eis.om2,
                     (by decide : ¬ (2 = 0)), (by decide : ¬ (2 = 1)), ite_false]
          constructor
          · congr 1 <;> omega
          · omega
  exact haux (3 ^ (n + 1))

/-- Maximum of `Eis.norm (hat3 n A gam)` over nonzero `gam ∈ {1, ..., 3^n - 1}` (for `n >= 1`). -/
def bestNonzeroFreq (n : Nat) (A : Nat → Bool) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    let b := bestNonzeroFreq n A (k + 1)
    if Eis.norm (hat3 n A b) < Eis.norm (hat3 n A (k + 1)) then k + 1 else b

private theorem bestNonzeroFreq_step3 (n : Nat) (A : Nat → Bool) (k : Nat) :
    bestNonzeroFreq n A (k + 3) =
    if Eis.norm (hat3 n A (bestNonzeroFreq n A (k + 2))) < Eis.norm (hat3 n A (k + 2))
    then k + 2 else bestNonzeroFreq n A (k + 2) := rfl

theorem bestNonzeroFreq_spec (n : Nat) (A : Nat → Bool) :
    ∀ k, 1 < k →
      0 < bestNonzeroFreq n A k ∧ bestNonzeroFreq n A k < k ∧
      ∀ gam, 0 < gam → gam < k → Eis.norm (hat3 n A gam) <= Eis.norm (hat3 n A (bestNonzeroFreq n A k))
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    refine ⟨by simp [bestNonzeroFreq], by simp [bestNonzeroFreq], ?_⟩
    intro gam h1 h2
    have hg : gam = 1 := by omega
    subst hg
    simp [bestNonzeroFreq]
  | k + 3, _ => by
    have ih := bestNonzeroFreq_spec n A (k + 2) (by omega)
    rw [bestNonzeroFreq_step3 n A k]
    by_cases hlt : Eis.norm (hat3 n A (bestNonzeroFreq n A (k + 2))) < Eis.norm (hat3 n A (k + 2))
    · simp only [hlt, ite_true]
      refine ⟨by omega, Nat.lt_succ_self (k + 2), ?_⟩
      intro gam h1 h2
      by_cases heq : gam = k + 2
      · subst heq
        exact Int.le_refl _
      · exact Int.le_trans (ih.2.2 gam h1 (by omega)) (Int.le_of_lt hlt)
    · simp only [hlt, ite_false]
      refine ⟨ih.1, Nat.lt_succ_of_lt ih.2.1, ?_⟩
      intro gam h1 h2
      by_cases heq : gam = k + 2
      · subst heq
        omega
      · exact ih.2.2 gam h1 (by omega)

/-- Elementary exponential growth helpers for the Meshulam induction step. -/
theorem meshulam_aux_ineqs : ∀ n : Nat,
    ((n + 2 : Int) * (n + 2 : Int) <= 4 * (3 ^ (n + 1) : Int)) ∧
    ((n + 1 : Int) * (n + 2 : Int) <= 2 * (3 ^ (n + 1) : Int))
  | 0 => by decide
  | n + 1 => by
    have ih := meshulam_aux_ineqs n
    have hp : (3 ^ (n + 2) : Int) = 3 * (3 ^ (n + 1) : Int) := by
      rw [Int.pow_succ]
      grind
    rw [hp, Int.natCast_succ]
    have hn : (0 : Int) <= (n : Int) := Int.natCast_nonneg n
    have hsq : 0 <= (n : Int) * (n : Int) := Eis.int_sq_nonneg _
    have h1 : (n + 1 + 2 : Int) * (n + 1 + 2 : Int) <= 3 * ((n + 2 : Int) * (n + 2 : Int)) := by
      have hid : 3 * ((n + 2 : Int) * (n + 2 : Int)) - (n + 1 + 2 : Int) * (n + 1 + 2 : Int) =
                 2 * ((n : Int) * (n : Int)) + 6 * (n : Int) + 3 := by grind
      omega
    have h2 : (n + 1 + 1 : Int) * (n + 1 + 2 : Int) <= 3 * ((n + 1 : Int) * (n + 2 : Int)) := by
      have hid : 3 * ((n + 1 : Int) * (n + 2 : Int)) - (n + 1 + 1 : Int) * (n + 1 + 2 : Int) =
                 2 * ((n : Int) * (n : Int)) + 4 * (n : Int) := by grind
      omega
    constructor <;> omega

/-! ### Main Theorem: Complete End-to-End Meshulam Quantitative Roth Bound on `F_3^n` -/

theorem meshulam_growth_bounds : ∀ n : Nat,
    ((n + 2 : Int) * (n + 2 : Int) <= 4 * (3 ^ (n + 1) : Int)) ∧
    ((n + 1 : Int) * (n + 2 : Int) <= 2 * (3 ^ (n + 1) : Int)) :=
  meshulam_aux_ineqs

/-- **MAIN THEOREM (MESHULAM'S QUANTITATIVE ROTH BOUND ON `F_3^n`, 100% PURE LEAN 4 CORE)**:
    For EVERY dimension `n : Nat` and EVERY 3-AP-free cap set `A ⊆ F_3^n`:
      `(n + 1) * |A| <= 2 * 3^n`. -/
theorem meshulam_capset_bound :
    ∀ n (A : Nat → Bool), IsCapSet n A → (n + 1 : Int) * setCardInt (3 ^ n) A <= 2 * (3 ^ n : Int)
  | 0, A, _ => by
    unfold setCardInt
    simp only [Nat.pow_zero, intFinSum, Int.zero_add]
    cases A 0 <;> simp [indInt]
  | n + 1, A, hcap => by
    let N : Int := (3 ^ (n + 1) : Int)
    let N0 : Int := (3 ^ n : Int)
    let a : Int := setCardInt (3 ^ (n + 1)) A
    have hN_eq : N = 3 * N0 := by
      unfold N N0
      rw [Int.pow_succ]
      grind
    have hN0_pos : 0 < N0 := Int.natCast_pos.mpr (Nat.pow_pos (by omega : 0 < 3))
    have hN_pos : 0 < N := by omega
    have ha_nn : 0 <= a := by
      unfold a setCardInt
      rw [← intFinSum_zero (3 ^ (n + 1))]
      apply intFinSum_mono (3 ^ (n + 1))
      intro x _
      cases A x <;> simp [indInt]
    have ha_le_N : a <= N := by
      unfold a setCardInt N
      have h1 : ∀ k, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
        intro k
        induction k with
        | zero => rfl
        | succ r ihr => simp [intFinSum, ihr]
      have hcast : ((3 ^ (n + 1) : Nat) : Int) = (3 ^ (n + 1) : Int) := by
        simp
      rw [← hcast, ← h1 (3 ^ (n + 1))]
      apply intFinSum_mono (3 ^ (n + 1))
      intro x _
      cases A x <;> simp [indInt]
    have hcoef_eq : ((n + 1 : Nat) + 1 : Int) = (n + 2 : Int) := by omega
    rw [hcoef_eq]
    by_cases hgoal : (n + 2 : Int) * a <= 2 * N
    · exact hgoal
    · exfalso
      have hgt : 2 * N < (n + 2 : Int) * a := by omega
      -- First prove `a < N` (a cap set in F_3^{n+1} cannot be all of F_3^{n+1}, since 0, 1, 2 form a 3-AP)
      have ha_lt_N : a < N := by
        have hnot_all : ¬ (∀ x, x < 3 ^ (n + 1) → A x = true) := by
          intro hall
          have hp3 : 3 <= 3 ^ (n + 1) := by
            rw [Nat.pow_succ]
            have hpos := Nat.pow_pos (n := n) (by omega : 0 < 3)
            omega
          have h03 : 0 < 3 ^ (n + 1) := by omega
          have h13 : 1 < 3 ^ (n + 1) := by omega
          have h23 : 2 < 3 ^ (n + 1) := by omega
          have hsum012 : f3Add (n + 1) (f3Add (n + 1) 0 1) 2 = 0 := by
            have hz : ∀ m, f3Add m 0 0 = 0 := by
              intro m
              induction m with
              | zero => rfl
              | succ r ihr => simp [f3Add, ihr]
            simp [f3Add, hz]
          have heq := hcap 0 1 2 h03 h13 h23 (hall 0 h03) (hall 1 h13) (hall 2 h23) hsum012
          omega
        by_cases heqN : a = N
        · exfalso
          apply hnot_all
          intro x hx
          by_cases hAx : A x = true
          · exact hAx
          · have hAf : A x = false := by
              cases h : A x
              · rfl
              · exact absurd h hAx
            have hlt_N : setCardInt (3 ^ (n + 1)) A < (3 ^ (n + 1) : Int) := by
              have haux : ∀ k, x < k → intFinSum (fun i => indInt (A i)) k < (k : Int) := by
                intro k
                induction k with
                | zero =>
                  intro h
                  omega
                | succ m ihm =>
                  intro hm
                  simp only [intFinSum]
                  by_cases hmx : m = x
                  · subst hmx
                    have hle : intFinSum (fun i => indInt (A i)) m <= (m : Int) := by
                      have h1 : ∀ r, intFinSum (fun _ => (1 : Int)) r = (r : Int) := by
                        intro r
                        induction r with
                        | zero => rfl
                        | succ q ihq => simp [intFinSum, ihq]
                      rw [← h1 m]
                      apply intFinSum_mono m
                      intro i _
                      cases A i <;> simp [indInt]
                    have hAf_ind : indInt (A m) = 0 := by
                      rw [hAf]
                      rfl
                    rw [hAf_ind]
                    omega
                  · have hih := ihm (by omega)
                    have hAm_le : indInt (A m) <= 1 := by
                      cases A m <;> simp [indInt]
                    omega
              have hcast : ((3 ^ (n + 1) : Nat) : Int) = (3 ^ (n + 1) : Int) := by simp
              rw [← hcast]
              exact haux (3 ^ (n + 1)) hx
            unfold a N at heqN
            omega
        · omega
      -- Step 1: From `(n+2)*a > 2*N` and `(n+2)^2 <= 4*N`, deduce `N < a * a`
      have hg := meshulam_growth_bounds n
      have hN_lt_a2 : N < a * a := by
        have hsq := Int.mul_lt_mul_of_pos_left hgt (by omega : 0 < 2 * N)
        have hsq2 := Int.mul_lt_mul_of_pos_right hgt (by omega : 0 < (n + 2 : Int) * a)
        have h4N2 : 4 * (N * N) < ((n + 2 : Int) * (n + 2 : Int)) * (a * a) := by
          have hl : (2 * N) * (2 * N) = 4 * (N * N) := by grind
          have hr : ((n + 2 : Int) * a) * ((n + 2 : Int) * a) = ((n + 2 : Int) * (n + 2 : Int)) * (a * a) := by grind
          have ht : (2 * N) * (2 * N) < ((n + 2 : Int) * a) * ((n + 2 : Int) * a) := by
            have hm1 : (2 * N) * (2 * N) < (2 * N) * ((n + 2 : Int) * a) := hsq
            have hm2 : (2 * N) * ((n + 2 : Int) * a) < ((n + 2 : Int) * a) * ((n + 2 : Int) * a) := hsq2
            omega
          rw [hl, hr] at ht
          exact ht
        have hle_N : ((n + 2 : Int) * (n + 2 : Int)) * (a * a) <= (4 * N) * (a * a) :=
          Int.mul_le_mul_of_nonneg_right hg.1 (Eis.int_sq_nonneg a)
        have h4 : 4 * N * N < 4 * N * (a * a) := by grind
        by_cases hle : a * a <= N
        · have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 <= 4 * N)
          omega
        · omega
      -- Step 2: Pick argmax nonzero frequency `gam0 ∈ {1, ..., 3^(n+1) - 1}`
      have h3gt1 : 1 < 3 ^ (n + 1) := by
        rw [Nat.pow_succ]
        have hpos := Nat.pow_pos (n := n) (by omega : 0 < 3)
        omega
      let gam0 := bestNonzeroFreq (n + 1) A (3 ^ (n + 1))
      have hgam0 := bestNonzeroFreq_spec (n + 1) A (3 ^ (n + 1)) h3gt1
      let B_norm := Eis.norm (hat3 (n + 1) A gam0)
      have hB_nn : 0 <= B_norm := Eis.norm_nonneg _
      -- Step 3: Prove `(a^3 - N*a)^2 <= B_norm * (N*a - a^2)^2` via zero-sqrt cross-term squaring
      have hfourier_lb : (a * a * a - N * a) * (a * a * a - N * a) <=
                         B_norm * ((N * a - a * a) * (N * a - a * a)) := by
        have hcube := f3_capset_cube_sum (n + 1) A hcap
        have hre_cube := congrArg Eis.twoRe hcube
        rw [eisFinSum_twoRe] at hre_cube
        have htwo_0 : Eis.twoRe (Eis.cube (hat3 (n + 1) A 0)) = 2 * (a * a * a) := by
          rw [hat3_zero]
          unfold Eis.cube Eis.mul Eis.twoRe a
          simp
        have htwo_rhs : Eis.twoRe ⟨N * a, 0⟩ = 2 * (N * a) := by
          dsimp only [Eis.twoRe]
          omega
        let u : Nat → Int := fun gam => if gam = 0 then 0 else -Eis.twoRe (Eis.cube (hat3 (n + 1) A gam))
        let v : Nat → Int := fun gam => if gam = 0 then 0 else Eis.norm (hat3 (n + 1) A gam)
        have hsum_u : intFinSum u (3 ^ (n + 1)) = 2 * (a * a * a - N * a) := by
          have hsp : ∀ gam, gam < 3 ^ (n + 1) →
              Eis.twoRe (Eis.cube (hat3 (n + 1) A gam)) + u gam =
              if gam = 0 then 2 * (a * a * a) else 0 := by
            intro gam _
            unfold u
            by_cases h0 : gam = 0
            · subst h0
              simp [htwo_0]
            · simp [h0]
              omega
          have hadd := intFinSum_add (fun gam => Eis.twoRe (Eis.cube (hat3 (n + 1) A gam))) u (3 ^ (n + 1))
          rw [intFinSum_congr (3 ^ (n + 1)) hsp] at hadd
          have hind0 : intFinSum (fun gam => if gam = 0 then 2 * (a * a * a) else 0) (3 ^ (n + 1)) = 2 * (a * a * a) :=
            intFinSum_indicator (fun _ => 2 * (a * a * a)) 0 (3 ^ (n + 1)) (Nat.pow_pos (by omega))
          rw [hind0] at hadd
          change intFinSum (fun gam => Eis.twoRe (Eis.cube (hat3 (n + 1) A gam))) (3 ^ (n + 1)) =
            Eis.twoRe ⟨N * a, 0⟩ at hre_cube
          rw [htwo_rhs] at hre_cube
          omega
        have hsum_v : intFinSum v (3 ^ (n + 1)) = N * a - a * a := by
          have hnorm0 : Eis.norm (hat3 (n + 1) A 0) = a * a := by
            rw [hat3_zero]
            unfold Eis.norm a
            simp
          have hsp : ∀ gam, gam < 3 ^ (n + 1) →
              Eis.norm (hat3 (n + 1) A gam) = (if gam = 0 then a * a else 0) + v gam := by
            intro gam _
            unfold v
            by_cases h0 : gam = 0
            · subst h0
              simp [hnorm0]
            · simp [h0]
          have hpar := f3_parseval (n + 1) A
          rw [intFinSum_congr (3 ^ (n + 1)) hsp, intFinSum_add] at hpar
          have hind0 : intFinSum (fun gam => if gam = 0 then a * a else 0) (3 ^ (n + 1)) = a * a :=
            intFinSum_indicator (fun _ => a * a) 0 (3 ^ (n + 1)) (Nat.pow_pos (by omega))
          rw [hind0] at hpar
          change a * a + intFinSum v (3 ^ (n + 1)) = N * a at hpar
          omega
        have hsq_step := sq_sum_le_of_sq_le u v (4 * B_norm) (by omega) (3 ^ (n + 1))
          (fun gam _ => by
            unfold v
            split
            · exact Int.le_refl 0
            · exact Eis.norm_nonneg _)
          (fun gam hgam => by
            unfold u v
            by_cases h0 : gam = 0
            · simp [h0]
            · simp only [h0, ite_false]
              have hneg : (-Eis.twoRe (Eis.cube (hat3 (n + 1) A gam))) * (-Eis.twoRe (Eis.cube (hat3 (n + 1) A gam))) =
                          Eis.twoRe (Eis.cube (hat3 (n + 1) A gam)) * Eis.twoRe (Eis.cube (hat3 (n + 1) A gam)) := by grind
              rw [hneg]
              have h1 := Eis.twoRe_cube_sq_le (hat3 (n + 1) A gam)
              have hle_B := hgam0.2.2 gam (by omega) hgam
              have h2 : Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam) <=
                        B_norm * (Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam)) := by
                have hre : Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam) =
                           Eis.norm (hat3 (n + 1) A gam) * (Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam)) := by grind
                rw [hre]
                exact Int.mul_le_mul_of_nonneg_right hle_B (Eis.int_sq_nonneg _)
              have hassoc :
                  4 * (B_norm * (Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam))) =
                  (4 * B_norm) * (Eis.norm (hat3 (n + 1) A gam) * Eis.norm (hat3 (n + 1) A gam)) := by grind
              omega)
        rw [hsum_u, hsum_v] at hsq_step
        have hl : (2 * (a * a * a - N * a)) * (2 * (a * a * a - N * a)) =
                  4 * ((a * a * a - N * a) * (a * a * a - N * a)) := by grind
        have hr : 4 * B_norm * ((N * a - a * a) * (N * a - a * a)) =
                  4 * (B_norm * ((N * a - a * a) * (N * a - a * a))) := by grind
        rw [hl, hr] at hsq_step
        omega
      -- Step 4: Decompose `hat3 (n+1) A gam0` into 3 affine hyperplane slices, apply IH to each slice
      match exists_nonzero_trit n gam0 hgam0.1 hgam0.2.1 with
      | ⟨k, hk, hgk⟩ =>
        have hfib := hat3_eq_fibers n gam0 A
        let c0 := intFinSum (fun x => if f3Dot (n + 1) gam0 x = 0 then indInt (A x) else 0) (3 ^ (n + 1))
        let c1 := intFinSum (fun x => if f3Dot (n + 1) gam0 x = 1 then indInt (A x) else 0) (3 ^ (n + 1))
        let c2 := intFinSum (fun x => if f3Dot (n + 1) gam0 x = 2 then indInt (A x) else 0) (3 ^ (n + 1))
        have hc0_ih : (n + 1 : Int) * c0 <= 2 * N0 := by
          unfold c0
          rw [hyperplane_slice_card n k gam0 0 A hk (by omega) hgk]
          exact meshulam_capset_bound n _ (hyperplane_slice_is_capset n k gam0 0 A hk (by omega) hgk hcap)
        have hc1_ih : (n + 1 : Int) * c1 <= 2 * N0 := by
          unfold c1
          rw [hyperplane_slice_card n k gam0 1 A hk (by omega) hgk]
          exact meshulam_capset_bound n _ (hyperplane_slice_is_capset n k gam0 1 A hk (by omega) hgk hcap)
        have hc2_ih : (n + 1 : Int) * c2 <= 2 * N0 := by
          unfold c2
          rw [hyperplane_slice_card n k gam0 2 A hk (by omega) hgk]
          exact meshulam_capset_bound n _ (hyperplane_slice_is_capset n k gam0 2 A hk (by omega) hgk hcap)
        have hnorm_scaled :
            ((n + 1 : Int) * (n + 1 : Int)) * B_norm <=
            (2 * N - (n + 1 : Int) * a) * (2 * N - (n + 1 : Int) * a) := by
          have hhyp := Eis.hyperplane_norm_le ((n + 1 : Int) * c0) ((n + 1 : Int) * c1) ((n + 1 : Int) * c2)
                         (2 * N0) hc0_ih hc1_ih hc2_ih
          have h3M : 3 * (2 * N0) - ((n + 1 : Int) * c0 + (n + 1 : Int) * c1 + (n + 1 : Int) * c2) =
                     2 * N - (n + 1 : Int) * a := by
            have hsum : c0 + c1 + c2 = a := hfib.2
            grind
          have hnorm_eq : Eis.norm ⟨(n + 1 : Int) * c0 - (n + 1 : Int) * c2,
                                    (n + 1 : Int) * c1 - (n + 1 : Int) * c2⟩ =
                          ((n + 1 : Int) * (n + 1 : Int)) * B_norm := by
            unfold B_norm
            rw [hfib.1]
            unfold Eis.norm
            grind
          rw [h3M, hnorm_eq] at hhyp
          exact hhyp
        -- Step 5: Combine `hfourier_lb` and `hnorm_scaled` -> `(n+3)*a <= 2*N + (n+1)` -> CONTRADICTION
        have ha_pos : 0 < a := by
          by_cases ha0 : a = 0
          · rw [ha0] at hgt
            simp at hgt
            omega
          · omega
        have hf_red : (a * a - N) * (a * a - N) <= B_norm * ((N - a) * (N - a)) := by
          have hl : (a * a * a - N * a) * (a * a * a - N * a) = (a * a) * ((a * a - N) * (a * a - N)) := by grind
          have hr : B_norm * ((N * a - a * a) * (N * a - a * a)) = (a * a) * (B_norm * ((N - a) * (N - a))) := by grind
          rw [hl, hr] at hfourier_lb
          by_cases hle : (a * a - N) * (a * a - N) <= B_norm * ((N - a) * (N - a))
          · exact hle
          · exfalso
            have hm := Int.mul_lt_mul_of_pos_left
                         (by omega : B_norm * ((N - a) * (N - a)) < (a * a - N) * (a * a - N))
                         (Int.mul_pos ha_pos ha_pos)
            omega
        have hcomb_sq : ((n + 1 : Int) * (a * a - N)) * ((n + 1 : Int) * (a * a - N)) <=
                        ((2 * N - (n + 1 : Int) * a) * (N - a)) * ((2 * N - (n + 1 : Int) * a) * (N - a)) := by
          have hm1 := Int.mul_le_mul_of_nonneg_left hf_red (Eis.int_sq_nonneg (n + 1 : Int))
          have hm2 := Int.mul_le_mul_of_nonneg_right hnorm_scaled (Eis.int_sq_nonneg (N - a))
          have hr1 : ((n + 1 : Int) * (n + 1 : Int)) * ((a * a - N) * (a * a - N)) =
                     ((n + 1 : Int) * (a * a - N)) * ((n + 1 : Int) * (a * a - N)) := by grind
          have hr2 : ((n + 1 : Int) * (n + 1 : Int)) * (B_norm * ((N - a) * (N - a))) =
                     (((n + 1 : Int) * (n + 1 : Int)) * B_norm) * ((N - a) * (N - a)) := by grind
          have hr3 : ((2 * N - (n + 1 : Int) * a) * (2 * N - (n + 1 : Int) * a)) * ((N - a) * (N - a)) =
                     ((2 * N - (n + 1 : Int) * a) * (N - a)) * ((2 * N - (n + 1 : Int) * a) * (N - a)) := by grind
          rw [hr1, hr2] at hm1
          rw [hr3] at hm2
          exact Int.le_trans hm1 hm2
        have hrhs_nn : 0 <= (2 * N - (n + 1 : Int) * a) * (N - a) := by
          have ha_2N : (n + 1 : Int) * a <= 2 * N := by
            have hsum : c0 + c1 + c2 = a := hfib.2
            have hdist : (n + 1 : Int) * a =
                (n + 1 : Int) * c0 + (n + 1 : Int) * c1 + (n + 1 : Int) * c2 := by
              rw [← hsum, Int.mul_add, Int.mul_add]
            omega
          exact Int.mul_nonneg (by omega) (by omega)
        have hlin_bound : (n + 1 : Int) * (a * a - N) <= (2 * N - (n + 1 : Int) * a) * (N - a) :=
          int_le_of_sq_le_sq hrhs_nn hcomb_sq
        have hcancel : N * ((n + 3 : Int) * a) <= N * (2 * N + (n + 1 : Int)) := by grind
        have hfinal_a : (n + 3 : Int) * a <= 2 * N + (n + 1 : Int) := by
          by_cases hle : (n + 3 : Int) * a <= 2 * N + (n + 1 : Int)
          · exact hle
          · exfalso
            have hm := Int.mul_lt_mul_of_pos_left
                         (by omega : 2 * N + (n + 1 : Int) < (n + 3 : Int) * a) hN_pos
            omega
        have hm_l := Int.mul_lt_mul_of_pos_right hgt (by omega : 0 < (n + 3 : Int))
        have hm_r := Int.mul_le_mul_of_nonneg_left hfinal_a (by omega : 0 <= (n + 2 : Int))
        have hcontra : 2 * N * (n + 3 : Int) < (n + 2 : Int) * (2 * N + (n + 1 : Int)) := by grind
        have hmargin : (n + 1 : Int) * (n + 2 : Int) <= 2 * N := hg.2
        grind

/-! ### Non-Vacuity Witness: Exact 4-Point Cap Set in `F_3^2` -/

/-- Non-vacuity check: `{0, 1, 3, 4} ⊆ F_3^2` (i.e., `{0,1}^2`) is a valid cap set
    of cardinality `4`, confirming `IsCapSet` is non-vacuous and saturates the known
    maximum cap-set size in `F_3^2` (under the Meshulam bound `3 * 4 <= 2 * 9`). -/
theorem nonvacuity_capset_f3_2 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
    IsCapSet 2 A ∧ setCardInt (3 ^ 2) A = 4 := by
  dsimp only
  constructor
  · intro x y z _ _ _ hAx hAy hAz hsum
    simp only [Bool.or_eq_true, beq_iff_eq] at hAx hAy hAz
    rcases hAx with ((rfl | rfl) | rfl) | rfl <;>
    rcases hAy with ((rfl | rfl) | rfl) | rfl <;>
    rcases hAz with ((rfl | rfl) | rfl) | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (simp [f3Add] at hsum)
  · decide

end Erdos142.MeshulamF3
