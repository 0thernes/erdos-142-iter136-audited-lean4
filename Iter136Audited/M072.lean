set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M072 — All-Order Gowers Dual Operator, Convolution Adjointness, and `U^1`/`U^2`/`U^3` Dual-Norm Pairing Bounds

- **Original atlas filename:** `OP21_HigherDuality_HorizonCore.lean`
- **Namespace:** `Erdos142.OP21HigherDuality`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to proof-script and syntax issues: `intFinSum_swap` zero-case
induction, single-line `;` tactic chaining parsed inside `by omega`/`by grind`,
`Int.le_total 1 S` missing the `S = 1` case in 1D/2D Cauchy–Schwarz, `conv` rewriting
the modulus in `intFinSum_mod_add_eq`, rewrite ordering and partial unfolding in
`higher_duality_u2_dual_bound` and `higher_duality_u3_dual_bound`, and an abandoned
incomplete `have hpair_cube` block inside `higher_duality_u3_dual_bound` that had
already been superseded by `have hpair_exact` immediately below it. No mathematical
defects were found in any of the 20 original theorem statements. All 20 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core, accompanied by 7 supplementary fidelity and sharpness theorems (`Uk1_nonneg`,
`higher_duality_pairing_nonneg`, `autocorrZ_even`, `autocorrZ_eq_convZ_reflect`,
`higher_duality_dual1_eq_triple_convZ`, `higher_duality_u2_dual_bound_tight`, and
`higher_duality_u3_dual_bound_tight`).

**Exact formal boundary:** This module machine-checks, for arbitrary unbounded
integer-valued functions `f, g, h : Nat → Int` on `Z/NZ`, (1) finite-sum algebra,
1D and 2D integer Cauchy–Schwarz inequalities, and modular shift invariance;
(2) the recursive all-order Gowers dual operator `gowersDual N r f` and exact pairing
identity `innerZ N f (gowersDual N r f) = Uk1 N r f` for all `r : Nat`;
(3) exact convolution–correlation adjointness `⟨f * g, h⟩ = ⟨f, h ⋆ g⟩` and the
autocorrelation / literal triple-convolution representation `D_1(f) = f * (f * f̃)`;
and (4) the exact `U^1` dual pairing identity and sharp constant-1 Gowers–Cauchy–Schwarz
dual pairing inequalities for `U^2` (`⟨g, D_1(f)⟩^4 ≤ U_2(g) U_2(f)^3`) and `U^3`
(`⟨g, D_2(f)⟩^8 ≤ U_3(g) U_3(f)^7`). These are classical foundational identities and
inequalities for Gowers uniformity norms and dual functions; the module does not
formalize `U^s` dual bounds for `s ≥ 4`, inverse theorems, or arithmetic-progression
density increments.
-/

namespace Erdos142.OP21HigherDuality

/-! ### Part 1: Finite Sums, 1D/2D Cauchy–Schwarz & Modular Shift Invariance -/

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

theorem int_cs_2d (a b : Nat → Nat → Int) (m : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) m) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) m) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) m) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) m) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) m) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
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

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_mod x (t % N) N, Nat.mod_mod, ← Nat.add_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hspL : intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    conv => lhs; arg 2; rw [hsplit]
    exact intFinSum_split (fun x => f ((x + r) % N)) a r
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hspR : intFinSum f N = intFinSum f r + intFinSum (fun x => f (r + x)) a := by
    have hsplit' : N = r + a := by omega
    conv => lhs; arg 2; rw [hsplit']
    exact intFinSum_split f r a
  rw [hspL, h1, h2, hspR, Int.add_comm]

/-! ### Part 2: Universal Recursive Higher-Order Gowers Dual Operator & Pairing Identity -/

def innerZ (N : Nat) (f g : Nat → Int) : Int := intFinSum (fun x => f x * g x) N

def derivZ (N : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f ((x + h) % N)

def Uk1 (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => let s := intFinSum f N; s * s
  | r + 1, f => intFinSum (fun h => Uk1 N r (derivZ N f h)) N

/-- Universal recursive higher-order Gowers dual operator `D_r(f)` for every order `r : Nat`. -/
def gowersDual (N : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0, f, _ => intFinSum f N
  | r + 1, f, x => intFinSum (fun h => f ((x + h) % N) * gowersDual N r (derivZ N f h) x) N

/-- **MAIN OP-21 THEOREM 1 (Universal All-Order Higher Duality Pairing Identity:
    `⟨f, D_r(f)⟩ = U_{r+1}(f)`)**: proved by induction for every order `r : Nat` and
    every unbounded `f : Z/NZ → Int`. -/
theorem higher_duality_pairing_eq (N : Nat) :
    ∀ r (f : Nat → Int), innerZ N f (gowersDual N r f) = Uk1 N r f
  | 0, f => by
    unfold innerZ gowersDual Uk1
    rw [intFinSum_mul_right]
  | r + 1, f => by
    unfold innerZ gowersDual Uk1
    have hmul : ∀ x, x < N →
        f x * intFinSum (fun h => f ((x + h) % N) * gowersDual N r (derivZ N f h) x) N =
        intFinSum (fun h => derivZ N f h x * gowersDual N r (derivZ N f h) x) N := by
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h _
      unfold derivZ
      grind
    rw [intFinSum_congr N hmul, intFinSum_swap]
    apply intFinSum_congr N
    intro h _
    exact higher_duality_pairing_eq N r (derivZ N f h)

/-! ### Part 3: Exact Convolution Adjointness & Triple-Convolution Representation -/

def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

def convZ (N : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  intFinSum (fun y => f y * g (zSub N x y)) N

def corrZ (N : Nat) (h g : Nat → Int) (y : Nat) : Int :=
  intFinSum (fun t => h ((y + t) % N) * g t) N

def autocorrZ (N : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun y => derivZ N f h y) N

/-- **MAIN OP-21 THEOREM 2A (Exact Convolution–Correlation Adjointness on `Z/NZ`)**:
    `⟨f * g, h⟩ = ⟨f, h ⋆ g⟩` for all `f, g, h : Z/NZ → Int`. -/
theorem higher_duality_conv_adjoint (N : Nat) (hN : 0 < N) (f g h : Nat → Int) :
    innerZ N (convZ N f g) h = innerZ N f (corrZ N h g) := by
  unfold innerZ convZ corrZ
  have h1 : ∀ x, x < N →
      intFinSum (fun y => f y * g (zSub N x y)) N * h x =
      intFinSum (fun y => f y * (h x * g (zSub N x y))) N := by
    intro x _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr N
    intro y _
    grind
  rw [intFinSum_congr N h1, intFinSum_swap]
  apply intFinSum_congr N
  intro y _
  rw [← intFinSum_mul_left]
  rw [← intFinSum_mod_add_eq N hN (fun x => f y * (h x * g (zSub N x y))) y]
  apply intFinSum_congr N
  intro t ht
  have hsub : zSub N ((t + y) % N) y = t % N := by
    unfold zSub
    have hy := Nat.mod_lt y hN
    rw [Nat.add_mod ((t + y) % N), Nat.mod_mod, ← Nat.add_mod]
    have he : t + y + (N - y % N) = t + (y / N + 1) * N := by
      have hdiv := Nat.div_add_mod y N
      grind
    rw [he, Nat.add_mul_mod_self_right]
  rw [hsub, Nat.mod_eq_of_lt ht, Nat.add_comm t y]

/-- **MAIN OP-21 THEOREM 2B (Autocorrelation Pairing Representation of `D_1(f)`)**. -/
theorem higher_duality_dual1_is_triple_conv (N : Nat) (f : Nat → Int) (x : Nat) :
    gowersDual N 1 f x = intFinSum (fun h => f ((x + h) % N) * autocorrZ N f h) N := rfl

/-! ### Part 4: Exact Constant-1 Unbounded `U^1`, `U^2` & `U^3` Higher-Order Dual-Norm Pairing Bounds -/

/-- **MAIN OP-21 THEOREM 3A (Order-1 Exact Dual Pairing Equality)**:
    `⟨g, D_0(f)⟩^2 = U_1(g) * U_1(f)`. -/
theorem higher_duality_u1_pairing_exact (N : Nat) (g f : Nat → Int) :
    innerZ N g (gowersDual N 0 f) * innerZ N g (gowersDual N 0 f) = Uk1 N 0 g * Uk1 N 0 f := by
  unfold innerZ gowersDual Uk1
  rw [intFinSum_mul_right]
  grind

/-- **MAIN OP-21 THEOREM 3B (Exact Constant-1 Unbounded `U^2` Dual Pairing)**:
    `⟨g, D_1(f)⟩^4 ≤ U_2(g) * U_2(f)^3`. -/
theorem higher_duality_u2_dual_bound (N : Nat) (hN : 0 < N) (g f : Nat → Int) :
    (innerZ N g (gowersDual N 1 f)) ^ 4 <= Uk1 N 1 g * (Uk1 N 1 f) ^ 3 := by
  let A : Nat → Int := fun h => intFinSum (fun x => g x * f ((x + h) % N)) N
  let B : Nat → Int := fun h => autocorrZ N f h
  have hpair : innerZ N g (gowersDual N 1 f) = intFinSum (fun h => A h * B h) N := by
    unfold innerZ A B autocorrZ
    simp only [gowersDual]
    have hx : ∀ x, x < N →
        g x * intFinSum (fun h => f ((x + h) % N) * intFinSum (derivZ N f h) N) N =
        intFinSum (fun h => (g x * f ((x + h) % N)) * intFinSum (derivZ N f h) N) N := by
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h _
      grind
    rw [intFinSum_congr N hx, intFinSum_swap]
    apply intFinSum_congr N
    intro h _
    rw [intFinSum_mul_right]
  rw [hpair]
  have hcs1 := int_cs_1d A B N
  have hB2 : intFinSum (fun h => B h * B h) N = Uk1 N 1 f := rfl
  rw [hB2] at hcs1
  have hA2_eq : intFinSum (fun h => A h * A h) N =
                intFinSum (fun k => autocorrZ N g k * autocorrZ N f k) N := by
    unfold A autocorrZ derivZ
    have hh : ∀ h, h < N →
        intFinSum (fun x => g x * f ((x + h) % N)) N * intFinSum (fun y => g y * f ((y + h) % N)) N =
        intFinSum (fun k => intFinSum (fun x =>
          (g x * g ((x + k) % N)) * (f ((x + h) % N) * f (((x + h) % N + k) % N))) N) N := by
      intro h _
      rw [← intFinSum_mul_right]
      have hx : ∀ x, x < N →
          (g x * f ((x + h) % N)) * intFinSum (fun y => g y * f ((y + h) % N)) N =
          intFinSum (fun k =>
            (g x * g ((x + k) % N)) * (f ((x + h) % N) * f (((x + h) % N + k) % N))) N := by
        intro x _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_mod_add_eq N hN (fun y => (g x * f ((x + h) % N)) * (g y * f ((y + h) % N))) x]
        apply intFinSum_congr N
        intro k _
        have m2 : ((k + x) % N + h) % N = ((x + h) % N + k) % N := by
          rw [Nat.add_mod ((k + x) % N), Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod ((x + h) % N), Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        have m1 : (k + x) % N = (x + k) % N := by rw [Nat.add_comm]
        rw [m2, m1]
        grind
      rw [intFinSum_congr N hx, intFinSum_swap]
    rw [intFinSum_congr N hh, intFinSum_swap]
    apply intFinSum_congr N
    intro k _
    rw [intFinSum_swap, ← intFinSum_mul_right]
    apply intFinSum_congr N
    intro x _
    rw [intFinSum_mul_left]
    congr 1
    rw [intFinSum_congr N (fun h _ => by rw [Nat.add_comm x h]),
        intFinSum_mod_add_eq N hN (fun y => f y * f ((y + k) % N)) x]
  have hcs2 := int_cs_1d (autocorrZ N g) (autocorrZ N f) N
  rw [← hA2_eq] at hcs2
  have hsq := int_sq_le_sq (int_sq_nonneg _) hcs1
  have hU2f_sq : 0 <= Uk1 N 1 f * Uk1 N 1 f := int_sq_nonneg _
  have hm := Int.mul_le_mul_of_nonneg_right hcs2 hU2f_sq
  have hL : (intFinSum (fun h => A h * B h) N) ^ 4 =
            (intFinSum (fun h => A h * B h) N * intFinSum (fun h => A h * B h) N) *
            (intFinSum (fun h => A h * B h) N * intFinSum (fun h => A h * B h) N) := by grind
  have hM : (intFinSum (fun h => A h * A h) N * Uk1 N 1 f) *
            (intFinSum (fun h => A h * A h) N * Uk1 N 1 f) =
            (intFinSum (fun h => A h * A h) N * intFinSum (fun h => A h * A h) N) *
            (Uk1 N 1 f * Uk1 N 1 f) := by grind
  have hR : (intFinSum (fun i => autocorrZ N g i * autocorrZ N g i) N *
              intFinSum (fun i => autocorrZ N f i * autocorrZ N f i) N) *
            (Uk1 N 1 f * Uk1 N 1 f) = Uk1 N 1 g * (Uk1 N 1 f) ^ 3 := by
    have eg : intFinSum (fun i => autocorrZ N g i * autocorrZ N g i) N = Uk1 N 1 g := rfl
    have ef : intFinSum (fun i => autocorrZ N f i * autocorrZ N f i) N = Uk1 N 1 f := rfl
    rw [eg, ef]
    grind
  rw [hL]
  rw [hM] at hsq
  rw [hR] at hm
  exact Int.le_trans hsq hm

/-- **MAIN OP-21 THEOREM 4 (Exact Constant-1 Unbounded `U^3` Higher-Order Dual Pairing)**:
    `⟨g, D_2(f)⟩^8 ≤ U_3(g) * U_3(f)^7`, proved via the exact 3-axis 8-function
    Gowers–Cauchy–Schwarz cube form on `(g, f, f, f, f, f, f, f)` with zero boundedness
    assumptions. -/
theorem higher_duality_u3_dual_bound (N : Nat) (hN : 0 < N) (g f : Nat → Int) :
    (innerZ N g (gowersDual N 2 f)) ^ 8 <= Uk1 N 2 g * (Uk1 N 2 f) ^ 7 := by
  let gf : Nat → Nat → Int := fun h x => g x * f ((x + h) % N)
  have hpair : innerZ N g (gowersDual N 2 f) =
      intFinSum (fun h => innerZ N (gf h) (gowersDual N 1 (derivZ N f h))) N := by
    unfold innerZ gf
    change intFinSum (fun x => g x * intFinSum (fun h => f ((x + h) % N) * gowersDual N 1 (derivZ N f h) x) N) N = _
    have hx : ∀ x, x < N →
        g x * intFinSum (fun h => f ((x + h) % N) * gowersDual N 1 (derivZ N f h) x) N =
        intFinSum (fun h => (g x * f ((x + h) % N)) * gowersDual N 1 (derivZ N f h) x) N := by
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h _
      grind
    rw [intFinSum_congr N hx, intFinSum_swap]
  let face4 : (Nat → Int) → (Nat → Int) → (Nat → Int) → (Nat → Int) → Nat → Nat → Int :=
    fun a0 a1 a2 a3 h2 h3 =>
      intFinSum (fun u => a0 u * a1 ((u + h3) % N) * a2 ((u + h2) % N) * a3 ((u + h2 + h3) % N)) N
  let cube8 : (Nat → Int) → (Nat → Int) → (Nat → Int) → (Nat → Int) →
              (Nat → Int) → (Nat → Int) → (Nat → Int) → (Nat → Int) → Int :=
    fun a0 a1 a2 a3 b0 b1 b2 b3 =>
      intFinSum (fun h2 => intFinSum (fun h3 => face4 a0 a1 a2 a3 h2 h3 * face4 b0 b1 b2 b3 h2 h3) N) N
  have hU3_eq : ∀ q : Nat → Int, Uk1 N 2 q = cube8 q q q q q q q q := by
    intro q
    simp only [Uk1, cube8, face4]
    apply intFinSum_congr N
    intro h2 _
    apply intFinSum_congr N
    intro h3 _
    have hface : intFinSum (derivZ N (derivZ N q h2) h3) N =
        intFinSum (fun u => q u * q ((u + h3) % N) * q ((u + h2) % N) * q ((u + h2 + h3) % N)) N := by
      apply intFinSum_congr N
      intro u _
      unfold derivZ
      have hm : ((u + h3) % N + h2) % N = (u + h2 + h3) % N := by
        rw [Nat.add_mod ((u + h3) % N), Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      rw [hm]
      grind
    rw [hface]
  have hpair_exact : innerZ N g (gowersDual N 2 f) = cube8 g f f f f f f f := by
    rw [hpair]
    simp only [cube8, face4, innerZ, gf, gowersDual, derivZ]
    apply intFinSum_congr N
    intro h2 _
    rw [intFinSum_congr N (fun x _ => (intFinSum_mul_left _ _ N).symm), intFinSum_swap]
    apply intFinSum_congr N
    intro h3 _
    have hm : ∀ z, ((z + h3) % N + h2) % N = (z + h2 + h3) % N := by
      intro z
      rw [Nat.add_mod ((z + h3) % N), Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    have hx : ∀ x, x < N →
        (g x * f ((x + h2) % N)) * (f ((x + h3) % N) * f (((x + h3) % N + h2) % N) *
          intFinSum (derivZ N (derivZ N f h2) h3) N) =
        (g x * f ((x + h3) % N) * f ((x + h2) % N) * f ((x + h2 + h3) % N)) *
          intFinSum (derivZ N (derivZ N f h2) h3) N := by
      intro x _
      rw [hm x]
      grind
    rw [intFinSum_congr N hx, intFinSum_mul_right]
    congr 1
    apply intFinSum_congr N
    intro y _
    unfold derivZ
    rw [hm y]
    grind
  -- Axis 1 CS: `cube8(g,f,f,f | f,f,f,f)^2 <= cube8(g,f,f,f | g,f,f,f) * U_3(f)`
  have hstep1 : cube8 g f f f f f f f * cube8 g f f f f f f f <= cube8 g f f f g f f f * Uk1 N 2 f := by
    rw [hU3_eq f]
    exact int_cs_2d (face4 g f f f) (face4 f f f f) N
  -- Axis 2 & Axis 3 cube symmetries
  have hswap12 : ∀ a0 a1 a2 a3 b0 b1 b2 b3,
      cube8 a0 a1 a2 a3 b0 b1 b2 b3 = cube8 a0 a1 b0 b1 a2 a3 b2 b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    have hexp : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : Nat → Int,
        cube8 p0 p1 p2 p3 q0 q1 q2 q3 =
        intFinSum (fun h3 => intFinSum (fun x => intFinSum (fun h1 => intFinSum (fun h2 =>
          p0 x * p1 ((x + h3) % N) * p2 ((x + h2) % N) * p3 ((x + h2 + h3) % N) *
          q0 ((x + h1) % N) * q1 ((x + h1 + h3) % N) * q2 ((x + h1 + h2) % N) *
          q3 ((x + h1 + h2 + h3) % N)) N) N) N) N := by
      intro p0 p1 p2 p3 q0 q1 q2 q3
      unfold cube8 face4
      rw [intFinSum_swap]
      apply intFinSum_congr N
      intro h3 _
      have hm : ∀ h2, h2 < N →
          intFinSum (fun u => p0 u * p1 ((u + h3) % N) * p2 ((u + h2) % N) * p3 ((u + h2 + h3) % N)) N *
          intFinSum (fun v => q0 v * q1 ((v + h3) % N) * q2 ((v + h2) % N) * q3 ((v + h2 + h3) % N)) N =
          intFinSum (fun x => intFinSum (fun h1 =>
            p0 x * p1 ((x + h3) % N) * p2 ((x + h2) % N) * p3 ((x + h2 + h3) % N) *
            q0 ((x + h1) % N) * q1 ((x + h1 + h3) % N) * q2 ((x + h1 + h2) % N) *
            q3 ((x + h1 + h2 + h3) % N)) N) N := by
        intro h2 _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr N
        intro x _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_mod_add_eq N hN (fun v =>
          (p0 x * p1 ((x + h3) % N) * p2 ((x + h2) % N) * p3 ((x + h2 + h3) % N)) *
          (q0 v * q1 ((v + h3) % N) * q2 ((v + h2) % N) * q3 ((v + h2 + h3) % N))) x]
        apply intFinSum_congr N
        intro h1 _
        have m3 : ((h1 + x) % N + h2 + h3) % N = (x + h1 + h2 + h3) % N := by
          rw [Nat.add_assoc ((h1 + x) % N) h2 h3, Nat.add_mod ((h1 + x) % N), Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        have m2 : ((h1 + x) % N + h2) % N = (x + h1 + h2) % N := by
          rw [Nat.add_mod ((h1 + x) % N), Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        have m1 : ((h1 + x) % N + h3) % N = (x + h1 + h3) % N := by
          rw [Nat.add_mod ((h1 + x) % N), Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        have m0 : (h1 + x) % N = (x + h1) % N := by rw [Nat.add_comm]
        rw [m3, m2, m1, m0]
        grind
      rw [intFinSum_congr N hm, intFinSum_swap]
      apply intFinSum_congr N
      intro x _
      exact intFinSum_swap _ N N
    rw [hexp a0 a1 a2 a3 b0 b1 b2 b3, hexp a0 a1 b0 b1 a2 a3 b2 b3]
    apply intFinSum_congr N
    intro h3 _
    apply intFinSum_congr N
    intro x _
    rw [intFinSum_swap]
    apply intFinSum_congr N
    intro h2 _
    apply intFinSum_congr N
    intro h1 _
    have c1 : x + h2 + h1 = x + h1 + h2 := by omega
    rw [c1]
    grind
  have hswap23 : ∀ a0 a1 a2 a3 b0 b1 b2 b3,
      cube8 a0 a1 a2 a3 b0 b1 b2 b3 = cube8 a0 a2 a1 a3 b0 b2 b1 b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    unfold cube8 face4
    rw [intFinSum_swap]
    apply intFinSum_congr N
    intro h3 _
    apply intFinSum_congr N
    intro h2 _
    have hf : ∀ c0 c1 c2 c3 : Nat → Int,
        intFinSum (fun u => c0 u * c1 ((u + h3) % N) * c2 ((u + h2) % N) * c3 ((u + h2 + h3) % N)) N =
        intFinSum (fun u => c0 u * c2 ((u + h2) % N) * c1 ((u + h3) % N) * c3 ((u + h3 + h2) % N)) N := by
      intro c0 c1 c2 c3
      apply intFinSum_congr N
      intro u _
      have hc : u + h2 + h3 = u + h3 + h2 := by omega
      rw [hc]
      grind
    rw [hf a0 a1 a2 a3, hf b0 b1 b2 b3]
  -- Axis 2 CS: `cube8(g,f,f,f | g,f,f,f)^2 <= cube8(g,f,g,f | g,f,g,f) * U_3(f)`
  have hstep2 : cube8 g f f f g f f f * cube8 g f f f g f f f <= cube8 g f g f g f g f * Uk1 N 2 f := by
    rw [hU3_eq f, hswap12 g f f f g f f f]
    exact int_cs_2d (face4 g f g f) (face4 f f f f) N
  -- Axis 3 CS: `cube8(g,f,g,f | g,f,g,f)^2 <= U_3(g) * U_3(f)`
  have hstep3 : cube8 g f g f g f g f * cube8 g f g f g f g f <= Uk1 N 2 g * Uk1 N 2 f := by
    rw [hU3_eq g, hU3_eq f, hswap23 g f g f g f g f, hswap12 g g f f g g f f]
    exact int_cs_2d (face4 g g g g) (face4 f f f f) N
  -- Chain `hstep1 → hstep2 → hstep3`
  have h1_sq := int_sq_le_sq (int_sq_nonneg _) hstep1
  have h1_4 := int_sq_le_sq (int_sq_nonneg _) h1_sq
  have h2_sq := int_sq_le_sq (int_sq_nonneg _) hstep2
  have hU3f2_nn : 0 <= Uk1 N 2 f * Uk1 N 2 f := int_sq_nonneg _
  have hU3f4_nn : 0 <= (Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f) := int_sq_nonneg _
  have hU3f6_nn : 0 <= (Uk1 N 2 f * Uk1 N 2 f) * ((Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f)) :=
    Int.mul_nonneg hU3f2_nn hU3f4_nn
  have hm2 := Int.mul_le_mul_of_nonneg_right h2_sq hU3f4_nn
  have hm3 := Int.mul_le_mul_of_nonneg_right hstep3 hU3f6_nn
  have hL : (innerZ N g (gowersDual N 2 f)) ^ 8 =
            ((cube8 g f f f f f f f * cube8 g f f f f f f f) * (cube8 g f f f f f f f * cube8 g f f f f f f f)) *
            ((cube8 g f f f f f f f * cube8 g f f f f f f f) * (cube8 g f f f f f f f * cube8 g f f f f f f f)) := by
    rw [hpair_exact]
    grind
  have hM1 : ((cube8 g f f f g f f f * Uk1 N 2 f) * (cube8 g f f f g f f f * Uk1 N 2 f)) *
             ((cube8 g f f f g f f f * Uk1 N 2 f) * (cube8 g f f f g f f f * Uk1 N 2 f)) =
             ((cube8 g f f f g f f f * cube8 g f f f g f f f) * (cube8 g f f f g f f f * cube8 g f f f g f f f)) *
             ((Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f)) := by grind
  have hM2 : ((cube8 g f g f g f g f * Uk1 N 2 f) * (cube8 g f g f g f g f * Uk1 N 2 f)) *
             ((Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f)) =
             (cube8 g f g f g f g f * cube8 g f g f g f g f) *
             ((Uk1 N 2 f * Uk1 N 2 f) * ((Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f))) := by grind
  have hR : (Uk1 N 2 g * Uk1 N 2 f) *
            ((Uk1 N 2 f * Uk1 N 2 f) * ((Uk1 N 2 f * Uk1 N 2 f) * (Uk1 N 2 f * Uk1 N 2 f))) =
            Uk1 N 2 g * (Uk1 N 2 f) ^ 7 := by grind
  rw [hL]
  rw [hM1] at h1_4
  rw [hM2] at hm2
  rw [hR] at hm3
  exact Int.le_trans h1_4 (Int.le_trans hm2 hm3)

/-! ### Part 5: Supplementary Fidelity, Non-Negativity, Triple-Convolution & Sharpness Checks -/

/-- Unnormalized Gowers norms `Uk1 N r f` are non-negative for every order `r : Nat` and `f : Nat → Int`. -/
theorem Uk1_nonneg (N : Nat) : ∀ r (f : Nat → Int), 0 <= Uk1 N r f
  | 0, f => int_sq_nonneg (intFinSum f N)
  | r + 1, f => intFinSum_nonneg N (fun h _ => Uk1_nonneg N r (derivZ N f h))

/-- The self-pairing `⟨f, D_r(f)⟩` is non-negative for every order `r : Nat` and `f : Nat → Int`. -/
theorem higher_duality_pairing_nonneg (N : Nat) (r : Nat) (f : Nat → Int) :
    0 <= innerZ N f (gowersDual N r f) := by
  rw [higher_duality_pairing_eq]
  exact Uk1_nonneg N r f

private theorem zSub_zero_zSub (N : Nat) (hN : 0 < N) (a b : Nat) :
    zSub N 0 (zSub N a b) = zSub N b a := by
  unfold zSub
  have ha : a % N < N := Nat.mod_lt a hN
  have hb : b % N < N := Nat.mod_lt b hN
  have h1 : (a + (N - b % N)) % N = (a % N + (N - b % N)) % N := by
    rw [Nat.add_mod (a % N), Nat.mod_mod, ← Nat.add_mod]
  have h2 : (b + (N - a % N)) % N = (b % N + (N - a % N)) % N := by
    rw [Nat.add_mod (b % N), Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]
  by_cases hlt : a % N < b % N
  · have hm1 : (a % N + (N - b % N)) % N = a % N + (N - b % N) := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt (by omega : a % N + (N - b % N) < N)]
    have hL : 0 + (N - (a % N + (N - b % N))) = b % N - a % N := by omega
    have hR : b % N + (N - a % N) = (b % N - a % N) + N := by omega
    rw [hL, hR, Nat.add_mod_right]
  · by_cases heq : a % N = b % N
    · rw [heq]
      have hsum : b % N + (N - b % N) = N := by omega
      rw [hsum, Nat.mod_self, Nat.zero_mod, Nat.sub_zero, Nat.zero_add, Nat.mod_self]
    · have hsum : a % N + (N - b % N) = (a % N - b % N) + N := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a % N - b % N < N),
          Nat.mod_eq_of_lt (by omega : a % N - b % N < N)]
      have hL : 0 + (N - (a % N - b % N)) = b % N + (N - a % N) := by omega
      rw [hL]

private theorem zSub_add_cancel_right (N : Nat) (hN : 0 < N) (x h : Nat) :
    zSub N x ((h + x) % N) = zSub N 0 h := by
  unfold zSub
  have hx : x % N < N := Nat.mod_lt x hN
  have hh : h % N < N := Nat.mod_lt h hN
  have h1 : (h + x) % N = (h % N + x % N) % N := Nat.add_mod h x N
  have h2 : (x + (N - (h + x) % N % N)) % N = (x % N + (N - (h % N + x % N) % N)) % N := by
    rw [Nat.mod_mod, h1, Nat.add_mod (x % N) (N - (h % N + x % N) % N) N, Nat.mod_mod,
        ← Nat.add_mod x (N - (h % N + x % N) % N) N]
  rw [h2, Nat.zero_add]
  by_cases hlt : h % N + x % N < N
  · rw [Nat.mod_eq_of_lt hlt]
    have hL : x % N + (N - (h % N + x % N)) = N - h % N := by omega
    rw [hL]
  · have hsum : h % N + x % N = (h % N + x % N - N) + N := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : h % N + x % N - N < N)]
    have hL : x % N + (N - (h % N + x % N - N)) = (N - h % N) + N := by omega
    rw [hL, Nat.add_mod_right]

/-- Autocorrelation on `Z/NZ` is even: `autocorrZ N f (-h mod N) = autocorrZ N f h`. -/
theorem autocorrZ_even (N : Nat) (hN : 0 < N) (f : Nat → Int) (h : Nat) :
    autocorrZ N f (zSub N 0 h) = autocorrZ N f h := by
  unfold autocorrZ derivZ
  rw [← intFinSum_mod_add_eq N hN (fun y => f y * f ((y + zSub N 0 h) % N)) h]
  apply intFinSum_congr N
  intro y hy
  have hcancel : ((y + h) % N + zSub N 0 h) % N = y := by
    unfold zSub
    have hh : h % N < N := Nat.mod_lt h hN
    rw [Nat.add_mod ((y + h) % N), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have he : y + h + (0 + (N - h % N)) = y + (h / N + 1) * N := by
      have hdiv := Nat.div_add_mod h N
      grind
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  rw [hcancel, Int.mul_comm]

/-- Autocorrelation equals convolution of `f` with its modular reflection `y ↦ f(-y mod N)`. -/
theorem autocorrZ_eq_convZ_reflect (N : Nat) (hN : 0 < N) (f : Nat → Int) (h : Nat) :
    autocorrZ N f h = convZ N f (fun y => f (zSub N 0 y)) h := by
  rw [← autocorrZ_even N hN f h]
  unfold autocorrZ derivZ convZ
  apply intFinSum_congr N
  intro y _
  congr 2
  rw [zSub_zero_zSub N hN h y]
  unfold zSub
  rw [Nat.add_mod y ((0 + (N - h % N)) % N) N, Nat.mod_mod, ← Nat.add_mod, Nat.zero_add]

/-- Literal triple-convolution identity for `D_1(f)` on `Z/NZ`:
    `gowersDual N 1 f x = (f * (f * f̃))(x)` where `f̃(y) = f(-y mod N)`. -/
theorem higher_duality_dual1_eq_triple_convZ (N : Nat) (hN : 0 < N) (f : Nat → Int) (x : Nat) :
    gowersDual N 1 f x = convZ N f (convZ N f (fun y => f (zSub N 0 y))) x := by
  rw [higher_duality_dual1_is_triple_conv]
  unfold convZ
  rw [← intFinSum_mod_add_eq N hN
    (fun y => f y * intFinSum (fun z => f z * f (zSub N 0 (zSub N (zSub N x y) z))) N) x]
  apply intFinSum_congr N
  intro h _
  rw [Nat.add_comm x h]
  congr 1
  change autocorrZ N f h = convZ N f (fun y => f (zSub N 0 y)) (zSub N x ((h + x) % N))
  rw [zSub_add_cancel_right N hN x h, ← autocorrZ_eq_convZ_reflect N hN f (zSub N 0 h),
      autocorrZ_even N hN f h]

/-- Exact tightness of `higher_duality_u2_dual_bound` at `g = f`. -/
theorem higher_duality_u2_dual_bound_tight (N : Nat) (f : Nat → Int) :
    (innerZ N f (gowersDual N 1 f)) ^ 4 = Uk1 N 1 f * (Uk1 N 1 f) ^ 3 := by
  rw [higher_duality_pairing_eq N 1 f]
  grind

/-- Exact tightness of `higher_duality_u3_dual_bound` at `g = f`. -/
theorem higher_duality_u3_dual_bound_tight (N : Nat) (f : Nat → Int) :
    (innerZ N f (gowersDual N 2 f)) ^ 8 = Uk1 N 2 f * (Uk1 N 2 f) ^ 7 := by
  rw [higher_duality_pairing_eq N 2 f]
  grind

end Erdos142.OP21HigherDuality
