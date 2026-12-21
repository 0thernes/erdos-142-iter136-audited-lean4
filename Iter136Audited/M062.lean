set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M062 — Exact Cyclic `Z/NZ` Gowers `U^3` Cauchy-Schwarz, Monotonicity & Popular-Shift Extraction

- **Original atlas filename:** `Z_Gowers98_U3_InverseStep.lean`
- **Namespace:** `Erdos142.ZGowers98U3Inverse`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to tactic/API issues: `intFinSum_swap` failed in the `0` base
case after `simp only [intFinSum]`, single-line `;` sequencing placed follow-up tactics
inside `by omega` / `by simp` / `by grind` blocks (`intFinSum_split`, `int_sq_nonneg`,
`int_cs_2d`), `int_cs_2d` split on `Int.le_total 1 S` (leaving `S = 1` in the `Or.inr`
branch), and Lean 4.36.0 renames `Int.ofNat_pos` to `Int.natCast_pos`. No mathematical
defects were found in any of the 22 original theorem statements. All 22 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core, together with 4 supplementary constant-1 evaluation, sharpness, and non-vacuity
checks.

**Exact formal boundary:** This module formalizes three classical preliminary
ingredients of Gowers (1998) on the cyclic group `Z/NZ` (`0 < N`) for integer-valued
functions `f : Nat → Int`:
1. The exact 8-function cyclic Gowers-Cauchy-Schwarz `U^3` inequality with constant `1`
   (`z_csg_u3_8func`), derived from 2D Cauchy-Schwarz (`z_csg_u3_axis1_step`) and exact
   cyclic axis-swap symmetries (`cube8_Z_swap23`, `cube8_Z_swap12`).
2. Exact unbounded cyclic Gowers monotonicity `U2_Z N f ^ 2 <= N^2 * U3_Z N f`
   (`z_u2_sq_le_n2_u3`), which is sharp on constant functions
   (`z_u2_u3_const_sharp`).
3. The popular-shift averaging extraction `U3_Z N f <= 2 * N^3 * |H_pop|`
   (`z_u3_popular_shift_set`) for bounded integer functions satisfying `f(x)^2 <= 1`
   (i.e. `f(x) ∈ {-1, 0, 1}`).

Despite the namespace name, this module does **not** formalize the full Gowers (1998)
or Green–Tao `U^3(Z/NZ)` inverse theorem (no Fourier frequency extraction,
Balog–Szemerédi–Gowers, Freiman/Bohr linear-phase extraction, or quadratic phase
correlation) and does not treat unscaled rational balanced indicators `1_A - α`.
-/

namespace Erdos142.ZGowers98U3Inverse

/-! ### Part 1: Finite Sums, 2D Cauchy-Schwarz & Exact Modular Shift Invariance -/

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
  | k + 1 => by
    simp [intFinSum, intFinSum_zero k]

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

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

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

private theorem nat_mod_add_left (a b N : Nat) : (a % N + b) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_comm x (t % N), nat_mod_add_left, Nat.add_comm]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hLsp : intFinSum (fun x => f ((x + r) % N)) N =
              intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    calc intFinSum (fun x => f ((x + r) % N)) N
        = intFinSum (fun x => f ((x + r) % N)) (a + r) :=
          congrArg (intFinSum (fun x => f ((x + r) % N))) hsplit
      _ = intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r :=
          intFinSum_split (fun x => f ((x + r) % N)) a r
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hRsp : intFinSum f N = intFinSum f r + intFinSum (fun x => f (r + x)) a := by
    calc intFinSum f N
        = intFinSum f (r + a) := congrArg (intFinSum f) (by omega : N = r + a)
      _ = intFinSum f r + intFinSum (fun x => f (r + x)) a := intFinSum_split f r a
  rw [hLsp, h1, h2, hRsp, Int.add_comm]

/-! ### Part 2: Exact 8-Function Cyclic Cube Form & Axis Symmetries on `Z/NZ` -/

def derivZ (N : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f ((x + h) % N)

def U2_Z (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => let s := intFinSum (fun x => derivZ N f h x) N; s * s) N

def U3_Z (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h2 => intFinSum (fun h3 =>
    let s := intFinSum (fun x => f x * f ((x + h3) % N) * f ((x + h2) % N) * f ((x + h2 + h3) % N)) N
    s * s) N) N

/-- Canonical 8-function cyclic cube inner product:
    `cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 =
       ∑_{h2, h3 < N} (∑_{u < N} f000(u) f001(u+h3) f010(u+h2) f011(u+h2+h3)) *
                      (∑_{v < N} f100(v) f101(v+h3) f110(v+h2) f111(v+h2+h3))`. -/
def face4 (N : Nat) (g0 g1 g2 g3 : Nat → Int) (h2 h3 : Nat) : Int :=
  intFinSum (fun u => g0 u * g1 ((u + h3) % N) * g2 ((u + h2) % N) * g3 ((u + h2 + h3) % N)) N

def cube8_Z (N : Nat) (f000 f001 f010 f011 f100 f101 f110 f111 : Nat → Int) : Int :=
  intFinSum (fun h2 => intFinSum (fun h3 =>
    face4 N f000 f001 f010 f011 h2 h3 * face4 N f100 f101 f110 f111 h2 h3) N) N

theorem cube8_Z_self_eq_U3 (N : Nat) (f : Nat → Int) :
    cube8_Z N f f f f f f f f = U3_Z N f := rfl

theorem cube8_Z_nonneg_sym (N : Nat) (g0 g1 g2 g3 : Nat → Int) :
    0 <= cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3 :=
  intFinSum_nonneg N (fun _ _ => intFinSum_nonneg N (fun _ _ => int_sq_nonneg _))

/-- Exact Axis-1 Cauchy-Schwarz-Gowers step on `Z/NZ` via 2D Cauchy-Schwarz. -/
theorem z_csg_u3_axis1_step (N : Nat) (f000 f001 f010 f011 f100 f101 f110 f111 : Nat → Int) :
    cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 * cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 <=
      cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111 :=
  int_cs_2d (face4 N f000 f001 f010 f011) (face4 N f100 f101 f110 f111) N

/-- Exact Axis-(2,3) swap symmetry of `cube8_Z`. -/
theorem cube8_Z_swap23 (N : Nat) (f000 f001 f010 f011 f100 f101 f110 f111 : Nat → Int) :
    cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 =
    cube8_Z N f000 f010 f001 f011 f100 f110 f101 f111 := by
  unfold cube8_Z face4
  rw [intFinSum_swap]
  apply intFinSum_congr N
  intro h3 _
  apply intFinSum_congr N
  intro h2 _
  congr 1 <;>
    (apply intFinSum_congr N
     intro u _
     have hc : u + h2 + h3 = u + h3 + h2 := by omega
     rw [hc]
     grind)

/-- Exact Axis-(1,2) swap symmetry of `cube8_Z` (`h1 ↔ h2` via `v = (u + h1) % N`). -/
theorem cube8_Z_swap12 (N : Nat) (hN : 0 < N) (f000 f001 f010 f011 f100 f101 f110 f111 : Nat → Int) :
    cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 =
    cube8_Z N f000 f001 f100 f101 f010 f011 f110 f111 := by
  have hexp : ∀ a000 a001 a010 a011 a100 a101 a110 a111 : Nat → Int,
      cube8_Z N a000 a001 a010 a011 a100 a101 a110 a111 =
      intFinSum (fun h3 => intFinSum (fun x => intFinSum (fun h1 => intFinSum (fun h2 =>
        a000 x * a001 ((x + h3) % N) * a010 ((x + h2) % N) * a011 ((x + h2 + h3) % N) *
        a100 ((x + h1) % N) * a101 ((x + h1 + h3) % N) * a110 ((x + h1 + h2) % N) * a111 ((x + h1 + h2 + h3) % N)) N) N) N) N := by
    intro a000 a001 a010 a011 a100 a101 a110 a111
    unfold cube8_Z face4
    rw [intFinSum_swap]
    apply intFinSum_congr N
    intro h3 _
    have hmul : ∀ h2, h2 < N →
        intFinSum (fun u => a000 u * a001 ((u + h3) % N) * a010 ((u + h2) % N) * a011 ((u + h2 + h3) % N)) N *
        intFinSum (fun v => a100 v * a101 ((v + h3) % N) * a110 ((v + h2) % N) * a111 ((v + h2 + h3) % N)) N =
        intFinSum (fun x => intFinSum (fun h1 =>
          a000 x * a001 ((x + h3) % N) * a010 ((x + h2) % N) * a011 ((x + h2 + h3) % N) *
          a100 ((x + h1) % N) * a101 ((x + h1 + h3) % N) * a110 ((x + h1 + h2) % N) * a111 ((x + h1 + h2 + h3) % N)) N) N := by
      intro h2 _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr N
      intro x _
      rw [← intFinSum_mul_left]
      rw [← intFinSum_mod_add_eq N hN (fun v =>
        (a000 x * a001 ((x + h3) % N) * a010 ((x + h2) % N) * a011 ((x + h2 + h3) % N)) *
        (a100 v * a101 ((v + h3) % N) * a110 ((v + h2) % N) * a111 ((v + h2 + h3) % N))) x]
      apply intFinSum_congr N
      intro h1 _
      have m0 : (h1 + x) % N = (x + h1) % N := by rw [Nat.add_comm]
      have m1 : ((h1 + x) % N + h3) % N = (x + h1 + h3) % N := by
        rw [nat_mod_add_left]
        congr 1
        omega
      have m2 : ((h1 + x) % N + h2) % N = (x + h1 + h2) % N := by
        rw [nat_mod_add_left]
        congr 1
        omega
      have m3 : ((h1 + x) % N + h2 + h3) % N = (x + h1 + h2 + h3) % N := by
        rw [Nat.add_assoc ((h1 + x) % N) h2 h3, nat_mod_add_left]
        congr 1
        omega
      rw [m1, m2, m3, m0]
      grind
    rw [intFinSum_congr N hmul, intFinSum_swap]
    apply intFinSum_congr N
    intro x _
    exact intFinSum_swap _ N N
  rw [hexp f000 f001 f010 f011 f100 f101 f110 f111, hexp f000 f001 f100 f101 f010 f011 f110 f111]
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

/-- Exact 8-function cyclic Cauchy-Schwarz-Gowers `U^3` inequality (constant `1`):
    for every `N > 0` and any 8 unbounded functions `f000..f111 : Nat → Int`,
    `(cube8_Z N f000..f111) ^ 8 <= ∏_{e ∈ {0,1}^3} U3_Z N f_e`. -/
theorem z_csg_u3_8func (N : Nat) (hN : 0 < N) (f000 f001 f010 f011 f100 f101 f110 f111 : Nat → Int) :
    (cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111) ^ 8 <=
      U3_Z N f000 * U3_Z N f001 * U3_Z N f010 * U3_Z N f011 *
      U3_Z N f100 * U3_Z N f101 * U3_Z N f110 * U3_Z N f111 := by
  have hhalf : ∀ g0 g1 g2 g3 : Nat → Int,
      (cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3) ^ 4 <= U3_Z N g0 * U3_Z N g1 * U3_Z N g2 * U3_Z N g3 := by
    intro g0 g1 g2 g3
    have ha2 : cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3 * cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3 <=
               cube8_Z N g0 g1 g0 g1 g0 g1 g0 g1 * cube8_Z N g2 g3 g2 g3 g2 g3 g2 g3 := by
      have h := z_csg_u3_axis1_step N g0 g1 g0 g1 g2 g3 g2 g3
      rw [← cube8_Z_swap12 N hN g0 g1 g2 g3 g0 g1 g2 g3] at h
      exact h
    have ha3 : ∀ a b : Nat → Int,
        cube8_Z N a b a b a b a b * cube8_Z N a b a b a b a b <= U3_Z N a * U3_Z N b := by
      intro a b
      have h := z_csg_u3_axis1_step N a a a a b b b b
      have hs : cube8_Z N a b a b a b a b = cube8_Z N a a a a b b b b := by
        rw [cube8_Z_swap23, cube8_Z_swap12 N hN]
      rw [← hs] at h
      exact h
    have hsq := int_sq_le_sq (int_sq_nonneg _) ha2
    have hL4 : (cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3) ^ 4 =
               (cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3 * cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3) *
               (cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3 * cube8_Z N g0 g1 g2 g3 g0 g1 g2 g3) := by grind
    have hR : (cube8_Z N g0 g1 g0 g1 g0 g1 g0 g1 * cube8_Z N g2 g3 g2 g3 g2 g3 g2 g3) *
              (cube8_Z N g0 g1 g0 g1 g0 g1 g0 g1 * cube8_Z N g2 g3 g2 g3 g2 g3 g2 g3) =
              (cube8_Z N g0 g1 g0 g1 g0 g1 g0 g1 * cube8_Z N g0 g1 g0 g1 g0 g1 g0 g1) *
              (cube8_Z N g2 g3 g2 g3 g2 g3 g2 g3 * cube8_Z N g2 g3 g2 g3 g2 g3 g2 g3) := by grind
    rw [hL4]
    rw [hR] at hsq
    have hm := Int.mul_le_mul (ha3 g0 g1) (ha3 g2 g3) (int_sq_nonneg _)
      (Int.mul_nonneg (cube8_Z_nonneg_sym N g0 g0 g0 g0) (cube8_Z_nonneg_sym N g1 g1 g1 g1))
    have hre : (U3_Z N g0 * U3_Z N g1) * (U3_Z N g2 * U3_Z N g3) =
               U3_Z N g0 * U3_Z N g1 * U3_Z N g2 * U3_Z N g3 := by grind
    rw [hre] at hm
    exact Int.le_trans hsq hm
  have h1 := z_csg_u3_axis1_step N f000 f001 f010 f011 f100 f101 f110 f111
  have h2 := int_sq_le_sq (int_sq_nonneg _) h1
  have h4 := int_sq_le_sq (int_sq_nonneg _) h2
  have hL8 : (cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111) ^ 8 =
             ((cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 * cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111) *
              (cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 * cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111)) *
             ((cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 * cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111) *
              (cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111 * cube8_Z N f000 f001 f010 f011 f100 f101 f110 f111)) := by grind
  have hR4 : ((cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) *
              (cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111)) *
             ((cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) *
              (cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111)) =
             (cube8_Z N f000 f001 f010 f011 f000 f001 f010 f011) ^ 4 * (cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) ^ 4 := by grind
  rw [hL8]
  rw [hR4] at h4
  have hnn1 : 0 <= (cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) ^ 4 := by
    have hpow : (cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) ^ 4 =
           (cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) *
           (cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111 * cube8_Z N f100 f101 f110 f111 f100 f101 f110 f111) := by grind
    rw [hpow]
    exact int_sq_nonneg _
  have hnn2 : 0 <= U3_Z N f000 * U3_Z N f001 * U3_Z N f010 * U3_Z N f011 :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (Int.mul_nonneg (cube8_Z_nonneg_sym N f000 f000 f000 f000) (cube8_Z_nonneg_sym N f001 f001 f001 f001))
        (cube8_Z_nonneg_sym N f010 f010 f010 f010))
      (cube8_Z_nonneg_sym N f011 f011 f011 f011)
  have hm := Int.mul_le_mul (hhalf f000 f001 f010 f011) (hhalf f100 f101 f110 f111) hnn1 hnn2
  have hre : (U3_Z N f000 * U3_Z N f001 * U3_Z N f010 * U3_Z N f011) *
             (U3_Z N f100 * U3_Z N f101 * U3_Z N f110 * U3_Z N f111) =
             U3_Z N f000 * U3_Z N f001 * U3_Z N f010 * U3_Z N f011 *
             U3_Z N f100 * U3_Z N f101 * U3_Z N f110 * U3_Z N f111 := by grind
  rw [hre] at hm
  exact Int.le_trans h4 hm

/-! ### Part 3: Exact Unbounded `U^2 <= U^3` Monotonicity & Popular-Shift Extraction on `Z/NZ` -/

/-- Exact unbounded cyclic Gowers monotonicity `U2_Z(f)^2 <= N^2 * U3_Z(f)`,
    derived in one 2D Cauchy-Schwarz step via `z_csg_u3_axis1_step`. -/
theorem z_u2_sq_le_n2_u3 (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    U2_Z N f * U2_Z N f <= ((N : Int) * (N : Int)) * U3_Z N f := by
  have h1 := z_csg_u3_axis1_step N f f f f (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have hL : cube8_Z N f f f f (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) = (N : Int) * U2_Z N f := by
    unfold cube8_Z face4 U2_Z derivZ
    have hcon : ∀ h2, h2 < N →
        intFinSum (fun h3 =>
          intFinSum (fun u => f u * f ((u + h3) % N) * f ((u + h2) % N) * f ((u + h2 + h3) % N)) N *
          intFinSum (fun _ => (1 : Int) * 1 * 1 * 1) N) N =
        (N : Int) * (intFinSum (fun u => f u * f ((u + h2) % N)) N * intFinSum (fun u => f u * f ((u + h2) % N)) N) := by
      intro h2 _
      have hN1 : intFinSum (fun _ => (1 : Int) * 1 * 1 * 1) N = (N : Int) := by
        simp [intFinSum_const]
      rw [hN1, intFinSum_mul_right, Int.mul_comm]
      congr 1
      rw [intFinSum_swap]
      rw [← intFinSum_mul_right]
      apply intFinSum_congr N
      intro u _
      have hin : ∀ h3, h3 < N →
          f u * f ((u + h3) % N) * f ((u + h2) % N) * f ((u + h2 + h3) % N) =
          (f u * f ((u + h2) % N)) * (f ((h3 + u) % N) * f (((h3 + u) % N + h2) % N)) := fun h3 _ => by
        have m1 : (h3 + u) % N = (u + h3) % N := by rw [Nat.add_comm]
        have m2 : ((h3 + u) % N + h2) % N = (u + h2 + h3) % N := by
          rw [nat_mod_add_left]
          congr 1
          omega
        rw [m2, m1]
        grind
      rw [intFinSum_congr N hin, intFinSum_mul_left, intFinSum_mod_add_eq N hN (fun v => f v * f ((v + h2) % N)) u]
    rw [intFinSum_congr N hcon, intFinSum_mul_left]
  have hR : cube8_Z N (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
            ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) := by
    unfold cube8_Z face4
    simp only [intFinSum_const, Int.mul_one]
    grind
  rw [hL, hR, cube8_Z_self_eq_U3] at h1
  have hN2_pos : (0 : Int) < (N : Int) * (N : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hN) (Int.natCast_pos.mpr hN)
  have hl : ((N : Int) * U2_Z N f) * ((N : Int) * U2_Z N f) =
            ((N : Int) * (N : Int)) * (U2_Z N f * U2_Z N f) := by grind
  have hr : U3_Z N f * (((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) =
            ((N : Int) * (N : Int)) * (((N : Int) * (N : Int)) * U3_Z N f) := by grind
  rw [hl, hr] at h1
  by_cases hle : U2_Z N f * U2_Z N f <= ((N : Int) * (N : Int)) * U3_Z N f
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : ((N : Int) * (N : Int)) * U3_Z N f < U2_Z N f * U2_Z N f) hN2_pos
    omega

/-- Exact cyclic Gowers (1998) popular-shift extraction on `Z/NZ`:
    for every bounded integer function `f : Nat → Int` with `f(x)^2 <= 1` on `{0, ..., N-1}`,
    letting `H_pop = {h < N : U3_Z N f <= 2 * N * U2_Z N (derivZ N f h)}`,
    we have `U3_Z N f <= 2 * N^3 * |H_pop|`. -/
theorem z_u3_popular_shift_set (N : Nat) (hN : 0 < N) (f : Nat → Int) (hbd : ∀ x, x < N → f x * f x <= 1) :
    let Hpop : Nat → Bool := fun h => decide (U3_Z N f <= 2 * (N : Int) * U2_Z N (derivZ N f h))
    U3_Z N f <= 2 * ((N : Int) * (N : Int) * (N : Int)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N := by
  dsimp only
  let Hpop : Nat → Bool := fun h => decide (U3_Z N f <= 2 * (N : Int) * U2_Z N (derivZ N f h))
  have hU3_eq : U3_Z N f = intFinSum (fun h => U2_Z N (derivZ N f h)) N := by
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
         rw [nat_mod_add_left]
         congr 1
         omega
       rw [hm]
       grind)
  have hU2_le : ∀ h, h < N → U2_Z N (derivZ N f h) <= (N : Int) * (N : Int) * (N : Int) := by
    intro h _
    unfold U2_Z derivZ
    have hpt : ∀ k, k < N →
        intFinSum (fun x => f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) N *
        intFinSum (fun x => f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) N <=
        (N : Int) * (N : Int) := by
      intro k _
      have h1x : ∀ x, x < N →
          (f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) *
          (f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) <= 1 := by
        intro x hx
        have ha := hbd x hx
        have hb := hbd ((x + h) % N) (Nat.mod_lt (x + h) hN)
        have hc := hbd ((x + k) % N) (Nat.mod_lt (x + k) hN)
        have hd := hbd (((x + k) % N + h) % N) (Nat.mod_lt ((x + k) % N + h) hN)
        have hab : (f x * f x) * (f ((x + h) % N) * f ((x + h) % N)) <= 1 := by
          have hm := Int.mul_le_mul_of_nonneg_left hb (int_sq_nonneg (f x))
          omega
        have hcd : (f ((x + k) % N) * f ((x + k) % N)) * (f (((x + k) % N + h) % N) * f (((x + k) % N + h) % N)) <= 1 := by
          have hm := Int.mul_le_mul_of_nonneg_left hd (int_sq_nonneg (f ((x + k) % N)))
          omega
        have hpr : ((f x * f x) * (f ((x + h) % N) * f ((x + h) % N))) *
                   ((f ((x + k) % N) * f ((x + k) % N)) * (f (((x + k) % N + h) % N) * f (((x + k) % N + h) % N))) <= 1 := by
          have hm := Int.mul_le_mul_of_nonneg_left hcd
            (Int.mul_nonneg (int_sq_nonneg (f x)) (int_sq_nonneg (f ((x + h) % N))))
          omega
        have hre : (f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) *
                   (f x * f ((x + h) % N) * (f ((x + k) % N) * f (((x + k) % N + h) % N))) =
                   ((f x * f x) * (f ((x + h) % N) * f ((x + h) % N))) *
                   ((f ((x + k) % N) * f ((x + k) % N)) * (f (((x + k) % N + h) % N) * f (((x + k) % N + h) % N))) := by grind
        rw [hre]
        exact hpr
      have hcs : ∀ (g : Nat → Int), (∀ x, x < N → g x * g x <= 1) →
          intFinSum g N * intFinSum g N <= (N : Int) * (N : Int) := by
        intro g hg
        have hnn := intFinSum_nonneg N (fun x _ => intFinSum_nonneg N (fun y _ => int_sq_nonneg (g x - g y)))
        have hex : intFinSum (fun x => intFinSum (fun y => (g x - g y) * (g x - g y)) N) N =
                   2 * (N : Int) * intFinSum (fun x => g x * g x) N - 2 * (intFinSum g N * intFinSum g N) := by
          have h1 : ∀ x, x < N → intFinSum (fun y => (g x - g y) * (g x - g y)) N =
              (N : Int) * (g x * g x) - 2 * g x * intFinSum g N + intFinSum (fun y => g y * g y) N := by
            intro x _
            have hpt' : ∀ y, y < N → (g x - g y) * (g x - g y) = (g x * g x + -(2 * g x) * g y) + g y * g y :=
              fun y _ => by grind
            rw [intFinSum_congr N hpt', intFinSum_add, intFinSum_add, intFinSum_const, intFinSum_mul_left]
            grind
          rw [intFinSum_congr N h1]
          have hpt2 : ∀ x, x < N → (N : Int) * (g x * g x) - 2 * g x * intFinSum g N + intFinSum (fun y => g y * g y) N =
              ((N : Int) * (g x * g x) + -(2 * intFinSum g N) * g x) + intFinSum (fun y => g y * g y) N :=
            fun x _ => by grind
          rw [intFinSum_congr N hpt2, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_const]
          grind
        rw [hex] at hnn
        have hs := intFinSum_mono N hg
        rw [intFinSum_const, Int.mul_one] at hs
        have hm := Int.mul_le_mul_of_nonneg_left hs (by omega : (0 : Int) <= 2 * (N : Int))
        have h2N : (2 * (N : Int)) * (N : Int) = 2 * ((N : Int) * (N : Int)) := by grind
        omega
      exact hcs _ h1x
    have hs := intFinSum_mono N hpt
    rw [intFinSum_const] at hs
    grind
  have hpt_split : ∀ h, h < N →
      2 * (N : Int) * U2_Z N (derivZ N f h) <=
      2 * (N : Int) * ((N : Int) * (N : Int) * (N : Int)) * (if Hpop h then (1 : Int) else 0) + U3_Z N f := by
    intro h hh
    unfold Hpop
    by_cases hp : U3_Z N f <= 2 * (N : Int) * U2_Z N (derivZ N f h)
    · simp [hp]
      have hU3_nn : 0 <= U3_Z N f := cube8_Z_nonneg_sym N f f f f
      have hm := Int.mul_le_mul_of_nonneg_left (hU2_le h hh) (by omega : (0 : Int) <= 2 * (N : Int))
      omega
    · simp [hp]
      omega
  have hsum := intFinSum_mono N hpt_split
  rw [intFinSum_mul_left, ← hU3_eq, intFinSum_add, intFinSum_mul_left, intFinSum_const] at hsum
  have hN_pos : (0 : Int) < (N : Int) := Int.natCast_pos.mpr hN
  have hre : (N : Int) * U3_Z N f <=
             (N : Int) * (2 * ((N : Int) * (N : Int) * (N : Int)) *
               intFinSum (fun h => if Hpop h then (1 : Int) else 0) N) := by grind
  by_cases hres : U3_Z N f <=
      2 * ((N : Int) * (N : Int) * (N : Int)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N
  · exact hres
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : 2 * ((N : Int) * (N : Int) * (N : Int)) *
        intFinSum (fun h => if Hpop h then (1 : Int) else 0) N < U3_Z N f) hN_pos
    omega

/-! ### Part 4: Supplementary Constant-1 Evaluation, Sharpness & Non-Vacuity Checks -/

/-- Exact value of `U2_Z` on the constant-1 function: `U2_Z N 1 = N^3`. -/
theorem U2_Z_const_one (N : Nat) :
    U2_Z N (fun _ => 1) = (N : Int) * (N : Int) * (N : Int) := by
  unfold U2_Z derivZ
  simp only [intFinSum_const, Int.mul_one]
  grind

/-- Exact value of `U3_Z` on the constant-1 function: `U3_Z N 1 = N^4`. -/
theorem U3_Z_const_one (N : Nat) :
    U3_Z N (fun _ => 1) = ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) := by
  unfold U3_Z
  simp only [intFinSum_const, Int.mul_one]
  grind

/-- Exact sharpness of `z_u2_sq_le_n2_u3`: equality holds on the constant-1 function for all `N`. -/
theorem z_u2_u3_const_sharp (N : Nat) :
    U2_Z N (fun _ => 1) * U2_Z N (fun _ => 1) = ((N : Int) * (N : Int)) * U3_Z N (fun _ => 1) := by
  rw [U2_Z_const_one, U3_Z_const_one]
  grind

/-- Non-vacuity of `z_u3_popular_shift_set`: for every `N > 0`, the constant-1 function satisfies
    `f(x)^2 <= 1`, has strictly positive `U3_Z N f = N^4 > 0`, and makes all `N` shifts popular. -/
theorem nonvacuity_pop_shift (N : Nat) (hN : 0 < N) :
    ∃ f : Nat → Int,
      (∀ x, x < N → f x * f x <= 1) ∧
      0 < U3_Z N f ∧
      (let Hpop : Nat → Bool := fun h => decide (U3_Z N f <= 2 * (N : Int) * U2_Z N (derivZ N f h))
       intFinSum (fun h => if Hpop h then (1 : Int) else 0) N = (N : Int)) := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro _ _
    dsimp only
    omega
  · rw [U3_Z_const_one]
    have hNp : (0 : Int) < (N : Int) := Int.natCast_pos.mpr hN
    exact Int.mul_pos (Int.mul_pos hNp hNp) (Int.mul_pos hNp hNp)
  · dsimp only
    have hderiv : ∀ h, U2_Z N (derivZ N (fun _ => 1) h) = (N : Int) * (N : Int) * (N : Int) := by
      intro h
      unfold U2_Z derivZ
      simp only [intFinSum_const, Int.mul_one]
      grind
    have hall : ∀ h, h < N →
        (if decide (U3_Z N (fun _ => 1) <= 2 * (N : Int) * U2_Z N (derivZ N (fun _ => 1) h)) then (1 : Int) else 0) = 1 := by
      intro h _
      rw [U3_Z_const_one, hderiv h]
      have hN4 : (0 : Int) <= ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) :=
        int_sq_nonneg _
      have hle : ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) <=
                 2 * (N : Int) * ((N : Int) * (N : Int) * (N : Int)) := by
        have hid : 2 * (N : Int) * ((N : Int) * (N : Int) * (N : Int)) =
                   2 * (((N : Int) * (N : Int)) * ((N : Int) * (N : Int))) := by grind
        omega
      simp [hle]
    rw [intFinSum_congr N hall, intFinSum_const, Int.mul_one]

end Erdos142.ZGowers98U3Inverse
