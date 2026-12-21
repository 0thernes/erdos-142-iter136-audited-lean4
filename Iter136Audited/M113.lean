set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M113 — Exact Codimension-`r` 2D-Subspace Symplectic Poisson Summation over `Z[ζ_5]`

- **Original atlas filename:** `M03_SymplecticSubspace_PoissonDualityCore.lean`
- **Namespace:** `Erdos142.M03SymplecticSubspacePoisson`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves any
new asymptotic density bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean syntax and tactic-elaboration issues (single-line
semicolon-separated `structure Cyc5` fields, one-line `have ... := by ...; ...`
tactic scoping, unreduced `let` bindings inside `W_cyc`, `f5Sub` vs `f5Add` pattern
matching in `f5_char_orthog_trace`, and the renamed Lean 4.36.0 lemma
`Int.ofNat_pos` → `Int.natCast_pos`). No mathematical defects were found in any of
the 54 original theorem statements. All 54 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core.

**Supplementary verification theorems:** In addition to the 54 original theorems,
this audited module proves:
1. The exact 10-square factorization `cTrace_mul_conj_eq_diff_sq_sum` and
   non-negativity `W_spec_nonneg` of the bilinear spectrum `W_spec n f h g ≥ 0`;
2. The exact origin value `W_spec_origin_exact : W_spec n f 0 0 = 4 * (L2_f5 n f)^2`;
3. The automatic subspace average lower bound `f5_2d_subspace_avg_lower_bound` and
   off-origin dual energy excess `m03_codim_r_2d_subspace_nonzero_dual_excess`
   (isolating the `4 * p * (L2_f5 n f)^2` lower bound on the `5^r - 1` nonzero dual
   vectors `c ≠ 0` when `AT 0 = 0` and `BT 0 = 0`); and
4. Explicit coupled-subspace non-vacuity witnesses
   `nonvacuity_f5_2d_subspace_symplectic_poisson` and
   `nonvacuity_m03_codim_r_2d_subspace_density_to_dual_jump` (`n = 1, r = 1`,
   anti-diagonal subspace `h + g = 0`, `f = 1_{0,1}`, `p = 1`, `q = 2`).

**Exact formal boundary:** This module formalizes finite-field harmonic analysis on
`F_5^n` via the exact integer group ring `Cyc5` and its cyclotomic trace `cTrace`
(`Tr_{Q(ζ_5)/Q}`): character orthogonality, parallelogram expansion of `W_spec`,
exact symplectic self-duality of `W_cyc`, exact codim-`r` 2D-subspace symplectic
Poisson summation, exact total bilinear spectral mass `4 * 5^n * (L2_f5 n f)^2`,
and the algebraic implication from a 2D-subspace density jump to a `5^r`-term dual
energy jump. It does not prove any existence of a 2D subspace achieving a density
bump for 4-AP-free sets, does not formalize Gowers `U^3` inverse theory or
bilinear Bogolyubov/Sanders machinery, and does not resolve Erdős Problem #142.
-/

namespace Erdos142.M03SymplecticSubspacePoisson

/-! ### Part 1: Finite Sums over `Int`, `F_5^n` Group/Dot Arithmetic & `Z[ζ_5]` Core -/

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

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then g i else 0) M
            = intFinSum (fun _ => (0 : Int)) M :=
                intFinSum_congr M (fun i hi => by
                  have hne : i ≠ M := by omega
                  simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) =
        intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

private theorem f5Add_succ_mod (n x y : Nat) :
    f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
  simp only [f5Add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem f5Add_succ_div (n x y : Nat) :
    f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
  simp only [f5Add]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]

private theorem f5Neg_succ_mod (n x : Nat) :
    f5Neg (n + 1) x % 5 = (5 - x % 5) % 5 := by
  simp only [f5Neg]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem f5Neg_succ_div (n x : Nat) :
    f5Neg (n + 1) x / 5 = f5Neg n (x / 5) := by
  simp only [f5Neg]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hle := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hle
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [f5Add, Nat.pow_zero] at hx ⊢
    omega
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    calc f5Add (n + 1) (f5Add (n + 1) x y) z
        = ((f5Add (n + 1) x y % 5 + z % 5) % 5) +
            5 * f5Add n (f5Add (n + 1) x y / 5) (z / 5) := rfl
      _ = (((x % 5 + y % 5) % 5 + z % 5) % 5) +
            5 * f5Add n (f5Add n (x / 5) (y / 5)) (z / 5) := by
          rw [f5Add_succ_mod, f5Add_succ_div]
      _ = ((x % 5 + (y % 5 + z % 5) % 5) % 5) +
            5 * f5Add n (x / 5) (f5Add n (y / 5) (z / 5)) := by
          rw [f5Add_assoc n (x / 5) (y / 5) (z / 5)]
          congr 1
          omega
      _ = ((x % 5 + f5Add (n + 1) y z % 5) % 5) +
            5 * f5Add n (x / 5) (f5Add (n + 1) y z / 5) := by
          rw [f5Add_succ_mod, f5Add_succ_div]
      _ = f5Add (n + 1) x (f5Add (n + 1) y z) := rfl

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    calc f5Add (n + 1) x (f5Neg (n + 1) x)
        = (x % 5 + f5Neg (n + 1) x % 5) % 5 +
            5 * f5Add n (x / 5) (f5Neg (n + 1) x / 5) := rfl
      _ = (x % 5 + (5 - x % 5) % 5) % 5 +
            5 * f5Add n (x / 5) (f5Neg n (x / 5)) := by
          rw [f5Neg_succ_mod, f5Neg_succ_div]
      _ = 0 := by
          rw [f5Add_neg_self n (x / 5)]
          have hlt := Nat.mod_lt x (by omega : 0 < 5)
          have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by
            match h : x % 5 with
            | 0 | 1 | 2 | 3 | 4 => simp
            | _ + 5 => omega
          rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Dot]
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    calc f5Dot (n + 1) g (f5Add (n + 1) x y)
        = ((g % 5) * (f5Add (n + 1) x y % 5) + f5Dot n (g / 5) (f5Add (n + 1) x y / 5)) % 5 := rfl
      _ = ((g % 5) * ((x % 5 + y % 5) % 5) + f5Dot n (g / 5) (f5Add n (x / 5) (y / 5))) % 5 := by
          rw [f5Add_succ_mod, f5Add_succ_div]
      _ = ((g % 5) * ((x % 5 + y % 5) % 5) + (f5Dot n (g / 5) (x / 5) + f5Dot n (g / 5) (y / 5)) % 5) % 5 := by
          rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
      _ = (((g % 5) * (x % 5) + f5Dot n (g / 5) (x / 5)) % 5 +
           ((g % 5) * (y % 5) + f5Dot n (g / 5) (y / 5)) % 5) % 5 := by
          rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod,
              Nat.mod_mod (f5Dot n (g / 5) (x / 5) + f5Dot n (g / 5) (y / 5)), ← Nat.add_mod]
          rw [Nat.add_mod (((g % 5) * (x % 5) + f5Dot n (g / 5) (x / 5)) % 5),
              Nat.mod_mod, Nat.mod_mod ((g % 5) * (y % 5) + f5Dot n (g / 5) (y / 5)), ← Nat.add_mod]
          congr 1
          grind
      _ = (f5Dot (n + 1) g x + f5Dot (n + 1) g y) % 5 := rfl

theorem f5Dot_add_left (n g1 g2 x : Nat) :
    f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_neg_swap : ∀ m a b, f5Dot m (f5Neg m a) b = f5Dot m a (f5Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    calc f5Dot (q + 1) (f5Neg (q + 1) a) b
        = ((f5Neg (q + 1) a % 5) * (b % 5) + f5Dot q (f5Neg (q + 1) a / 5) (b / 5)) % 5 := rfl
      _ = (((5 - a % 5) % 5) * (b % 5) + f5Dot q (f5Neg q (a / 5)) (b / 5)) % 5 := by
          rw [f5Neg_succ_mod, f5Neg_succ_div]
      _ = ((a % 5) * ((5 - b % 5) % 5) + f5Dot q (a / 5) (f5Neg q (b / 5))) % 5 := by
          rw [f5Dot_neg_swap q (a / 5) (b / 5)]
          have ha := Nat.mod_lt a (by omega : 0 < 5)
          have hb := Nat.mod_lt b (by omega : 0 < 5)
          have h2 : ((5 - a % 5) % 5 * (b % 5)) % 5 = ((a % 5) * ((5 - b % 5) % 5)) % 5 := by
            match hA : a % 5, hB : b % 5 with
            | 0, _ | _, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 1 | 2, 2 | 2, 3 | 2, 4
            | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp
            | _ + 5, _ => omega
            | _, _ + 5 => omega
          rw [Nat.add_mod, h2, ← Nat.add_mod]
      _ = ((a % 5) * (f5Neg (q + 1) b % 5) + f5Dot q (a / 5) (f5Neg (q + 1) b / 5)) % 5 := by
          rw [f5Neg_succ_mod, f5Neg_succ_div]
      _ = f5Dot (q + 1) a (f5Neg (q + 1) b) := rfl

theorem f5Dot_zero_left : ∀ m y, f5Dot m 0 y = 0
  | 0, _ => rfl
  | q + 1, y => by
    simp only [f5Dot, Nat.zero_mod, Nat.zero_mul, Nat.zero_div, Nat.zero_add]
    rw [f5Dot_zero_left q (y / 5)]

theorem f5Dot_zero_right (m x : Nat) : f5Dot m x 0 = 0 := by
  rw [f5Dot_comm, f5Dot_zero_left]

theorem f5Dot_neg_left (n g x : Nat) : (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self, f5Dot_zero_left]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        change ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) =
          (r + a % 5) % 5 + 5 * f5Add n q (a / 5)
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ => simp [intFinSum]; omega
      | ⟨2, _⟩ => simp [intFinSum]; omega
      | ⟨3, _⟩ => simp [intFinSum]; omega
      | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩

def cAdd (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def cScale (k : Int) (a : Cyc5) : Cyc5 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩

def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩

def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c4 + a.c4 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 1⟩

def cycFinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => cZero
  | k + 1 => cAdd (cycFinSum f k) (f k)

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by
  cases a
  simp [cAdd, cZero]

theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by
  cases a
  cases b
  simp [cTrace, cAdd]
  omega

theorem cTrace_zero : cTrace cZero = 0 := rfl

theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by
  cases a
  simp [cTrace, cScale]
  grind

theorem cTrace_conj (a : Cyc5) : cTrace (cConj a) = cTrace a := by
  cases a
  simp [cTrace, cConj]
  omega

theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  cases a
  cases b
  simp [cConj, cAdd]

theorem cConj_zero : cConj cZero = cZero := rfl

theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by
  cases a
  simp [cConj, cScale]

theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  cases a
  cases b
  cases c
  simp only [cMul, cAdd, Cyc5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a
  cases b
  cases c
  simp only [cMul, cAdd, Cyc5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a
  simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a
  simp [cMul, cZero]

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a
  cases b
  cases c
  simp only [cMul, Cyc5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a
  cases b
  simp only [cMul, cScale, Cyc5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a
  cases b
  simp only [cMul, cScale, Cyc5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  have hb := Nat.mod_lt b (by omega : 0 < 5)
  rw [Nat.add_mod a b 5]
  match ha' : a % 5, hb' : b % 5 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp [cMul]
  | _ + 5, _ => omega
  | _, _ + 5 => omega

theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  match ha' : a % 5 with
  | 0 | 1 | 2 | 3 | 4 => simp [cConj]
  | _ + 5 => omega

theorem zetaPow_dot_neg (n g x : Nat) :
    cConj (zetaPow (f5Dot n g x)) = zetaPow (f5Dot n (f5Neg n g) x) := by
  rw [cConj_zetaPow]
  unfold zetaPow
  have h0 := f5Dot_neg_left n g x
  have hlt1 : f5Dot n (f5Neg n g) x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ _ => exact Nat.mod_lt _ (by omega)
  have hlt2 : f5Dot n g x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ _ => exact Nat.mod_lt _ (by omega)
  have heq : (5 - f5Dot n g x % 5) % 5 = f5Dot n (f5Neg n g) x % 5 := by
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    omega
  rw [heq]

theorem cycFinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycFinSum]
    rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cycFinSum_add (f g : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_add f g k]
    cases cycFinSum f k
    cases cycFinSum g k
    cases f k
    cases g k
    simp only [cAdd, Cyc5.mk.injEq]
    omega

theorem cycFinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul c (f i)) k = cMul c (cycFinSum f k)
  | 0 => by simp [cycFinSum, cMul_zero_right]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_left c f k, cMul_add_left]

theorem cycFinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul (f i) c) k = cMul (cycFinSum f k) c
  | 0 => by simp [cycFinSum, cMul_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_right c f k, cMul_add_right]

theorem cycFinSum_conj (f : Nat → Cyc5) :
    ∀ k, cConj (cycFinSum f k) = cycFinSum (fun i => cConj (f i)) k
  | 0 => by simp [cycFinSum, cConj_zero]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cConj_add, cycFinSum_conj f k]

theorem cycFinSum_trace (f : Nat → Cyc5) :
    ∀ k, cTrace (cycFinSum f k) = intFinSum (fun i => cTrace (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, cTrace_zero]
  | k + 1 => by
    simp only [cycFinSum, intFinSum]
    rw [cTrace_add, cycFinSum_trace f k]

theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) =
        cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero =>
        cases cycFinSum f (5 * m)
        simp [cycFinSum, cAdd, cZero]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [cycFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        cases cycFinSum f (5 * m)
        cases cycFinSum (fun r => f (r + 5 * m)) r
        cases f (5 * m + r)
        simp only [cAdd, Cyc5.mk.injEq]
        omega
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n →
      cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
      if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by
    simp only [Nat.pow_zero] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.pow_zero, cycFinSum, f5Dot, zetaPow, cAdd_zero_left, ite_true]
    cases u
    simp [cMul, cTrace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split]
    have hfact : ∀ r, r < 5 →
        cycFinSum (fun q => zetaPow (f5Dot (n + 1) a (r + 5 * q))) (5 ^ n) =
        cMul (zetaPow ((a % 5) * r)) (cycFinSum (fun q => zetaPow (f5Dot n (a / 5) q)) (5 ^ n)) := by
      intro r hr
      rw [← cycFinSum_mul_left]
      apply cycFinSum_congr (5 ^ n)
      intro q _
      change zetaPow (((a % 5) * ((r + 5 * q) % 5) + f5Dot n (a / 5) ((r + 5 * q) / 5)) % 5) =
        cMul (zetaPow ((a % 5) * r)) (zetaPow (f5Dot n (a / 5) q))
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
    rw [ih]
    have h1d : ∀ d : Fin 5,
        cTrace (cMul u (cycFinSum (fun r => zetaPow (d.val * r)) 5)) =
        if d.val = 0 then 5 * cTrace u else 0 := by
      intro d
      match d with
      | ⟨0, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨1, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨2, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨3, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨4, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
    have h1d' := h1d ⟨a % 5, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 5
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢
      rw [h1d']
      push_cast
      grind
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-! ### Part 2: `W_cyc`, `W_spec`, Self-Duality & Exact Codimension-`r` Symplectic Poisson Summation -/

def dft5 (n : Nat) (F : Nat → Int) (g : Nat) : Cyc5 :=
  cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)

def W_cyc (n : Nat) (f : Nat → Int) (h g : Nat) : Cyc5 :=
  let u := dft5 n (fun x => f x * f (f5Add n x h)) g
  cMul u (cConj u)

def W_spec (n : Nat) (f : Nat → Int) (h g : Nat) : Int := cTrace (W_cyc n f h g)

def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)

theorem W_spec_eq_parallelogram_sum (n : Nat) (f : Nat → Int) (h g : Nat) :
    W_spec n f h g =
    intFinSum (fun x => intFinSum (fun d =>
      (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (zetaPow (f5Dot n g d))) (5 ^ n)) (5 ^ n) := by
  unfold W_spec W_cyc dft5
  dsimp only
  rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [← cycFinSum_mul_left, cycFinSum_trace]
  rw [← intFinSum_f5_translate _ n x]
  apply intFinSum_congr (5 ^ n)
  intro d _
  rw [f5Add_comm n d x, cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
  have hz : cTrace (cMul (zetaPow (f5Dot n g x)) (cConj (zetaPow (f5Dot n g (f5Add n x d))))) =
      cTrace (zetaPow (f5Dot n g d)) := by
    rw [zetaPow_dot_neg, zetaPow_mul]
    have h1 : zetaPow (f5Dot n g x + f5Dot n (f5Neg n g) (f5Add n x d)) =
        cConj (zetaPow (f5Dot n g d)) := by
      rw [zetaPow_dot_neg]
      unfold zetaPow
      rw [f5Dot_add_right, Nat.add_mod (f5Dot n g x), Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc, Nat.add_comm (f5Dot n g x), Nat.add_mod (_ + _),
          f5Dot_neg_left, Nat.zero_add, Nat.mod_mod]
    rw [h1, cTrace_conj]
  rw [hz]
  grind

theorem f5_symplectic_self_duality (n : Nat) (f : Nat → Int) (a b : Nat) (hb : b < 5 ^ n) :
    intFinSum (fun h => intFinSum (fun g =>
      cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot n a h + f5Dot n b g)))) (5 ^ n)) (5 ^ n) =
    ((5 ^ n : Nat) : Int) * W_spec n f b a := by
  have hpt : ∀ h g,
      cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot n a h + f5Dot n b g))) =
      intFinSum (fun x => intFinSum (fun d =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n)) (5 ^ n) := by
    intro h g
    unfold W_cyc dft5
    dsimp only
    rw [cycFinSum_conj, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    rw [← intFinSum_f5_translate _ n x]
    apply intFinSum_congr (5 ^ n)
    intro d _
    rw [f5Add_comm n d x, cConj_scale, cMul_scale_left, cMul_scale_left, cMul_scale_right,
        cMul_scale_left, cTrace_scale, cTrace_scale]
    have hz : cMul (cMul (zetaPow (f5Dot n g x)) (cConj (zetaPow (f5Dot n g (f5Add n x d)))))
                (zetaPow (f5Dot n a h + f5Dot n b g)) =
              cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)) := by
      rw [zetaPow_dot_neg, zetaPow_mul, zetaPow_mul, zetaPow_mul]
      unfold zetaPow
      have h1 : (f5Dot n g x + f5Dot n (f5Neg n g) (f5Add n x d) +
                  (f5Dot n a h + f5Dot n b g)) % 5 =
                (f5Dot n a h + f5Dot n (f5Sub n b d) g) % 5 := by
        rw [f5Dot_add_right, Nat.add_mod (f5Dot n g x + _), Nat.add_mod (f5Dot n g x), Nat.mod_mod,
            ← Nat.add_mod (f5Dot n g x), ← Nat.add_assoc, Nat.add_comm (f5Dot n g x),
            Nat.add_mod (_ + _), f5Dot_neg_left, Nat.zero_add, Nat.mod_mod, ← Nat.add_mod]
        have hbd : (f5Dot n (f5Neg n g) d + f5Dot n b g) % 5 = f5Dot n (f5Sub n b d) g := by
          rw [f5Dot_neg_swap, f5Dot_comm n b g, Nat.add_comm, ← f5Dot_add_right, f5Dot_comm]
          rfl
        have hre : f5Dot n (f5Neg n g) d + (f5Dot n a h + f5Dot n b g) =
            f5Dot n a h + (f5Dot n (f5Neg n g) d + f5Dot n b g) := by omega
        rw [hre, Nat.add_mod (f5Dot n a h), hbd]
        omega
      rw [h1]
    rw [hz]
    grind
  rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_congr (5 ^ n) (fun g _ => hpt h g))]
  have hinner_h : ∀ h, h < 5 ^ n →
      intFinSum (fun g => intFinSum (fun x => intFinSum (fun d =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      ((5 ^ n : Nat) : Int) * intFinSum (fun x =>
        (f x * f (f5Add n x b) * f (f5Add n x h) * f (f5Add n (f5Add n x h) b)) *
        cTrace (zetaPow (f5Dot n a h))) (5 ^ n) := by
    intro h _
    rw [intFinSum_swap, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [intFinSum_swap]
    have hd_sum : ∀ d, d < 5 ^ n →
        intFinSum (fun g =>
          (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
          cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n) =
        if d = b then
          ((5 ^ n : Nat) : Int) *
            ((f x * f (f5Add n x b) * f (f5Add n x h) * f (f5Add n (f5Add n x h) b)) *
              cTrace (zetaPow (f5Dot n a h)))
        else 0 := by
      intro d hd
      have hsub_lt : f5Sub n b d < 5 ^ n := f5Add_lt n b (f5Neg n d)
      rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left,
          f5_char_orthog_trace _ n (f5Sub n b d) hsub_lt]
      have hiff : f5Sub n b d = 0 ↔ d = b := by
        constructor
        · intro h0
          have hc := f5Sub_add_cancel n b d hb
          rw [h0, f5Add_comm, f5Add_zero_right n d hd] at hc
          exact hc
        · intro he
          rw [he]
          exact f5Sub_self n b
      by_cases he : d = b
      · subst he
        simp only [hiff.mpr rfl, ite_true]
        have hcomm : f5Add n (f5Add n x d) h = f5Add n (f5Add n x h) d := by
          rw [f5Add_assoc, f5Add_comm n d h, ← f5Add_assoc]
        rw [hcomm]
        grind
      · have hne : f5Sub n b d ≠ 0 := fun h0 => he (hiff.mp h0)
        simp [he, hne]
    rw [intFinSum_congr (5 ^ n) hd_sum, intFinSum_indicator (fun _ => _) b (5 ^ n) hb]
  rw [intFinSum_congr (5 ^ n) hinner_h, intFinSum_mul_left, intFinSum_swap,
      W_spec_eq_parallelogram_sum n f b a]

/-- **MAIN THEOREM 1 (EXACT CODIM-`r` 2D SUBSPACE SYMPLECTIC POISSON SUMMATION OVER `Z[ζ_5]`)**:
    For EVERY `n, r : Nat`, EVERY `f : F_5^n → Int`, and ANY constraint maps `A, B : F_5^n → F_5^r`
    with adjoints `AT, BT : F_5^r → F_5^n` (`⟨c, A h⟩ = ⟨AT c, h⟩`, `⟨c, B g⟩ = ⟨BT c, g⟩`):
      **`5^r * ∑_{h, g < 5^n : A h + B g = 0} W_spec n f h g = 5^n * ∑_{c < 5^r} W_spec n f (BT c) (AT c)`**! -/
theorem f5_2d_subspace_symplectic_poisson_exact (n r : Nat) (f : Nat → Int)
    (A B AT BT : Nat → Nat)
    (hBT_lt : ∀ c, c < 5 ^ r → BT c < 5 ^ n)
    (hadjA : ∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h)
    (hadjB : ∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g) :
    ((5 ^ r : Nat) : Int) *
      intFinSum (fun h => intFinSum (fun g =>
        if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n) =
    ((5 ^ n : Nat) : Int) * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) := by
  have hWay1 : intFinSum (fun c => intFinSum (fun h => intFinSum (fun g =>
        cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot r c (f5Add r (A h) (B g)))))) (5 ^ n)) (5 ^ n)) (5 ^ r) =
      ((5 ^ n : Nat) : Int) * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ r)
    intro c hc
    have hre : ∀ h g, h < 5 ^ n → g < 5 ^ n →
        zetaPow (f5Dot r c (f5Add r (A h) (B g))) =
        zetaPow (f5Dot n (AT c) h + f5Dot n (BT c) g) := by
      intro h g hh hg
      unfold zetaPow
      rw [f5Dot_add_right, hadjA c h hc hh, hadjB c g hc hg, Nat.mod_mod]
    rw [intFinSum_congr (5 ^ n) (fun h hh => intFinSum_congr (5 ^ n) (fun g hg => by rw [hre h g hh hg]))]
    exact f5_symplectic_self_duality n f (AT c) (BT c) (hBT_lt c hc)
  have hWay2 : intFinSum (fun c => intFinSum (fun h => intFinSum (fun g =>
        cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot r c (f5Add r (A h) (B g)))))) (5 ^ n)) (5 ^ n)) (5 ^ r) =
      ((5 ^ r : Nat) : Int) *
        intFinSum (fun h => intFinSum (fun g =>
          if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n) := by
    rw [intFinSum_swap, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro h _
    rw [intFinSum_swap, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro g _
    rw [← cycFinSum_trace, cycFinSum_mul_left]
    rw [cycFinSum_congr (5 ^ r) (fun c _ => by rw [f5Dot_comm r c (f5Add r (A h) (B g))])]
    rw [f5_char_orthog_trace (W_cyc n f h g) r (f5Add r (A h) (B g)) (f5Add_lt r _ _)]
    unfold W_spec
    by_cases h0 : f5Add r (A h) (B g) = 0 <;> simp [h0]
  rw [← hWay2, hWay1]

/-- **MAIN THEOREM 2 (EXACT TOTAL MASS OF THE BILINEAR SPECTRUM `W_spec`)**:
    `∑_{h, g < 5^n} W_spec n f h g = 4 * 5^n * (L2_f5 n f)^2`! -/
theorem f5_total_bilinear_spectrum_mass_exact (n : Nat) (f : Nat → Int) :
    intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) =
    4 * ((5 ^ n : Nat) : Int) * (L2_f5 n f * L2_f5 n f) := by
  have h0 := f5_symplectic_self_duality n f 0 0 (Nat.pow_pos (by omega))
  have hL : intFinSum (fun h => intFinSum (fun g =>
        cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot n 0 h + f5Dot n 0 g)))) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro h _
    apply intFinSum_congr (5 ^ n)
    intro g _
    rw [f5Dot_zero_left, f5Dot_zero_left]
    unfold W_spec
    cases W_cyc n f h g
    simp [zetaPow, cMul]
  rw [hL] at h0
  rw [h0]
  have hW00 : W_spec n f 0 0 = 4 * (L2_f5 n f * L2_f5 n f) := by
    rw [W_spec_eq_parallelogram_sum n f 0 0]
    unfold L2_f5
    have htr0 : cTrace (zetaPow 0) = 4 := rfl
    rw [intFinSum_congr (5 ^ n) (fun x hx => by
      rw [intFinSum_congr (5 ^ n) (fun d _ => by
        rw [f5Add_zero_right n x hx, f5Add_zero_right n (f5Add n x d) (f5Add_lt n x d),
            f5Add_comm n x d, f5Dot_zero_left, htr0]),
        intFinSum_f5_translate (fun y => (f x * f x * f y * f y) * 4) n x,
        intFinSum_congr (5 ^ n) (fun y _ => by
          grind : ∀ y, y < 5 ^ n → (f x * f x * f y * f y) * 4 = (4 * (f x * f x)) * (f y * f y)),
        intFinSum_mul_left]),
      intFinSum_mul_right, intFinSum_mul_left]
    grind
  rw [hW00]
  grind

/-- **MAIN THEOREM 3 (2D SUBSPACE DENSITY JUMP → EXACT `5^r`-TERM DUAL ENERGY JUMP)**:
    If the codim-`r` 2D subspace `H = ker(A h + B g)` achieves a multiplicative `(q + p)/q`
    density bump of `W_spec` above the global average, then the `5^r`-term symplectic dual sum
    satisfies `4 * (q + p) * (L2_f5 n f)^2 <= q * ∑_{c < 5^r} W_spec n f (BT c) (AT c)`
    (with `5^n` cancelled identically). -/
theorem m03_codim_r_2d_subspace_density_to_dual_jump (n r : Nat) (f : Nat → Int)
    (A B AT BT : Nat → Nat) (p q : Int)
    (hBT_lt : ∀ c, c < 5 ^ r → BT c < 5 ^ n)
    (hadjA : ∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h)
    (hadjB : ∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g)
    (hbump : (q + p) * intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) <=
             q * ((5 ^ r : Nat) : Int) *
               intFinSum (fun h => intFinSum (fun g =>
                 if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n)) :
    4 * (q + p) * (L2_f5 n f * L2_f5 n f) <=
    q * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) := by
  rw [f5_total_bilinear_spectrum_mass_exact n f] at hbump
  have hp := f5_2d_subspace_symplectic_poisson_exact n r f A B AT BT hBT_lt hadjA hadjB
  have hN_pos : (0 : Int) < ((5 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hcomb : ((5 ^ n : Nat) : Int) * (4 * (q + p) * (L2_f5 n f * L2_f5 n f)) <=
               ((5 ^ n : Nat) : Int) * (q * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r)) := by
    have h1 : q * (((5 ^ r : Nat) : Int) * intFinSum (fun h => intFinSum (fun g =>
                if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n)) =
              q * (((5 ^ n : Nat) : Int) * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r)) := by
      rw [hp]
    grind
  by_cases hle : 4 * (q + p) * (L2_f5 n f * L2_f5 n f) <=
      q * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : q * intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) <
                  4 * (q + p) * (L2_f5 n f * L2_f5 n f)) hN_pos
    omega

/-! ### Part 3: Supplementary Positivity, Origin-Split Dual Excess & Non-Vacuity Witnesses -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

private theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i ≤ g i) → intFinSum f k ≤ intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

private theorem intFinSum_split_first (f : Nat → Int) :
    ∀ k, intFinSum f (k + 1) = f 0 + intFinSum (fun i => f (i + 1)) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    change intFinSum f (k + 1) + f (k + 1) = f 0 + (intFinSum (fun i => f (i + 1)) k + f (k + 1))
    rw [intFinSum_split_first f k]
    omega

/-- Exact 10-square sum-of-squares factorization of `Tr_{Q(ζ_5)/Q}(u * conj(u))`. -/
theorem cTrace_mul_conj_eq_diff_sq_sum (u : Cyc5) :
    cTrace (cMul u (cConj u)) =
      (u.c0 - u.c1) * (u.c0 - u.c1) + (u.c0 - u.c2) * (u.c0 - u.c2) +
      (u.c0 - u.c3) * (u.c0 - u.c3) + (u.c0 - u.c4) * (u.c0 - u.c4) +
      (u.c1 - u.c2) * (u.c1 - u.c2) + (u.c1 - u.c3) * (u.c1 - u.c3) +
      (u.c1 - u.c4) * (u.c1 - u.c4) + (u.c2 - u.c3) * (u.c2 - u.c3) +
      (u.c2 - u.c4) * (u.c2 - u.c4) + (u.c3 - u.c4) * (u.c3 - u.c4) := by
  cases u
  simp [cTrace, cMul, cConj]
  grind

/-- Every cyclotomic norm-squared trace `cTrace (cMul u (cConj u))` is non-negative. -/
theorem cTrace_mul_conj_nonneg (u : Cyc5) : 0 ≤ cTrace (cMul u (cConj u)) := by
  rw [cTrace_mul_conj_eq_diff_sq_sum u]
  have h01 := int_sq_nonneg (u.c0 - u.c1)
  have h02 := int_sq_nonneg (u.c0 - u.c2)
  have h03 := int_sq_nonneg (u.c0 - u.c3)
  have h04 := int_sq_nonneg (u.c0 - u.c4)
  have h12 := int_sq_nonneg (u.c1 - u.c2)
  have h13 := int_sq_nonneg (u.c1 - u.c3)
  have h14 := int_sq_nonneg (u.c1 - u.c4)
  have h23 := int_sq_nonneg (u.c2 - u.c3)
  have h24 := int_sq_nonneg (u.c2 - u.c4)
  have h34 := int_sq_nonneg (u.c3 - u.c4)
  omega

/-- Every entry `W_spec n f h g` of the bilinear spectrum is non-negative. -/
theorem W_spec_nonneg (n : Nat) (f : Nat → Int) (h g : Nat) : 0 ≤ W_spec n f h g := by
  unfold W_spec W_cyc
  dsimp only
  exact cTrace_mul_conj_nonneg _

/-- Exact evaluation of the bilinear spectrum at the origin `(0, 0)`. -/
theorem W_spec_origin_exact (n : Nat) (f : Nat → Int) :
    W_spec n f 0 0 = 4 * (L2_f5 n f * L2_f5 n f) := by
  rw [W_spec_eq_parallelogram_sum n f 0 0]
  unfold L2_f5
  have htr0 : cTrace (zetaPow 0) = 4 := rfl
  rw [intFinSum_congr (5 ^ n) (fun x hx => by
    rw [intFinSum_congr (5 ^ n) (fun d _ => by
      rw [f5Add_zero_right n x hx, f5Add_zero_right n (f5Add n x d) (f5Add_lt n x d),
          f5Add_comm n x d, f5Dot_zero_left, htr0]),
      intFinSum_f5_translate (fun y => (f x * f x * f y * f y) * 4) n x,
      intFinSum_congr (5 ^ n) (fun y _ => by
        grind : ∀ y, y < 5 ^ n → (f x * f x * f y * f y) * 4 = (4 * (f x * f x)) * (f y * f y)),
      intFinSum_mul_left]),
    intFinSum_mul_right, intFinSum_mul_left]
  grind

/-- Because `W_spec ≥ 0` and the `c = 0` dual term equals `4 * (L2_f5 n f)^2`, every
    codim-`r` linear 2D subspace (`AT 0 = 0`, `BT 0 = 0`) carries at least the global
    average `W_spec` mass. -/
theorem f5_2d_subspace_avg_lower_bound (n r : Nat) (f : Nat → Int)
    (A B AT BT : Nat → Nat)
    (hBT_lt : ∀ c, c < 5 ^ r → BT c < 5 ^ n)
    (hadjA : ∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h)
    (hadjB : ∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g)
    (hAT0 : AT 0 = 0) (hBT0 : BT 0 = 0) :
    intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) ≤
    ((5 ^ r : Nat) : Int) *
      intFinSum (fun h => intFinSum (fun g =>
        if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n) := by
  rw [f5_total_bilinear_spectrum_mass_exact n f,
      f5_2d_subspace_symplectic_poisson_exact n r f A B AT BT hBT_lt hadjA hadjB]
  have h5r_pos : 0 < 5 ^ r := Nat.pow_pos (by omega)
  have hsplit : intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) =
      4 * (L2_f5 n f * L2_f5 n f) +
      intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) := by
    calc intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r)
        = intFinSum (fun c => W_spec n f (BT c) (AT c)) ((5 ^ r - 1) + 1) := by
            congr 1
            omega
      _ = W_spec n f (BT 0) (AT 0) +
          intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) :=
            intFinSum_split_first _ (5 ^ r - 1)
      _ = 4 * (L2_f5 n f * L2_f5 n f) +
          intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) := by
            rw [hBT0, hAT0, W_spec_origin_exact]
  have hrest_nn : 0 ≤ intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) :=
    intFinSum_nonneg (5 ^ r - 1) (fun i _ => W_spec_nonneg n f (BT (i + 1)) (AT (i + 1)))
  have hN_nn : (0 : Int) ≤ ((5 ^ n : Nat) : Int) := Int.natCast_nonneg (5 ^ n)
  rw [hsplit]
  have hmul := Int.mul_le_mul_of_nonneg_left
    (by omega : 4 * (L2_f5 n f * L2_f5 n f) ≤
                4 * (L2_f5 n f * L2_f5 n f) +
                intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1))
    hN_nn
  grind

/-- Subtracting the `c = 0` origin term in `m03_codim_r_2d_subspace_density_to_dual_jump`
    isolates the exact off-origin dual energy excess over the `5^r - 1` nonzero dual
    indices `c = 1, ..., 5^r - 1`. -/
theorem m03_codim_r_2d_subspace_nonzero_dual_excess (n r : Nat) (f : Nat → Int)
    (A B AT BT : Nat → Nat) (p q : Int)
    (hBT_lt : ∀ c, c < 5 ^ r → BT c < 5 ^ n)
    (hadjA : ∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h)
    (hadjB : ∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g)
    (hAT0 : AT 0 = 0) (hBT0 : BT 0 = 0)
    (hbump : (q + p) * intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) ≤
             q * ((5 ^ r : Nat) : Int) *
               intFinSum (fun h => intFinSum (fun g =>
                 if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n)) :
    4 * p * (L2_f5 n f * L2_f5 n f) ≤
    q * intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) := by
  have hjump := m03_codim_r_2d_subspace_density_to_dual_jump n r f A B AT BT p q
    hBT_lt hadjA hadjB hbump
  have h5r_pos : 0 < 5 ^ r := Nat.pow_pos (by omega)
  have hpow : 5 ^ r = (5 ^ r - 1) + 1 := by omega
  rw [hpow, intFinSum_split_first, hBT0, hAT0, W_spec_origin_exact] at hjump
  grind

/-- Explicit coupled-subspace non-vacuity witness for `f5_2d_subspace_symplectic_poisson_exact`:
    on `F_5^1` (`n = 1, r = 1`), the anti-diagonal subspace `h + g = 0` (`A = B = AT = BT = id`)
    and `f = 1_{0,1}` satisfy all adjoint hypotheses with global mass `80` and exact
    subspace/dual Poisson identity `5 * 24 = 5 * 24 = 120`. -/
theorem nonvacuity_f5_2d_subspace_symplectic_poisson :
    ∃ (n r : Nat) (f : Nat → Int) (A B AT BT : Nat → Nat),
      0 < n ∧ 0 < r ∧
      (∀ c, c < 5 ^ r → BT c < 5 ^ n) ∧
      (∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h) ∧
      (∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g) ∧
      L2_f5 n f = 2 ∧
      intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) = 80 ∧
      intFinSum (fun h => intFinSum (fun g =>
        if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n) = 24 ∧
      intFinSum (fun c => W_spec n f (BT c) (AT c)) (5 ^ r) = 24 := by
  refine ⟨1, 1, (fun x => if x = 0 ∨ x = 1 then 1 else 0), id, id, id, id,
    by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact hc
  · intro c h _ _
    rfl
  · intro c g _ _
    rfl
  · decide
  · decide
  · decide
  · decide

/-- Explicit coupled-subspace non-vacuity witness for
    `m03_codim_r_2d_subspace_density_to_dual_jump` and
    `m03_codim_r_2d_subspace_nonzero_dual_excess`:
    with `n = 1, r = 1`, `A = B = AT = BT = id`, `f = 1_{0,1}`, and strictly positive
    bump parameters `p = 1, q = 2` (a `3/2` multiplicative density jump: `3 * 80 = 2 * 5 * 24`),
    all conditional hypotheses hold jointly with `0 < L2_f5 n f` and sharp off-origin
    dual excess `4 * 1 * 2^2 = 16 ≤ 2 * 8 = 16`. -/
theorem nonvacuity_m03_codim_r_2d_subspace_density_to_dual_jump :
    ∃ (n r : Nat) (f : Nat → Int) (A B AT BT : Nat → Nat) (p q : Int),
      0 < p ∧ 0 < q ∧ 0 < L2_f5 n f ∧
      AT 0 = 0 ∧ BT 0 = 0 ∧
      (∀ c, c < 5 ^ r → BT c < 5 ^ n) ∧
      (∀ c h, c < 5 ^ r → h < 5 ^ n → f5Dot r c (A h) = f5Dot n (AT c) h) ∧
      (∀ c g, c < 5 ^ r → g < 5 ^ n → f5Dot r c (B g) = f5Dot n (BT c) g) ∧
      ((q + p) * intFinSum (fun h => intFinSum (fun g => W_spec n f h g) (5 ^ n)) (5 ^ n) ≤
       q * ((5 ^ r : Nat) : Int) *
         intFinSum (fun h => intFinSum (fun g =>
           if f5Add r (A h) (B g) = 0 then W_spec n f h g else 0) (5 ^ n)) (5 ^ n)) ∧
      intFinSum (fun i => W_spec n f (BT (i + 1)) (AT (i + 1))) (5 ^ r - 1) = 8 := by
  refine ⟨1, 1, (fun x => if x = 0 ∨ x = 1 then 1 else 0), id, id, id, id, 1, 2,
    by omega, by omega, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro c hc
    exact hc
  · intro c h _ _
    rfl
  · intro c g _ _
    rfl
  · decide
  · decide

end Erdos142.M03SymplecticSubspacePoisson
