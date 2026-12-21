set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M109 — Universal Weighted / Subspace Bilinear Shift-Coupling on `F_5^n` over `Z[ζ_5]`

- **Original atlas filename:** `M03_UniversalSubspace_ShiftCouplingCore.lean`
- **Namespace:** `Erdos142.M03UniversalSubspaceShiftCoupling`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to Lean 4.36.0 syntax and API incompatibilities: semicolon-separated
`structure Cyc5` fields on one line, `have ... := by ...; ...` semicolon scoping inside
tactic blocks, `intFinSum_swap` / `intFinSum_indicator` / `int_cs_2d` edge cases
(including `Int.le_total 1 S` missing the `S = 1` branch in `Or.inr`), `unfold`
expanding recursive `f5Add` / `f5Neg` / `f5Dot` definitions into raw `match` terms,
and `Int.ofNat_pos` (renamed `Int.natCast_pos` in Lean 4.36.0). No mathematical
defects were found in any of the 60 original theorem statements. All 60 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core, accompanied by three supplementary sharpness and all-dimension scaling theorems
(`cyc5_trace_gnorm_sharp`, `m03_universal_weighted_shift_coupling_sharp_all_n`, and
`m03_sparse_bilinear_spectrum_energy_floor_const_one`).

**Exact formal boundary:** This module machine-checks, unconditionally for all
`n : Nat`, `f : Nat → Int`, and `w : Nat → Nat → Int`:
1. Exact 5th cyclotomic integer ring `Z[ζ_5]` arithmetic (`Cyc5`), Galois-trace norm
   `gnorm`, the 6-square SOS trace bound `cTrace u ^ 2 <= 4 * gnorm u`, and the exact
   Galois-2 sandwich `2 * gnorm (u * conj u) <= gnorm u ^ 2 <= 4 * gnorm (u * conj u)`.
2. Base-5 group/dot arithmetic and character orthogonality on `F_5^n`, the exact `Z[ζ_5]`
   `U^2` Parseval identity `∑_g gnorm (dft5 n F g * conj (dft5 n F g)) = 4 * 5^n * U2_f5 n F`,
   and the `U^3` bilinear spectral energy sandwich
   `8 * 5^n * U3_f5 n f <= ∑_{h, g} (W_spec n f h g)^2 <= 16 * 5^n * U3_f5 n f`.
3. The universal weighted 2D shift-coupling inequality
   `S_weighted(n, w, f)^4 <= 256 * 5^n * L2_f5(n, f)^4 * U3_f5(n, f) * E_add2D(n, w)`
   (attaining exact equality `256 * (5^n)^12` at `f ≡ 1`, `w(h, g) = 1_{g=0}` for all `n`)
   and its unconditional instantiation at `w = W_spec n f`:
   `16 * (5^n)^3 * U3_f5(n, f)^3 <= L2_f5(n, f)^4 * E_add2D(n, W_spec n f)`.

These are foundational weighted harmonic-analysis and Gowers-`U^3` shift-coupling
identities/inequalities on `F_5^n`; downstream Balog-Szemerédi-Gowers, Bogolyubov,
symmetry, quadratic-phase integration, and 4-AP density-increment steps are outside
this module.
-/

namespace Erdos142.M03UniversalSubspaceShiftCoupling

/-! ### Part 1: Finite Sums over `Int`, `F_5^n` Group/Dot Arithmetic & 2D Cauchy–Schwarz -/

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

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    push_cast
    grind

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ =>
      intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m →
          intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add,
          intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    simp only [f5Neg]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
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
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have hlt := Nat.mod_lt x (by omega : 0 < 5)
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by
      cases h : x % 5 with
      | zero => simp
      | succ r =>
        cases r with
        | zero => simp
        | succ r2 =>
          cases r2 with
          | zero => simp
          | succ r3 =>
            cases r3 with
            | zero => simp
            | succ r4 => omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

private theorem f5Sub_lt (n x y : Nat) : f5Sub n x y < 5 ^ n := f5Add_lt n x (f5Neg n y)

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Dot]
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    simp only [f5Dot, f5Add]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod,
        Nat.mod_mod (f5Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 5 * (x % 5) + _) % 5), Nat.mod_mod,
        Nat.mod_mod (g % 5 * (y % 5) + _), ← Nat.add_mod]
    congr 1
    grind

theorem f5Dot_add_left (n g1 g2 x : Nat) :
    f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_neg_left : ∀ n g x, (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := fun n g x => by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self]
  have hz : ∀ m y, f5Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; simp [f5Dot, ih]
  rw [hz]

private theorem f5Dot_neg_swap : ∀ m a b, f5Dot m (f5Neg m a) b = f5Dot m a (f5Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    simp only [f5Dot, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        f5Dot_neg_swap q (a / 5) (b / 5)]
    have ha := Nat.mod_lt a (by omega : 0 < 5)
    have hb := Nat.mod_lt b (by omega : 0 < 5)
    have h2 : ((5 - a % 5) % 5 * (b % 5)) % 5 = ((a % 5) * ((5 - b % 5) % 5)) % 5 := by
      match hA : a % 5, hB : b % 5 with
      | 0, _ | _, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp
      | _ + 5, _ => omega
      | _, _ + 5 => omega
    rw [Nat.add_mod, h2, ← Nat.add_mod]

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
        simp only [f5Add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hr, Nat.zero_add]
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

theorem intFinSum_f5_neg (f : Nat → Int) :
    ∀ n, intFinSum (fun x => f (f5Neg n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0 => by simp [intFinSum, f5Neg]
  | n + 1 => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Neg (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((5 - r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Neg (n + 1) (r + 5 * q) = (5 - r) % 5 + 5 * f5Neg n q := by
        intro q _
        simp only [f5Neg]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_neg (fun u => f ((5 - r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]
    simp [intFinSum]
    omega

/-! ### Part 2: Exact `Z[ζ_5]` Ring & Theorem 1 (Trace-to-Norm & Galois-2 Sandwich) -/

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩
def cAdd (a b : Cyc5) : Cyc5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def cScale (k : Int) (a : Cyc5) : Cyc5 := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩
def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩
def cSigma2 (a : Cyc5) : Cyc5 := ⟨a.c0, a.c3, a.c1, a.c4, a.c2⟩

def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0*b.c0 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1,
   a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2,
   a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 + a.c3*b.c4 + a.c4*b.c3,
   a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 + a.c4*b.c4,
   a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0⟩

def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4
def gnorm (a : Cyc5) : Int := cTrace (cMul a (cConj a))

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
  simp [cMul, cAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a
  cases b
  cases c
  simp [cMul, cAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a
  simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a
  simp [cMul, cZero]

theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by
  cases a
  cases b
  simp [cMul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a
  cases b
  cases c
  simp [cMul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a
  cases b
  simp [cMul, cScale]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a
  cases b
  simp [cMul, cScale]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem gnorm_nonneg (a : Cyc5) : 0 <= gnorm a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    have hid : gnorm ⟨a0, a1, a2, a3, a4⟩ =
        (a0 - a1)*(a0 - a1) + (a0 - a2)*(a0 - a2) + (a0 - a3)*(a0 - a3) + (a0 - a4)*(a0 - a4) +
        (a1 - a2)*(a1 - a2) + (a1 - a3)*(a1 - a3) + (a1 - a4)*(a1 - a4) +
        (a2 - a3)*(a2 - a3) + (a2 - a4)*(a2 - a4) + (a3 - a4)*(a3 - a4) := by
      simp [gnorm, cTrace, cMul, cConj]
      grind
    rw [hid]
    have h01 := int_sq_nonneg (a0 - a1)
    have h02 := int_sq_nonneg (a0 - a2)
    have h03 := int_sq_nonneg (a0 - a3)
    have h04 := int_sq_nonneg (a0 - a4)
    have h12 := int_sq_nonneg (a1 - a2)
    have h13 := int_sq_nonneg (a1 - a3)
    have h14 := int_sq_nonneg (a1 - a4)
    have h23 := int_sq_nonneg (a2 - a3)
    have h24 := int_sq_nonneg (a2 - a4)
    have h34 := int_sq_nonneg (a3 - a4)
    omega

/-- **MAIN THEOREM 1A (Exact 6-square SOS trace bound in `Z[ζ_5]`)**:
    `cTrace u * cTrace u <= 4 * gnorm u`. -/
theorem cyc5_trace_sq_le_4_gnorm (u : Cyc5) : cTrace u * cTrace u <= 4 * gnorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 =>
    let d1 := a0 - a1
    let d2 := a0 - a2
    let d3 := a0 - a3
    let d4 := a0 - a4
    have hid : 4 * gnorm ⟨a0, a1, a2, a3, a4⟩ - cTrace ⟨a0, a1, a2, a3, a4⟩ * cTrace ⟨a0, a1, a2, a3, a4⟩ =
        5 * ((d1 - d2)*(d1 - d2) + (d1 - d3)*(d1 - d3) + (d1 - d4)*(d1 - d4) +
             (d2 - d3)*(d2 - d3) + (d2 - d4)*(d2 - d4) + (d3 - d4)*(d3 - d4)) := by
      dsimp only [d1, d2, d3, d4]
      simp [gnorm, cTrace, cMul, cConj]
      grind
    have h1 := int_sq_nonneg (d1 - d2)
    have h2 := int_sq_nonneg (d1 - d3)
    have h3 := int_sq_nonneg (d1 - d4)
    have h4 := int_sq_nonneg (d2 - d3)
    have h5 := int_sq_nonneg (d2 - d4)
    have h6 := int_sq_nonneg (d3 - d4)
    omega

/-- **MAIN THEOREM 1B (Exact Galois-2 sandwich in `Z[ζ_5]`)**:
    `2 * gnorm (u * conj u) <= gnorm u * gnorm u <= 4 * gnorm (u * conj u)`. -/
theorem cyc5_gnorm_sq_sandwich (u : Cyc5) :
    2 * gnorm (cMul u (cConj u)) <= gnorm u * gnorm u ∧
    gnorm u * gnorm u <= 4 * gnorm (cMul u (cConj u)) := by
  refine ⟨?_, cyc5_trace_sq_le_4_gnorm (cMul u (cConj u))⟩
  have hnn := gnorm_nonneg (cMul u (cSigma2 u))
  have hid : gnorm u * gnorm u - 2 * gnorm (cMul u (cConj u)) = 2 * gnorm (cMul u (cSigma2 u)) := by
    cases u
    simp [gnorm, cTrace, cMul, cConj, cSigma2]
    grind
  omega

/-- Supplementary sharpness check: `zetaPow 0` attains equality in Theorem 1A and the
    upper bound of Theorem 1B. -/
theorem cyc5_trace_gnorm_sharp :
    cTrace (zetaPow 0) * cTrace (zetaPow 0) = 4 * gnorm (zetaPow 0) ∧
    gnorm (zetaPow 0) * gnorm (zetaPow 0) = 4 * gnorm (cMul (zetaPow 0) (cConj (zetaPow 0))) := by
  decide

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
    cases n <;> simp [f5Dot]
    exact Nat.mod_lt _ (by omega)
  have hlt2 : f5Dot n g x < 5 := by
    cases n <;> simp [f5Dot]
    exact Nat.mod_lt _ (by omega)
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
    simp [cAdd]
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
  | 0 => rfl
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
        simp [cAdd]
        omega
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n → cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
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
      simp only [f5Dot]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace
      (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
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

/-! ### Part 3: Theorem 2 — Exact `Z[ζ_5]` `U^2` Parseval & `U^3` Bilinear Spectral Sandwich -/

def dft5 (n : Nat) (F : Nat → Int) (g : Nat) : Cyc5 :=
  cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)

def U2_f5 (n : Nat) (F : Nat → Int) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun x =>
    F x * F (f5Add n x h1) * F (f5Add n x h2) * F (f5Add n (f5Add n x h1) h2))
    (5 ^ n)) (5 ^ n)) (5 ^ n)

def U3_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun dh => U2_f5 n (fun x => f x * f (f5Add n x dh))) (5 ^ n)

def W_spec (n : Nat) (f : Nat → Int) (h g : Nat) : Int :=
  gnorm (dft5 n (fun x => f x * f (f5Add n x h)) g)

/-- **MAIN THEOREM 2A (Exact `Z[ζ_5]` `U^2` Parseval identity)**:
    `∑_{g < 5^n} gnorm (dft5 n F g * conj (dft5 n F g)) = 4 * 5^n * U2_f5 n F`. -/
theorem f5_u2_parseval_exact_cyc5 (n : Nat) (F : Nat → Int) :
    intFinSum (fun g => gnorm (cMul (dft5 n F g) (cConj (dft5 n F g)))) (5 ^ n) =
    4 * ((5 ^ n : Nat) : Int) * U2_f5 n F := by
  have h1 : ∀ g, gnorm (cMul (dft5 n F g) (cConj (dft5 n F g))) =
      intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        (F x0 * F x1 * F x2 * F x3) *
        cTrace (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)))
        (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro g
    unfold gnorm dft5
    have hc_self : ∀ u : Cyc5, cConj (cMul u (cConj u)) = cMul u (cConj u) := fun u => by
      cases u
      simp only [cConj, cMul]
      congr 1 <;> grind
    rw [hc_self]
    have hexp4 : cMul (cMul (cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n))
                            (cConj (cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n))))
                      (cMul (cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n))
                            (cConj (cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)))) =
        cycFinSum (fun x0 => cycFinSum (fun x1 => cycFinSum (fun x2 => cycFinSum (fun x3 =>
          cScale (F x0 * F x1 * F x2 * F x3)
            (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)))
          (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      let A := cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)
      let B := cConj A
      have hre : cMul (cMul A B) (cMul A B) = cMul (cMul A A) (cMul B B) := by
        rw [cMul_assoc, ← cMul_assoc B A B, cMul_comm B A, cMul_assoc A B B, ← cMul_assoc]
      rw [hre]
      have hBB : cMul (cMul A A) (cMul B B) =
          cycFinSum (fun x0 => cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) A) (cMul B B)) (5 ^ n) := by
        rw [cycFinSum_mul_right (cMul B B), cycFinSum_mul_right A]
      rw [hBB]
      apply cycFinSum_congr (5 ^ n)
      intro x0 _
      have hx1 : cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) A) (cMul B B) =
          cycFinSum (fun x1 =>
            cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1))))
                 (cMul B B)) (5 ^ n) := by
        rw [cycFinSum_mul_right (cMul B B), cycFinSum_mul_left (cScale (F x0) (zetaPow (f5Dot n g x0)))]
      rw [hx1]
      apply cycFinSum_congr (5 ^ n)
      intro x1 _
      have hB_eq : B = cycFinSum (fun i => cConj (cScale (F i) (zetaPow (f5Dot n g i)))) (5 ^ n) := by
        dsimp only [B, A]
        exact cycFinSum_conj _ (5 ^ n)
      have hx2 :
          cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1)))) (cMul B B) =
          cycFinSum (fun x2 =>
            cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1))))
                 (cMul (cConj (cScale (F x2) (zetaPow (f5Dot n g x2)))) B)) (5 ^ n) := by
        conv => lhs; rhs; arg 1; rw [hB_eq]
        rw [← cycFinSum_mul_right B, ← cycFinSum_mul_left]
      rw [hx2]
      apply cycFinSum_congr (5 ^ n)
      intro x2 _
      have hx3 :
          cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1))))
               (cMul (cConj (cScale (F x2) (zetaPow (f5Dot n g x2)))) B) =
          cycFinSum (fun x3 =>
            cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1))))
                 (cMul (cConj (cScale (F x2) (zetaPow (f5Dot n g x2))))
                       (cConj (cScale (F x3) (zetaPow (f5Dot n g x3)))))) (5 ^ n) := by
        conv => lhs; rhs; rhs; rw [hB_eq]
        rw [← cycFinSum_mul_left (cConj (cScale (F x2) (zetaPow (f5Dot n g x2)))), ← cycFinSum_mul_left]
      rw [hx3]
      apply cycFinSum_congr (5 ^ n)
      intro x3 _
      rw [cConj_scale, cConj_scale]
      have hs : ∀ (a b c d : Int) (u : Cyc5),
          cScale a (cScale b (cScale c (cScale d u))) = cScale (a * b * c * d) u :=
        fun a b c d u => by
          cases u
          simp [cScale]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
      have h1' : cScale (F x0) (cScale (F x1) (cScale (F x2) (cScale (F x3)
          (cMul (cMul (zetaPow (f5Dot n g x0)) (zetaPow (f5Dot n g x1)))
                (cMul (cConj (zetaPow (f5Dot n g x2))) (cConj (zetaPow (f5Dot n g x3)))))))) =
          cScale (F x0 * F x1 * F x2 * F x3)
            (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)) := by
        rw [hs]
        congr 1
        rw [zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_mul, zetaPow_mul, zetaPow_mul]
        unfold zetaPow
        have hsum_mod :
            (f5Dot n g x0 + f5Dot n g x1 + (f5Dot n (f5Neg n g) x2 + f5Dot n (f5Neg n g) x3)) % 5 =
            f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g % 5 := by
          have h12 : (f5Dot n g x0 + f5Dot n g x1) % 5 = f5Dot n g (f5Add n x0 x1) :=
            (f5Dot_add_right n g x0 x1).symm
          have h34 : (f5Dot n (f5Neg n g) x2 + f5Dot n (f5Neg n g) x3) % 5 =
              f5Dot n (f5Neg n g) (f5Add n x2 x3) :=
            (f5Dot_add_right n (f5Neg n g) x2 x3).symm
          have hswap : f5Dot n (f5Neg n g) (f5Add n x2 x3) =
              f5Dot n g (f5Neg n (f5Add n x2 x3)) :=
            f5Dot_neg_swap n g (f5Add n x2 x3)
          rw [Nat.add_mod (f5Dot n g x0 + f5Dot n g x1), h12, h34, hswap,
              ← f5Dot_add_right, f5Dot_comm]
          unfold f5Sub
          rw [Nat.mod_eq_of_lt (by cases n <;> simp [f5Dot]; exact Nat.mod_lt _ (by omega))]
        rw [hsum_mod]
      have hfin :
          cMul (cMul (cScale (F x0) (zetaPow (f5Dot n g x0))) (cScale (F x1) (zetaPow (f5Dot n g x1))))
               (cMul (cScale (F x2) (cConj (zetaPow (f5Dot n g x2)))) (cScale (F x3) (cConj (zetaPow (f5Dot n g x3))))) =
          cScale (F x0) (cScale (F x1) (cScale (F x2) (cScale (F x3)
            (cMul (cMul (zetaPow (f5Dot n g x0)) (zetaPow (f5Dot n g x1)))
                  (cMul (cConj (zetaPow (f5Dot n g x2))) (cConj (zetaPow (f5Dot n g x3)))))))) := by
        rw [cMul_scale_left, cMul_scale_right, cMul_scale_left, cMul_scale_right,
            cMul_scale_left, cMul_scale_left, cMul_scale_right, cMul_scale_right, hs, hs]
        congr 1
        grind
      rw [← hfin] at h1'
      exact h1'
    rw [hexp4, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x0 _
    rw [cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x1 _
    rw [cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x2 _
    rw [cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x3 _
    rw [cTrace_scale]
  rw [intFinSum_congr (5 ^ n) (fun g _ => h1 g)]
  rw [intFinSum_swap]
  have hs1 : ∀ x0, x0 < 5 ^ n →
      intFinSum (fun g => intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        (F x0 * F x1 * F x2 * F x3) *
        cTrace (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)))
        (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        if f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0
        then (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F x3) else 0)
        (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro x0 _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x1 _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x2 _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x3 _
    rw [intFinSum_mul_left, ← cycFinSum_trace]
    have hid1 :
        cTrace (cycFinSum (fun g => zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)) (5 ^ n)) =
        cTrace (cMul (zetaPow 0) (cycFinSum (fun g => zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)) (5 ^ n))) := by
      congr 1
      cases cycFinSum (fun g => zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) g)) (5 ^ n)
      simp [zetaPow, cMul]
    rw [hid1, f5_char_orthog_trace (zetaPow 0) n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) (f5Sub_lt n _ _)]
    have htr0 : cTrace (zetaPow 0) = 4 := rfl
    rw [htr0]
    by_cases h0 : f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0
    · simp only [h0, ite_true]
      grind
    · simp [h0]
  rw [intFinSum_congr (5 ^ n) hs1]
  have helim : ∀ x0 x1 x2, x0 < 5 ^ n → x1 < 5 ^ n → x2 < 5 ^ n →
      intFinSum (fun x3 => if f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0
        then (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F x3) else 0) (5 ^ n) =
      (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F (f5Sub n (f5Add n x0 x1) x2)) := by
    intro x0 x1 x2 _ _ _
    have hiff : ∀ x3, x3 < 5 ^ n →
        (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0 ↔ x3 = f5Sub n (f5Add n x0 x1) x2) := by
      intro x3 hx3
      constructor
      · intro h0
        have h1' : f5Add n x2 x3 = f5Add n x0 x1 := by
          have hc := f5Sub_add_cancel n (f5Add n x0 x1) (f5Add n x2 x3) (f5Add_lt n x0 x1)
          rw [h0, f5Add_comm, f5Add_zero_right n _ (f5Add_lt n x2 x3)] at hc
          exact hc
        have h2' : f5Sub n (f5Add n x0 x1) x2 = f5Sub n (f5Add n x2 x3) x2 := by rw [h1']
        rw [h2']
        unfold f5Sub
        rw [f5Add_comm n x2 x3, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x3 hx3]
      · intro he
        subst he
        have hc : f5Add n x2 (f5Sub n (f5Add n x0 x1) x2) = f5Add n x0 x1 := by
          rw [f5Add_comm, f5Sub_add_cancel n (f5Add n x0 x1) x2 (f5Add_lt n x0 x1)]
        rw [hc, f5Sub_self]
    calc intFinSum (fun x3 => if f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0
            then (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F x3) else 0) (5 ^ n)
        = intFinSum (fun x3 => if x3 = f5Sub n (f5Add n x0 x1) x2
            then (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F x3) else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun x3 hx3 => by simp only [hiff x3 hx3])
      _ = (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F (f5Sub n (f5Add n x0 x1) x2)) :=
          intFinSum_indicator (fun x3 => (4 * ((5 ^ n : Nat) : Int)) * (F x0 * F x1 * F x2 * F x3))
            (f5Sub n (f5Add n x0 x1) x2) (5 ^ n) (f5Sub_lt n _ _)
  rw [intFinSum_congr (5 ^ n) (fun x0 hx0 =>
        intFinSum_congr (5 ^ n) (fun x1 hx1 =>
          intFinSum_congr (5 ^ n) (fun x2 hx2 => helim x0 x1 x2 hx0 hx1 hx2)))]
  rw [intFinSum_congr (5 ^ n) (fun x0 _ => by
        rw [intFinSum_congr (5 ^ n) (fun x1 _ => intFinSum_mul_left _ _ (5 ^ n)), intFinSum_mul_left]),
      intFinSum_mul_left]
  congr 1
  unfold U2_f5
  have hre_inner : ∀ x0, x0 < 5 ^ n →
      intFinSum (fun x1 => intFinSum (fun x2 =>
        F x0 * F x1 * F x2 * F (f5Sub n (f5Add n x0 x1) x2)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun h2 =>
        F x0 * F (f5Add n x0 h1) * F (f5Add n x0 h2) * F (f5Add n (f5Add n x0 h1) h2))
        (5 ^ n)) (5 ^ n) := by
    intro x0 _
    rw [intFinSum_swap]
    rw [← intFinSum_f5_translate
      (fun x2 => intFinSum (fun x1 => F x0 * F x1 * F x2 * F (f5Sub n (f5Add n x0 x1) x2)) (5 ^ n)) n x0]
    apply intFinSum_congr (5 ^ n)
    intro h1 _
    rw [← intFinSum_f5_translate
      (fun x1 => F x0 * F x1 * F (f5Add n h1 x0) * F (f5Sub n (f5Add n x0 x1) (f5Add n h1 x0)))
      n (f5Add n x0 h1)]
    apply intFinSum_congr (5 ^ n)
    intro h2 _
    have e1 : f5Add n h1 x0 = f5Add n x0 h1 := f5Add_comm n h1 x0
    have e2 : f5Add n h2 (f5Add n x0 h1) = f5Add n (f5Add n x0 h1) h2 := f5Add_comm n h2 (f5Add n x0 h1)
    have e3 : f5Sub n (f5Add n x0 (f5Add n h2 (f5Add n x0 h1))) (f5Add n h1 x0) = f5Add n x0 h2 := by
      rw [e2, e1]
      unfold f5Sub
      rw [f5Add_comm n (f5Add n x0 h1) h2, ← f5Add_assoc n x0 h2 (f5Add n x0 h1),
          f5Add_assoc, f5Add_neg_self, f5Add_zero_right n _ (f5Add_lt n x0 h2)]
    rw [e3, e1, e2]
    grind
  rw [intFinSum_congr (5 ^ n) hre_inner, intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro h1 _
  rw [intFinSum_swap]

/-- **MAIN THEOREM 2B (Exact `U^3` bilinear spectral energy sandwich)**:
    `8 * 5^n * U3_f5 n f <= ∑_{h, g < 5^n} W_spec n f h g ^ 2 <= 16 * 5^n * U3_f5 n f`. -/
theorem f5_u3_bilinear_spectrum_sandwich (n : Nat) (f : Nat → Int) :
    8 * ((5 ^ n : Nat) : Int) * U3_f5 n f <=
      intFinSum (fun h => intFinSum (fun g => W_spec n f h g * W_spec n f h g) (5 ^ n)) (5 ^ n) ∧
    intFinSum (fun h => intFinSum (fun g => W_spec n f h g * W_spec n f h g) (5 ^ n)) (5 ^ n) <=
      16 * ((5 ^ n : Nat) : Int) * U3_f5 n f := by
  have hparseval :
      intFinSum (fun h => intFinSum (fun g =>
        gnorm (cMul (dft5 n (fun x => f x * f (f5Add n x h)) g)
                    (cConj (dft5 n (fun x => f x * f (f5Add n x h)) g)))) (5 ^ n)) (5 ^ n) =
      4 * ((5 ^ n : Nat) : Int) * U3_f5 n f := by
    unfold U3_f5
    rw [intFinSum_congr (5 ^ n) (fun h _ => f5_u2_parseval_exact_cyc5 n (fun x => f x * f (f5Add n x h))),
        intFinSum_mul_left]
  constructor
  · have hm := intFinSum_mono (5 ^ n) (fun h _ =>
      intFinSum_mono (5 ^ n) (fun g _ =>
        (cyc5_gnorm_sq_sandwich (dft5 n (fun x => f x * f (f5Add n x h)) g)).1))
    rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_mul_left 2 _ (5 ^ n)),
        intFinSum_mul_left, hparseval] at hm
    unfold W_spec
    grind
  · have hm := intFinSum_mono (5 ^ n) (fun h _ =>
      intFinSum_mono (5 ^ n) (fun g _ =>
        (cyc5_gnorm_sq_sandwich (dft5 n (fun x => f x * f (f5Add n x h)) g)).2))
    rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_mul_left 4 _ (5 ^ n)),
        intFinSum_mul_left, hparseval] at hm
    unfold W_spec
    grind

/-! ### Part 4: Theorems 3 & 4 — Universal Weighted Shift-Coupling & Spectral Energy Floor -/

def S_weighted (n : Nat) (w : Nat → Nat → Int) (f : Nat → Int) : Int :=
  intFinSum (fun h => intFinSum (fun g => w h g * W_spec n f h g) (5 ^ n)) (5 ^ n)

def r_diff2D (n : Nat) (w : Nat → Nat → Int) (dh dg : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)

def E_add2D (n : Nat) (w : Nat → Nat → Int) : Int :=
  intFinSum (fun dh => intFinSum (fun dg => r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n)) (5 ^ n)

def L2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) (5 ^ n)

/-- **MAIN THEOREM 3 (Universal weighted / subspace bilinear shift-coupling inequality)**:
    For every `n : Nat`, `f : F_5^n → Int`, and 2D weight `w : F_5^n × F_5^n → Int`:
      `(S_weighted n w f)^4 <= 256 * 5^n * (L2_f5 n f)^4 * U3_f5 n f * E_add2D n w`.
    In normalized complex units `W_C = W_spec / 4`, the constant is `1`. -/
theorem m03_universal_weighted_shift_coupling_const1 (n : Nat) (w : Nat → Nat → Int) (f : Nat → Int) :
    let S := S_weighted n w f
    let L2 := L2_f5 n f
    (S * S) * (S * S) <= 256 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2)) * U3_f5 n f * E_add2D n w := by
  intro S L2
  let Z : Nat → Nat → Cyc5 := fun a b =>
    cycFinSum (fun h => cycFinSum (fun g =>
      cScale (w h g * f (f5Add n a h) * f (f5Add n b h))
        (zetaPow (f5Dot n g (f5Sub n a b)))) (5 ^ n)) (5 ^ n)
  -- STEP 1A: Exact identity `S = ∑_{a, b} (f a * f b) * cTrace (Z a b)`.
  have hS_repr : S = intFinSum (fun a => intFinSum (fun b => (f a * f b) * cTrace (Z a b)) (5 ^ n)) (5 ^ n) := by
    dsimp only [S]
    unfold S_weighted W_spec gnorm dft5
    have hpt : ∀ h g,
        w h g * cTrace (cMul (cycFinSum (fun x => cScale (f x * f (f5Add n x h)) (zetaPow (f5Dot n g x))) (5 ^ n))
                             (cConj (cycFinSum (fun x => cScale (f x * f (f5Add n x h)) (zetaPow (f5Dot n g x))) (5 ^ n)))) =
        intFinSum (fun a => intFinSum (fun b =>
          (f a * f b) * cTrace (cScale (w h g * f (f5Add n a h) * f (f5Add n b h))
            (zetaPow (f5Dot n g (f5Sub n a b))))) (5 ^ n)) (5 ^ n) := by
      intro h g
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace, ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro a _
      rw [← cycFinSum_mul_left, cycFinSum_trace, ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro b _
      rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale, cTrace_scale]
      have hz : cMul (zetaPow (f5Dot n g a)) (cConj (zetaPow (f5Dot n g b))) =
                zetaPow (f5Dot n g (f5Sub n a b)) := by
        rw [zetaPow_dot_neg, zetaPow_mul]
        unfold zetaPow
        rw [f5Dot_neg_swap, ← f5Dot_add_right]
        unfold f5Sub
        rw [Nat.mod_eq_of_lt (by cases n <;> simp [f5Dot]; exact Nat.mod_lt _ (by omega))]
      rw [hz]
      grind
    rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_congr (5 ^ n) (fun g _ => hpt h g))]
    have hsw : ∀ h,
        intFinSum (fun g => intFinSum (fun a => intFinSum (fun b =>
          (f a * f b) * cTrace (cScale (w h g * f (f5Add n a h) * f (f5Add n b h))
            (zetaPow (f5Dot n g (f5Sub n a b))))) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun a => intFinSum (fun b => intFinSum (fun g =>
          (f a * f b) * cTrace (cScale (w h g * f (f5Add n a h) * f (f5Add n b h))
            (zetaPow (f5Dot n g (f5Sub n a b))))) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro h
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro a _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun h _ => hsw h), intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro a _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro b _
    rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_mul_left (f a * f b) _ (5 ^ n)),
        intFinSum_mul_left]
    congr 1
    dsimp only [Z]
    rw [cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro h _
    rw [cycFinSum_trace]
  -- STEP 1B: Apply 2D Cauchy-Schwarz in `(a, b)` + `cyc5_trace_sq_le_4_gnorm`.
  have hS2_le : S * S <= 4 * (L2 * L2) * intFinSum (fun a => intFinSum (fun b => gnorm (Z a b)) (5 ^ n)) (5 ^ n) := by
    rw [hS_repr]
    have hcs := int_cs_2d (fun a b => f a * f b) (fun a b => cTrace (Z a b)) (5 ^ n) (5 ^ n)
    have hff : intFinSum (fun a => intFinSum (fun b => (f a * f b) * (f a * f b)) (5 ^ n)) (5 ^ n) = L2 * L2 := by
      dsimp only [L2]
      unfold L2_f5
      rw [intFinSum_congr (5 ^ n) (fun a _ => by
            rw [intFinSum_congr (5 ^ n) (fun b _ => by grind : ∀ b, b < 5 ^ n →
                  (f a * f b) * (f a * f b) = (f a * f a) * (f b * f b)),
                intFinSum_mul_left]),
          intFinSum_mul_right]
    rw [hff] at hcs
    have htr4 : intFinSum (fun a => intFinSum (fun b => cTrace (Z a b) * cTrace (Z a b)) (5 ^ n)) (5 ^ n) <=
                4 * intFinSum (fun a => intFinSum (fun b => gnorm (Z a b)) (5 ^ n)) (5 ^ n) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ n)
      intro a _
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ n)
      intro b _
      exact cyc5_trace_sq_le_4_gnorm (Z a b)
    have hL2_nn : 0 <= L2 * L2 := int_sq_nonneg L2
    have hm := Int.mul_le_mul_of_nonneg_left htr4 hL2_nn
    grind
  -- STEP 1C: Exact identity `∑_{a, b} gnorm (Z a b) = ∑_{dh, dg} r_diff2D n w dh dg * W_spec n f dh dg`.
  let J1 := intFinSum (fun dh => intFinSum (fun dg => r_diff2D n w dh dg * W_spec n f dh dg) (5 ^ n)) (5 ^ n)
  have hZ_eq_J1 : intFinSum (fun a => intFinSum (fun b => gnorm (Z a b)) (5 ^ n)) (5 ^ n) = J1 := by
    have hW_neg : ∀ dh dg, W_spec n f dh (f5Neg n dg) = W_spec n f dh dg := by
      intro dh dg
      unfold W_spec dft5
      have hc : cycFinSum (fun x => cScale (f x * f (f5Add n x dh)) (zetaPow (f5Dot n (f5Neg n dg) x))) (5 ^ n) =
                cConj (cycFinSum (fun x => cScale (f x * f (f5Add n x dh)) (zetaPow (f5Dot n dg x))) (5 ^ n)) := by
        rw [cycFinSum_conj]
        apply cycFinSum_congr (5 ^ n)
        intro x _
        rw [cConj_scale, zetaPow_dot_neg]
      rw [hc]
      unfold gnorm
      cases cycFinSum (fun x => cScale (f x * f (f5Add n x dh)) (zetaPow (f5Dot n dg x))) (5 ^ n)
      simp [cConj, cMul, cTrace]
      grind
    have hptZ : ∀ a b, gnorm (Z a b) =
        intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
          (w h1 g1 * w h2 g2) *
          cTrace (cMul (cScale (f (f5Add n a h1) * f (f5Add n a h2)) (zetaPow (f5Dot n (f5Sub n g1 g2) a)))
                       (cScale (f (f5Add n b h1) * f (f5Add n b h2)) (cConj (zetaPow (f5Dot n (f5Sub n g1 g2) b))))))
          (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro a b
      dsimp only [Z]
      unfold gnorm
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      rw [← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro g1 _
      rw [← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro h2 _
      rw [cycFinSum_conj, ← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro g2 _
      rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale,
          cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
      have hz : cMul (zetaPow (f5Dot n g1 (f5Sub n a b))) (cConj (zetaPow (f5Dot n g2 (f5Sub n a b)))) =
                cMul (zetaPow (f5Dot n (f5Sub n g1 g2) a)) (cConj (zetaPow (f5Dot n (f5Sub n g1 g2) b))) := by
        rw [zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_mul, zetaPow_mul]
        unfold zetaPow
        rw [← f5Dot_add_left, f5Dot_neg_swap n (f5Sub n g1 g2) b, ← f5Dot_add_right]
        unfold f5Sub
        rfl
      rw [hz]
      grind
    rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hptZ a b))]
    have hsw_b : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
        intFinSum (fun b => intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
          F b h1 g1 h2 g2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 => intFinSum (fun b =>
          F b h1 g1 h2 g2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro F
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro g1 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro h2 _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun a _ => hsw_b _), hsw_b]
    have hinner_ab : ∀ h1 g1 h2 g2, h2 < 5 ^ n →
        intFinSum (fun a => intFinSum (fun b =>
          (w h1 g1 * w h2 g2) *
          cTrace (cMul (cScale (f (f5Add n a h1) * f (f5Add n a h2)) (zetaPow (f5Dot n (f5Sub n g1 g2) a)))
                       (cScale (f (f5Add n b h1) * f (f5Add n b h2)) (cConj (zetaPow (f5Dot n (f5Sub n g1 g2) b))))))
          (5 ^ n)) (5 ^ n) =
        (w h1 g1 * w h2 g2) * W_spec n f (f5Sub n h2 h1) (f5Sub n g1 g2) := by
      intro h1 g1 h2 g2 hh2
      rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_mul_left (w h1 g1 * w h2 g2) _ (5 ^ n)),
          intFinSum_mul_left]
      congr 1
      let dg := f5Sub n g1 g2
      let dh := f5Sub n h2 h1
      have hphase_inv : ∀ a b,
          cMul (zetaPow (f5Dot n dg a)) (cConj (zetaPow (f5Dot n dg b))) =
          cMul (zetaPow (f5Dot n dg (f5Add n a h1))) (cConj (zetaPow (f5Dot n dg (f5Add n b h1)))) := by
        intro a b
        rw [zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_mul, zetaPow_mul]
        unfold zetaPow
        have h1' : (f5Dot n dg (f5Add n a h1) + f5Dot n (f5Neg n dg) (f5Add n b h1)) % 5 =
                   (f5Dot n dg a + f5Dot n (f5Neg n dg) b) % 5 := by
          rw [f5Dot_add_right, f5Dot_add_right, Nat.add_mod, Nat.mod_mod,
              Nat.mod_mod (f5Dot n (f5Neg n dg) b + _), ← Nat.add_mod]
          have hre : f5Dot n dg a + f5Dot n dg h1 + (f5Dot n (f5Neg n dg) b + f5Dot n (f5Neg n dg) h1) =
                     (f5Dot n dg a + f5Dot n (f5Neg n dg) b) + (f5Dot n (f5Neg n dg) h1 + f5Dot n dg h1) := by omega
          rw [hre, Nat.add_mod (_ + _), f5Dot_neg_left, Nat.add_zero, Nat.mod_mod]
        rw [h1']
      have ha_re : ∀ a, f5Add n a h2 = f5Add n (f5Add n a h1) dh := fun a => by
        dsimp only [dh]
        rw [f5Add_assoc, f5Add_comm n h1 (f5Sub n h2 h1), f5Sub_add_cancel n h2 h1 hh2]
      have hre_ab : ∀ a b,
          cTrace (cMul (cScale (f (f5Add n a h1) * f (f5Add n a h2)) (zetaPow (f5Dot n dg a)))
                       (cScale (f (f5Add n b h1) * f (f5Add n b h2)) (cConj (zetaPow (f5Dot n dg b))))) =
          cTrace (cMul (cScale (f (f5Add n a h1) * f (f5Add n (f5Add n a h1) dh)) (zetaPow (f5Dot n dg (f5Add n a h1))))
                       (cConj (cScale (f (f5Add n b h1) * f (f5Add n (f5Add n b h1) dh)) (zetaPow (f5Dot n dg (f5Add n b h1)))))) := by
        intro a b
        rw [cConj_scale, cMul_scale_left, cMul_scale_right, cMul_scale_left, cMul_scale_right,
            ha_re a, ha_re b, hphase_inv a b]
      rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hre_ab a b))]
      rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_f5_translate (fun b' =>
        cTrace (cMul (cScale (f (f5Add n a h1) * f (f5Add n (f5Add n a h1) dh)) (zetaPow (f5Dot n dg (f5Add n a h1))))
                     (cConj (cScale (f b' * f (f5Add n b' dh)) (zetaPow (f5Dot n dg b')))))) n h1)]
      rw [intFinSum_f5_translate (fun a' => intFinSum (fun b' =>
        cTrace (cMul (cScale (f a' * f (f5Add n a' dh)) (zetaPow (f5Dot n dg a')))
                     (cConj (cScale (f b' * f (f5Add n b' dh)) (zetaPow (f5Dot n dg b')))))) (5 ^ n)) n h1]
      unfold W_spec gnorm dft5
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro a' _
      rw [← cycFinSum_mul_left, cycFinSum_trace]
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun g1 _ =>
        intFinSum_congr (5 ^ n) (fun h2 hh2 => intFinSum_congr (5 ^ n) (fun g2 _ =>
          hinner_ab h1 g1 h2 g2 hh2))))]
    have hre_2 : ∀ h1 g1, h1 < 5 ^ n → g1 < 5 ^ n →
        intFinSum (fun h2 => intFinSum (fun g2 =>
          (w h1 g1 * w h2 g2) * W_spec n f (f5Sub n h2 h1) (f5Sub n g1 g2)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun dh => intFinSum (fun dg =>
          (w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) * W_spec n f dh dg) (5 ^ n)) (5 ^ n) := by
      intro h1 g1 _ hg1
      rw [← intFinSum_f5_translate
        (fun h2 => intFinSum (fun g2 => (w h1 g1 * w h2 g2) * W_spec n f (f5Sub n h2 h1) (f5Sub n g1 g2)) (5 ^ n))
        n h1]
      apply intFinSum_congr (5 ^ n)
      intro dh hdh
      rw [← intFinSum_f5_translate
        (fun g2 => (w h1 g1 * w (f5Add n dh h1) g2) * W_spec n f (f5Sub n (f5Add n dh h1) h1) (f5Sub n g1 g2))
        n g1]
      apply intFinSum_congr (5 ^ n)
      intro dg hdg
      have eh1 : f5Add n dh h1 = f5Add n h1 dh := f5Add_comm n dh h1
      have eg1 : f5Add n dg g1 = f5Add n g1 dg := f5Add_comm n dg g1
      have edh : f5Sub n (f5Add n dh h1) h1 = dh := by
        unfold f5Sub
        rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n dh hdh]
      have edg : f5Sub n g1 (f5Add n dg g1) = f5Neg n dg := by
        unfold f5Sub
        have hneg_add : ∀ a b, a < 5 ^ n → b < 5 ^ n →
            f5Neg n (f5Add n a b) = f5Add n (f5Neg n a) (f5Neg n b) := by
          intro a b _ _
          have h1' : f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b)) = 0 := by
            rw [f5Add_assoc, ← f5Add_assoc n b (f5Neg n a), f5Add_comm n b (f5Neg n a),
                f5Add_assoc n (f5Neg n a) b (f5Neg n b), f5Add_neg_self,
                f5Add_zero_right n _ (f5Neg_lt n a), f5Add_neg_self]
          have h2' : f5Add n (f5Neg n (f5Add n a b)) (f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b))) =
                     f5Neg n (f5Add n a b) := by
            rw [h1', f5Add_zero_right n _ (f5Neg_lt n _)]
          rw [← f5Add_assoc, f5Add_comm n (f5Neg n _) _, f5Add_neg_self,
              f5Add_comm, f5Add_zero_right n _ (f5Add_lt n _ _)] at h2'
          exact h2'.symm
        rw [hneg_add dg g1 hdg hg1, f5Add_comm n (f5Neg n dg) (f5Neg n g1), ← f5Add_assoc,
            f5Add_neg_self, f5Add_comm, f5Add_zero_right n _ (f5Neg_lt n dg)]
      rw [edh, edg, eh1, eg1, hW_neg dh dg]
    rw [intFinSum_congr (5 ^ n) (fun h1 hh1 => intFinSum_congr (5 ^ n) (fun g1 hg1 => hre_2 h1 g1 hh1 hg1))]
    have hsw2 : ∀ h1,
        intFinSum (fun g1 => intFinSum (fun dh => intFinSum (fun dg =>
          (w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) * W_spec n f dh dg) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun dh => intFinSum (fun dg => intFinSum (fun g1 =>
          (w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) * W_spec n f dh dg) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro h1
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro dh _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => hsw2 h1), intFinSum_swap]
    dsimp only [J1]
    unfold r_diff2D
    apply intFinSum_congr (5 ^ n)
    intro dh _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro dg _
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_right (W_spec n f dh dg) _ (5 ^ n)),
        intFinSum_mul_right]
  -- STEP 2: Apply 2D Cauchy-Schwarz in `(dh, dg)` on `J1^2` + Theorem 2B (`∑ W_spec^2 <= 16 * 5^n * U3`).
  rw [hZ_eq_J1] at hS2_le
  have hJ1_nn : 0 <= J1 := by
    rw [← hZ_eq_J1]
    exact intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => gnorm_nonneg _))
  have hJ1_sq : J1 * J1 <= E_add2D n w * (16 * ((5 ^ n : Nat) : Int) * U3_f5 n f) := by
    dsimp only [J1]
    unfold E_add2D
    have hcs2 := int_cs_2d (r_diff2D n w) (W_spec n f) (5 ^ n) (5 ^ n)
    have hW_ub := (f5_u3_bilinear_spectrum_sandwich n f).2
    have hE_nn : 0 <= intFinSum (fun dh => intFinSum (fun dg =>
        r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n)) (5 ^ n) :=
      intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
    exact Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_left hW_ub hE_nn)
  have hS4_1 := Int.mul_le_mul hS2_le hS2_le (int_sq_nonneg S)
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg L2)) hJ1_nn)
  have hS4_2 := Int.mul_le_mul_of_nonneg_left hJ1_sq
    (Int.mul_nonneg (by omega : (0 : Int) <= 16) (int_sq_nonneg (L2 * L2)))
  grind

/-- **MAIN THEOREM 4 (Unconditional 2D bilinear spectral additive-energy floor)**:
    Instantiating Theorem 3 directly on the full bilinear spectrum `w := W_spec n f`:
      `16 * (5^n)^3 * U3_f5 n f ^ 3 <= (L2_f5 n f)^4 * E_add2D n (W_spec n f)`. -/
theorem m03_sparse_bilinear_spectrum_additive_energy_floor (n : Nat) (f : Nat → Int) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let U3 := U3_f5 n f
    let L2 := L2_f5 n f
    16 * (N * N * N) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_add2D n (W_spec n f) := by
  intro N U3 L2
  have hT3 := m03_universal_weighted_shift_coupling_const1 n (W_spec n f) f
  have hS_lb := (f5_u3_bilinear_spectrum_sandwich n f).1
  have hU3_nn : 0 <= U3 := by
    have h1 := (f5_u3_bilinear_spectrum_sandwich n f).2
    have hW2_nn : 0 <= intFinSum (fun h => intFinSum (fun g => W_spec n f h g * W_spec n f h g) (5 ^ n)) (5 ^ n) :=
      intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
    have hNpos : 0 < N := by
      dsimp only [N]
      exact Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    by_cases hle : 0 <= U3
    · exact hle
    · exfalso
      have hneg : 16 * N * U3 < 0 := Int.mul_neg_of_pos_of_neg (by omega : 0 < 16 * N) (by omega : U3 < 0)
      dsimp only [N, U3] at hneg
      omega
  by_cases hU3_0 : U3 = 0
  · rw [hU3_0]
    simp only [Int.mul_zero]
    have hE_nn : 0 <= E_add2D n (W_spec n f) :=
      intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
    exact Int.mul_nonneg (int_sq_nonneg (L2 * L2)) hE_nn
  · have hU3_pos : 0 < U3 := by omega
    have hN_pos : 0 < N := by
      dsimp only [N]
      exact Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    have hS_eq : S_weighted n (W_spec n f) f =
        intFinSum (fun h => intFinSum (fun g => W_spec n f h g * W_spec n f h g) (5 ^ n)) (5 ^ n) := rfl
    rw [← hS_eq] at hS_lb
    have h8NU_nn : 0 <= 8 * N * U3 :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hN_pos)) hU3_nn
    have hsq2 := Int.mul_le_mul hS_lb hS_lb h8NU_nn (Int.le_trans h8NU_nn hS_lb)
    have hsq4 := Int.mul_le_mul hsq2 hsq2 (Int.mul_nonneg h8NU_nn h8NU_nn) (int_sq_nonneg _)
    have hcomb : (256 * N * U3) * (16 * (N * N * N) * (U3 * U3 * U3)) <=
                 (256 * N * U3) * (((L2 * L2) * (L2 * L2)) * E_add2D n (W_spec n f)) := by grind
    have hfac_pos : 0 < 256 * N * U3 := Int.mul_pos (Int.mul_pos (by omega) hN_pos) hU3_pos
    by_cases hle : 16 * (N * N * N) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_add2D n (W_spec n f)
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega : ((L2 * L2) * (L2 * L2)) * E_add2D n (W_spec n f) < 16 * (N * N * N) * (U3 * U3 * U3))
        hfac_pos
      omega

/-! ### Part 5: Supplementary All-Dimension Sharpness & Scaling Verification -/

private theorem W_spec_const_one (n h g : Nat) (hg : g < 5 ^ n) :
    W_spec n (fun _ => (1 : Int)) h g =
      if g = 0 then 4 * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) else 0 := by
  unfold W_spec gnorm dft5
  dsimp only
  simp only [Int.one_mul]
  have hscale : ∀ x, cScale (1 : Int) (zetaPow (f5Dot n g x)) = zetaPow (f5Dot n g x) := by
    intro x
    cases zetaPow (f5Dot n g x)
    simp [cScale]
  rw [cycFinSum_congr (5 ^ n) (fun x _ => hscale x)]
  rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
  have hrow : ∀ x, x < 5 ^ n →
      cTrace (cMul (zetaPow (f5Dot n g x))
                   (cycFinSum (fun y => cConj (zetaPow (f5Dot n g y))) (5 ^ n))) =
      if g = 0 then 4 * ((5 ^ n : Nat) : Int) else 0 := by
    intro x _
    have hconj_eq : cycFinSum (fun y => cConj (zetaPow (f5Dot n g y))) (5 ^ n) =
        cycFinSum (fun y => zetaPow (f5Dot n (f5Neg n g) y)) (5 ^ n) :=
      cycFinSum_congr (5 ^ n) (fun y _ => zetaPow_dot_neg n g y)
    rw [hconj_eq, f5_char_orthog_trace (zetaPow (f5Dot n g x)) n (f5Neg n g) (f5Neg_lt n g)]
    have hneg0 : f5Neg n g = 0 ↔ g = 0 := by
      constructor
      · intro hng
        have hc := f5Add_neg_self n g
        rw [hng, f5Add_zero_right n g hg] at hc
        exact hc
      · intro hg0
        subst hg0
        have hc := f5Add_neg_self n 0
        rw [f5Add_comm, f5Add_zero_right n (f5Neg n 0) (f5Neg_lt n 0)] at hc
        exact hc
    by_cases hg0 : g = 0
    · have hng0 : f5Neg n g = 0 := hneg0.mpr hg0
      rw [hng0]
      simp only [hg0, ite_true]
      have hz0 : ∀ m x, f5Dot m 0 x = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ q ih => intro x; simp [f5Dot, ih]
      rw [hz0 n x]
      have htr0 : cTrace (zetaPow 0) = 4 := rfl
      rw [htr0]
      grind
    · have hng_nz : f5Neg n g ≠ 0 := fun h => hg0 (hneg0.mp h)
      simp [hg0, hng_nz]
  rw [intFinSum_congr (5 ^ n) hrow, intFinSum_const]
  by_cases hg0 : g = 0
  · simp only [hg0, ite_true]
    grind
  · simp [hg0]

/-- Supplementary all-dimension sharpness theorem: for `f ≡ 1` and the trivial-frequency
    indicator weight `w h g = if g = 0 then 1 else 0`, Theorem 3 (`m03_universal_weighted_shift_coupling_const1`)
    achieves exact equality `256 * (5^n)^12 = 256 * (5^n)^12` for every `n : Nat`. -/
theorem m03_universal_weighted_shift_coupling_sharp_all_n (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let w : Nat → Nat → Int := fun _ g => if g = 0 then 1 else 0
    let S := S_weighted n w f
    let L2 := L2_f5 n f
    let N : Int := ((5 ^ n : Nat) : Int)
    (S * S) * (S * S) = 256 * N * ((L2 * L2) * (L2 * L2)) * U3_f5 n f * E_add2D n w ∧
    (S * S) * (S * S) = 256 * ((N * N * N) * (N * N * N)) * ((N * N * N) * (N * N * N)) := by
  intro f w S L2 N
  have hNpos : 0 < 5 ^ n := Nat.pow_pos (by omega)
  have hL2 : L2 = N := by
    dsimp only [L2, N, f]
    unfold L2_f5
    rw [intFinSum_congr (5 ^ n) (fun _ _ => by simp : ∀ x, x < 5 ^ n → (1 : Int) * 1 = 1),
        intFinSum_const]
    omega
  have hU3 : U3_f5 n f = (N * N) * (N * N) := by
    dsimp only [N, f]
    unfold U3_f5 U2_f5
    simp only [Int.mul_one, intFinSum_const]
    grind
  have hS : S = 4 * (N * N * N) := by
    dsimp only [S, N, f, w]
    unfold S_weighted
    have hinner : ∀ h, h < 5 ^ n →
        intFinSum (fun g => (if g = 0 then (1 : Int) else 0) * W_spec n (fun _ => 1) h g) (5 ^ n) =
        4 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) := by
      intro h _
      have hite : ∀ g, g < 5 ^ n →
          (if g = 0 then (1 : Int) else 0) * W_spec n (fun _ => 1) h g =
          if g = 0 then 4 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) else 0 := by
        intro g hg
        rw [W_spec_const_one n h g hg]
        by_cases hg0 : g = 0
        · simp only [hg0, ite_true]
          grind
        · simp [hg0]
      rw [intFinSum_congr (5 ^ n) hite,
          intFinSum_indicator (fun _ => 4 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int))) 0 (5 ^ n) hNpos]
    rw [intFinSum_congr (5 ^ n) hinner, intFinSum_const]
    grind
  have hE : E_add2D n w = N * N * N := by
    dsimp only [N, w]
    unfold E_add2D r_diff2D
    have hr : ∀ dg, dg < 5 ^ n →
        intFinSum (fun h1 => intFinSum (fun g1 =>
          (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n)) (5 ^ n) =
        if dg = 0 then ((5 ^ n : Nat) : Int) else 0 := by
      intro dg hdg
      have hg1_sum : ∀ h1, h1 < 5 ^ n →
          intFinSum (fun g1 =>
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n) =
          if dg = 0 then 1 else 0 := by
        intro h1 _
        have hite : ∀ g1, g1 < 5 ^ n →
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0) =
            if g1 = 0 then (if dg = 0 then 1 else 0) else 0 := by
          intro g1 _
          by_cases hg1 : g1 = 0
          · subst hg1
            rw [f5Add_comm, f5Add_zero_right n dg hdg]
            simp
          · simp [hg1]
        rw [intFinSum_congr (5 ^ n) hite,
            intFinSum_indicator (fun _ => if dg = 0 then (1 : Int) else 0) 0 (5 ^ n) hNpos]
      rw [intFinSum_congr (5 ^ n) hg1_sum, intFinSum_const]
      by_cases hdg0 : dg = 0
      · simp [hdg0]
      · simp [hdg0]
    have hdh : ∀ dh, dh < 5 ^ n →
        intFinSum (fun dg =>
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n)) (5 ^ n)) *
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n)) (5 ^ n))) (5 ^ n) =
        ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) := by
      intro dh _
      have hite : ∀ dg, dg < 5 ^ n →
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n)) (5 ^ n)) *
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            (if g1 = 0 then (1 : Int) else 0) * (if f5Add n g1 dg = 0 then 1 else 0)) (5 ^ n)) (5 ^ n)) =
          if dg = 0 then ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) else 0 := by
        intro dg hdg
        rw [hr dg hdg]
        by_cases hdg0 : dg = 0
        · simp [hdg0]
        · simp [hdg0]
      rw [intFinSum_congr (5 ^ n) hite,
          intFinSum_indicator (fun _ => ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) 0 (5 ^ n) hNpos]
    rw [intFinSum_congr (5 ^ n) hdh, intFinSum_const]
    grind
  rw [hS, hL2, hU3, hE]
  constructor <;> grind

/-- Supplementary all-dimension scaling check for Theorem 4: at `f ≡ 1`,
    the LHS equals `16 * (5^n)^15` and the RHS equals `256 * (5^n)^15` for every `n : Nat`. -/
theorem m03_sparse_bilinear_spectrum_energy_floor_const_one (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let N : Int := ((5 ^ n : Nat) : Int)
    let U3 := U3_f5 n f
    let L2 := L2_f5 n f
    16 * (N * N * N) * (U3 * U3 * U3) = 16 * (N * N * N * N * N) * (N * N * N * N * N) * (N * N * N * N * N) ∧
    ((L2 * L2) * (L2 * L2)) * E_add2D n (W_spec n f) =
      256 * (N * N * N * N * N) * (N * N * N * N * N) * (N * N * N * N * N) := by
  intro f N U3 L2
  have hNpos : 0 < 5 ^ n := Nat.pow_pos (by omega)
  have hL2 : L2 = N := by
    dsimp only [L2, N, f]
    unfold L2_f5
    rw [intFinSum_congr (5 ^ n) (fun _ _ => by simp : ∀ x, x < 5 ^ n → (1 : Int) * 1 = 1),
        intFinSum_const]
    omega
  have hU3 : U3 = (N * N) * (N * N) := by
    dsimp only [U3, N, f]
    unfold U3_f5 U2_f5
    simp only [Int.mul_one, intFinSum_const]
    grind
  have hE : E_add2D n (W_spec n f) = 256 * (N * N * N * N * N) * (N * N * N * N * N) * N := by
    dsimp only [N, f]
    unfold E_add2D r_diff2D
    have hr : ∀ dh dg, dg < 5 ^ n →
        intFinSum (fun h1 => intFinSum (fun g1 =>
          W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) =
        if dg = 0 then 16 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
          ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) else 0 := by
      intro dh dg hdg
      have hg1_sum : ∀ h1, h1 < 5 ^ n →
          intFinSum (fun g1 =>
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n) =
          if dg = 0 then 16 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
            ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) else 0 := by
        intro h1 _
        have hite : ∀ g1, g1 < 5 ^ n →
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg) =
            if g1 = 0 then (if dg = 0 then 16 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
              ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) else 0) else 0 := by
          intro g1 hg1
          rw [W_spec_const_one n h1 g1 hg1, W_spec_const_one n (f5Add n h1 dh) (f5Add n g1 dg) (f5Add_lt n g1 dg)]
          by_cases hg10 : g1 = 0
          · subst hg10
            rw [f5Add_comm, f5Add_zero_right n dg hdg]
            by_cases hdg0 : dg = 0
            · simp only [hdg0, ite_true]
              grind
            · simp [hdg0]
          · simp [hg10]
        rw [intFinSum_congr (5 ^ n) hite,
            intFinSum_indicator (fun _ => if dg = 0 then 16 * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
              ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) else 0) 0 (5 ^ n) hNpos]
      rw [intFinSum_congr (5 ^ n) hg1_sum, intFinSum_const]
      by_cases hdg0 : dg = 0
      · simp only [hdg0, ite_true]
        grind
      · simp [hdg0]
    have hdh : ∀ dh, dh < 5 ^ n →
        intFinSum (fun dg =>
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) *
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n))) (5 ^ n) =
        256 * ((((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
          ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) *
          (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
          ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int))) := by
      intro dh _
      have hite : ∀ dg, dg < 5 ^ n →
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) *
          (intFinSum (fun h1 => intFinSum (fun g1 =>
            W_spec n (fun _ => 1) h1 g1 * W_spec n (fun _ => 1) (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) =
          if dg = 0 then 256 * ((((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
            ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) *
            (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
            ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int))) else 0 := by
        intro dg hdg
        rw [hr dh dg hdg]
        by_cases hdg0 : dg = 0
        · simp only [hdg0, ite_true]
          grind
        · simp [hdg0]
      rw [intFinSum_congr (5 ^ n) hite,
          intFinSum_indicator (fun _ => 256 * ((((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
            ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) *
            (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) *
            ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)))) 0 (5 ^ n) hNpos]
    rw [intFinSum_congr (5 ^ n) hdh, intFinSum_const]
    grind
  rw [hL2, hU3, hE]
  constructor <;> grind

end Erdos142.M03UniversalSubspaceShiftCoupling
