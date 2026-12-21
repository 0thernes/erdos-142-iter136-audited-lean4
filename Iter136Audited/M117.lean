set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M117 — 2D Popular-Difference, Bipartite 2-Path Cauchy–Schwarz, Ruzsa Triangle Inequality & Sumset–Energy Duality on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_2D_BSG_PopularDiff_SumsetCore.lean`
- **Namespace:** `Erdos142.M03_2D_BSG_Ruzsa`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4 syntax and tactic issues: the `0`-case unfolding in
`intFinSum_swap`, one-line `have ... := by ...; ...` tactic sequencing parses, the
`Int.le_total 1 S` edge split in `int_cs_2d`, un-unfolded base/recursive `f5Add` terms in
`f5Add_zero_right` and `f5Add_assoc`, a duplicated docstring before
`m03_2d_popular_diff_energy_and_card_floor`, missing multiplication-associativity steps
for `omega`, metavariable inference in `intFinSum_congr`/`intFinSum_zero` rewrites, and
an inner `induction n` over a fixed ambient parameter in
`m03_2d_symmetric_diffset_card_floor`. No mathematical defects were found in any of the
34 original theorem statements. All 34 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by 7 supplementary
helper and concrete non-vacuity/sharpness theorems (`intFinSum_eq_zero`, `f5Neg_zero`,
`f5Sub_zero_right`, `intFinSum_f5_neg`, `nonvacuity_m03_2d_popular_diff`,
`nonvacuity_m03_2d_bipartite_twopath_cs`, and `nonvacuity_m03_2d_ruzsa_and_diffset_floor`).

**Exact formal boundary:** This module machine-checks in exact integer and `F_5^n`
base-5 arithmetic:
1. 2D finite sums, 2D integer Cauchy–Schwarz (`int_cs_2d`), and `F_5^n` additive group
   identities and translation/negation invariance;
2. **Main Theorem 1 (`m03_2d_popular_diff_energy_and_card_floor`)**: the exact 2D
   popular-difference energy retention and cardinality floor for `P_τ = {(dh, dg) | τ < r(dh, dg)}`
   under `2 * τ * |S|^2 <= E(S)`;
3. **Main Theorem 2 (`m03_2d_bipartite_twopath_cs_lower`)**: exact 2D bipartite 2-path
   double-counting `∑ codegL = ∑ degR^2` and the Cauchy–Schwarz lower bound
   `|E|^2 <= |R| * ∑ codegL` for any bipartite edge relation supported on `R`;
4. **Main Theorem 3 (`m03_2d_ruzsa_triangle_inequality`)**: the exact 2D Ruzsa triangle
   inequality `|A| * |B - C| <= |A - B| * |A - C|` for arbitrary subsets
   `A, B, C ⊆ F_5^n × F_5^n`; and
5. **Main Theorem 4 (`m03_2d_symmetric_diffset_card_floor`)**: the exact 2D
   Cauchy–Schwarz sumset–energy duality `|S|^4 <= |S - S| * E(S)`.

These formalize foundational Balog–Szemerédi–Gowers and Ruzsa additive-combinatorics
estimates on `F_5^n × F_5^n`; this module does not formalize the full BSG dense-subset
extraction, Freiman–Ruzsa / Sanders quasi-polynomial Bogolyubov–Ruzsa theorems, Gowers
`U^3` inverse theory, or any density bound for 4-AP-free sets.
-/

namespace Erdos142.M03_2D_BSG_Ruzsa

/-! ### Part 1: Finite Sums over `Int`, 2D Cauchy–Schwarz & `F_5^n` Group Arithmetic -/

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

theorem intFinSum_eq_zero {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → f i = 0) :
    intFinSum f k = 0 := by
  calc intFinSum f k
      = intFinSum (fun _ => (0 : Int)) k := intFinSum_congr k h
    _ = 0 := intFinSum_zero k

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
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 :=
        intFinSum_eq_zero M (fun i hi => by
          have hne : i ≠ M := by omega
          simp [hne])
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

theorem f5Neg_zero : ∀ n, f5Neg n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [f5Neg, f5Neg_zero n]

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    unfold f5Neg
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    unfold f5Add
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Sub_zero_right (n x : Nat) (hx : x < 5 ^ n) : f5Sub n x 0 = x := by
  unfold f5Sub
  rw [f5Neg_zero n, f5Add_zero_right n x hx]

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Add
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
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod,
        Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        f5Add_neg_self n (x / 5)]
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Neg_add (n x y : Nat) (hx : x < 5 ^ n) (hy : y < 5 ^ n) :
    f5Neg n (f5Add n x y) = f5Add n (f5Neg n x) (f5Neg n y) := by
  have _ := hx
  have _ := hy
  have h1 : f5Add n (f5Add n x y) (f5Add n (f5Neg n x) (f5Neg n y)) = 0 := by
    rw [f5Add_assoc, ← f5Add_assoc n y (f5Neg n x), f5Add_comm n y (f5Neg n x),
        f5Add_assoc n (f5Neg n x) y (f5Neg n y), f5Add_neg_self,
        f5Add_zero_right n _ (f5Neg_lt n x), f5Add_neg_self]
  have h2 : f5Add n (f5Neg n (f5Add n x y)) (f5Add n (f5Add n x y) (f5Add n (f5Neg n x) (f5Neg n y))) =
      f5Neg n (f5Add n x y) := by
    rw [h1, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n _) _, f5Add_neg_self, f5Add_comm,
      f5Add_zero_right n _ (f5Add_lt n _ _)] at h2
  exact h2.symm

theorem f5Neg_neg (n a : Nat) (ha : a < 5 ^ n) : f5Neg n (f5Neg n a) = a := by
  have h1 : f5Add n (f5Neg n (f5Neg n a)) (f5Add n (f5Neg n a) a) = f5Neg n (f5Neg n a) := by
    rw [f5Add_comm n (f5Neg n a) a, f5Add_neg_self, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n (f5Neg n a)), f5Add_neg_self, f5Add_comm,
      f5Add_zero_right n a ha] at h1
  exact h1.symm

theorem f5Sub_sub_cancel (n a b c : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) (hc : c < 5 ^ n) :
    f5Sub n (f5Sub n a b) (f5Sub n a c) = f5Sub n c b := by
  have _ := hb
  unfold f5Sub
  rw [f5Neg_add n a (f5Neg n c) ha (f5Neg_lt n c), f5Neg_neg n c hc]
  rw [f5Add_assoc, ← f5Add_assoc n (f5Neg n b) (f5Neg n a) c, f5Add_comm n (f5Neg n b) (f5Neg n a),
      f5Add_assoc n (f5Neg n a) (f5Neg n b) c,
      ← f5Add_assoc n a (f5Neg n a), f5Add_neg_self, f5Add_comm n 0,
      f5Add_zero_right n _ (f5Add_lt n _ _), f5Add_comm]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        simp only [f5Add]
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

theorem intFinSum_f5_neg :
    ∀ (n : Nat) (f : Nat → Int), intFinSum (fun x => f (f5Neg n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Neg]
  | q + 1, f => by
    rw [Nat.pow_succ 5 q, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hst : ∀ r, r < 5 → intFinSum (fun k => f (f5Neg (q + 1) (r + 5 * k))) (5 ^ q) =
        intFinSum (fun k => f ((5 - r) % 5 + 5 * k)) (5 ^ q) := by
      intro r hr
      rw [intFinSum_congr (5 ^ q) (fun k _ => by
        unfold f5Neg
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add])]
      exact intFinSum_f5_neg q (fun u => f ((5 - r) % 5 + 5 * u))
    rw [intFinSum_congr 5 hst]
    simp [intFinSum]
    omega

/-! ### Part 2: 2D Indicators, Popular Differences & Main Theorem 1 -/

def ind2D (S : Nat → Nat → Bool) (h g : Nat) : Int := if S h g then 1 else 0

def card2D (n : Nat) (S : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => ind2D S h g) (5 ^ n)) (5 ^ n)

def rDiff2D (n : Nat) (S : Nat → Nat → Bool) (dh dg : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)

def E_add2D_set (n : Nat) (S : Nat → Nat → Bool) : Int :=
  intFinSum (fun dh => intFinSum (fun dg => rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n)

theorem ind2D_nonneg (S : Nat → Nat → Bool) (h g : Nat) : 0 <= ind2D S h g := by
  unfold ind2D; cases S h g <;> simp

theorem ind2D_le_one (S : Nat → Nat → Bool) (h g : Nat) : ind2D S h g <= 1 := by
  unfold ind2D; cases S h g <;> simp

theorem rDiff2D_bounds (n : Nat) (S : Nat → Nat → Bool) (dh dg : Nat) :
    0 <= rDiff2D n S dh dg ∧ rDiff2D n S dh dg <= card2D n S := by
  constructor
  · exact intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ =>
      Int.mul_nonneg (ind2D_nonneg _ _ _) (ind2D_nonneg _ _ _)))
  · unfold rDiff2D card2D
    apply intFinSum_mono (5 ^ n)
    intro h1 _
    apply intFinSum_mono (5 ^ n)
    intro g1 _
    have hnn1 := ind2D_nonneg S h1 g1
    have hle2 := ind2D_le_one S (f5Add n h1 dh) (f5Add n g1 dg)
    have hm := Int.mul_le_mul_of_nonneg_left hle2 hnn1
    grind

theorem sum_rDiff2D_eq_card_sq (n : Nat) (S : Nat → Nat → Bool) :
    intFinSum (fun dh => intFinSum (fun dg => rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) =
      card2D n S * card2D n S := by
  unfold rDiff2D card2D
  have hsw : ∀ dh,
      intFinSum (fun dg => intFinSum (fun h1 => intFinSum (fun g1 =>
        ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun dg =>
        ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro dh
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h1 _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun dh _ => hsw dh), intFinSum_swap]
  have hstep1 : ∀ h1,
      intFinSum (fun dh => intFinSum (fun g1 => intFinSum (fun dg =>
        ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun g1 => ind2D S h1 g1) (5 ^ n) *
        intFinSum (fun h2 => intFinSum (fun g2 => ind2D S h2 g2) (5 ^ n)) (5 ^ n) := by
    intro h1
    rw [intFinSum_swap]
    have hstep2 : ∀ g1,
        intFinSum (fun dh => intFinSum (fun dg =>
          ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) =
        ind2D S h1 g1 *
          intFinSum (fun h2 => intFinSum (fun g2 => ind2D S h2 g2) (5 ^ n)) (5 ^ n) := by
      intro g1
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by
        rw [intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun dg _ => by rw [f5Add_comm n g1 dg]),
            intFinSum_f5_translate (fun g2 => ind2D S (f5Add n h1 dh) g2) n g1]),
        intFinSum_mul_left]
      congr 1
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by rw [f5Add_comm n h1 dh])]
      exact intFinSum_f5_translate (fun h2 => intFinSum (fun g2 => ind2D S h2 g2) (5 ^ n)) n h1
    rw [intFinSum_congr (5 ^ n) (fun g1 _ => hstep2 g1), intFinSum_mul_right]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => hstep1 h1), intFinSum_mul_right]

/-- **MAIN THEOREM 1 (EXACT 2D POPULAR-DIFFERENCE ENERGY & CARDINALITY FLOOR)**:
    Let `P_τ(dh, dg) := decide (τ < rDiff2D n S dh dg)`. If `2 * τ * |S|^2 <= E_add2D_set n S`, then:
      (1) `E_add2D_set n S <= 2 * ∑_{(dh, dg) ∈ P_τ} rDiff2D(dh, dg)^2`, AND
      (2) `E_add2D_set n S <= 2 * |S|^2 * card2D n P_τ`! -/
theorem m03_2d_popular_diff_energy_and_card_floor (n : Nat) (S : Nat → Nat → Bool) (τ : Int)
    (hτ : 2 * τ * (card2D n S * card2D n S) <= E_add2D_set n S) :
    let P : Nat → Nat → Bool := fun dh dg => decide (τ < rDiff2D n S dh dg)
    E_add2D_set n S <= 2 * intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) ∧
    E_add2D_set n S <= 2 * (card2D n S * card2D n S) * card2D n P := by
  intro P
  have hE_nn : 0 <= E_add2D_set n S :=
    intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hsplit : E_add2D_set n S =
      intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) +
      intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) := by
    unfold E_add2D_set
    rw [← intFinSum_add]
    apply intFinSum_congr (5 ^ n)
    intro dh _
    rw [← intFinSum_add]
    apply intFinSum_congr (5 ^ n)
    intro dg _
    cases P dh dg <;> simp
  have hpart1 : E_add2D_set n S <=
      2 * intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) := by
    by_cases hτ_nn : 0 <= τ
    · have hlo : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) <=
                 τ * (card2D n S * card2D n S) := by
        rw [← sum_rDiff2D_eq_card_sq n S, ← intFinSum_mul_left]
        apply intFinSum_mono (5 ^ n)
        intro dh _
        rw [← intFinSum_mul_left]
        apply intFinSum_mono (5 ^ n)
        intro dg _
        have hnn := (rDiff2D_bounds n S dh dg).1
        dsimp only [P]
        by_cases hlt : τ < rDiff2D n S dh dg
        · simp only [decide_eq_true hlt, ite_true]
          exact Int.mul_nonneg hτ_nn hnn
        · simp only [decide_eq_false hlt]
          have hle : rDiff2D n S dh dg <= τ := by omega
          exact Int.mul_le_mul_of_nonneg_right hle hnn
      have hmul_assoc : 2 * τ * (card2D n S * card2D n S) = 2 * (τ * (card2D n S * card2D n S)) := by
        exact Int.mul_assoc 2 τ (card2D n S * card2D n S)
      omega
    · have hlo0 : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) = 0 :=
        intFinSum_eq_zero (5 ^ n) (fun dh _ =>
          intFinSum_eq_zero (5 ^ n) (fun dg _ => by
            have hnn := (rDiff2D_bounds n S dh dg).1
            have hlt : τ < rDiff2D n S dh dg := by omega
            dsimp only [P]
            simp [decide_eq_true hlt]))
      omega
  refine ⟨hpart1, ?_⟩
  have hS_ub : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) <=
               (card2D n S * card2D n S) * card2D n P := by
    unfold card2D ind2D
    rw [← intFinSum_mul_left]
    apply intFinSum_mono (5 ^ n)
    intro dh _
    rw [← intFinSum_mul_left]
    apply intFinSum_mono (5 ^ n)
    intro dg _
    have hb := rDiff2D_bounds n S dh dg
    cases P dh dg
    · simp
    · simp only [ite_true, Int.mul_one]
      exact Int.mul_le_mul hb.2 hb.2 hb.1 (Int.le_trans hb.1 hb.2)
  have hmul_assoc2 : 2 * (card2D n S * card2D n S) * card2D n P =
      2 * ((card2D n S * card2D n S) * card2D n P) :=
    Int.mul_assoc 2 (card2D n S * card2D n S) (card2D n P)
  omega

/-! ### Part 3: Main Theorem 2 — 2D Bipartite Neighborhood-Pair & 2-Path Cauchy–Schwarz Lower Bound -/

def degR (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (z1 z2 : Nat) : Int :=
  intFinSum (fun u1 => intFinSum (fun u2 => if E u1 u2 z1 z2 then 1 else 0) (5 ^ n)) (5 ^ n)

def codegL (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (u1 u2 v1 v2 : Nat) : Int :=
  intFinSum (fun z1 => intFinSum (fun z2 => if E u1 u2 z1 z2 && E v1 v2 z1 z2 then 1 else 0) (5 ^ n)) (5 ^ n)

/-- **MAIN THEOREM 2 (EXACT 2D BIPARTITE 2-PATH DOUBLE-COUNTING & CAUCHY–SCHWARZ LOWER BOUND)**:
    For ANY bipartite edge relation `E` supported on right-side subset `R : Nat → Nat → Bool`:
      (1) `∑_{u, v} codegL(u, v) = ∑_{z} degR(z)^2` (exact 2-path double-counting!), AND
      (2) `(|E|)^2 <= |R| * ∑_{u, v} codegL(u, v)`! -/
theorem m03_2d_bipartite_twopath_cs_lower (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (R : Nat → Nat → Bool)
    (hR_supp : ∀ u1 u2 z1 z2, u1 < 5 ^ n → u2 < 5 ^ n → z1 < 5 ^ n → z2 < 5 ^ n → E u1 u2 z1 z2 = true → R z1 z2 = true) :
    let sumCodeg := intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => codegL n E u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)
    let sumDeg := intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2) (5 ^ n)) (5 ^ n)
    sumCodeg = intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) ∧
    sumDeg * sumDeg <= card2D n R * sumCodeg := by
  intro sumCodeg sumDeg
  have hdc : sumCodeg = intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) := by
    have hsq : ∀ z1 z2, degR n E z1 z2 * degR n E z1 z2 =
        intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 =>
          if E u1 u2 z1 z2 && E v1 v2 z1 z2 then (1 : Int) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro z1 z2
      unfold degR
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (5 ^ n)
      intro u1 _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (5 ^ n)
      intro u2 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro v1 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro v2 _
      cases E u1 u2 z1 z2 <;> cases E v1 v2 z1 z2 <;> simp
    rw [intFinSum_congr (5 ^ n) (fun z1 _ => intFinSum_congr (5 ^ n) (fun z2 _ => hsq z1 z2))]
    have hsw4 : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
        intFinSum (fun z => intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => F z u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => intFinSum (fun z => F z u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro F
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro u1 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro u2 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro v1 _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun z1 _ => hsw4 _), hsw4]
    rfl
  refine ⟨hdc, ?_⟩
  rw [hdc]
  have hdeg_supp : ∀ z1 z2, z1 < 5 ^ n → z2 < 5 ^ n → degR n E z1 z2 = ind2D R z1 z2 * degR n E z1 z2 := by
    intro z1 z2 hz1 hz2
    unfold ind2D
    cases hR : R z1 z2
    · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
      unfold degR
      exact intFinSum_eq_zero (5 ^ n) (fun u1 hu1 =>
        intFinSum_eq_zero (5 ^ n) (fun u2 hu2 => by
          cases hE : E u1 u2 z1 z2
          · simp
          · exfalso
            have hRt := hR_supp u1 u2 z1 z2 hu1 hu2 hz1 hz2 hE
            rw [hR] at hRt
            cases hRt))
    · simp
  have hcs := int_cs_2d (ind2D R) (degR n E) (5 ^ n) (5 ^ n)
  have hL : intFinSum (fun z1 => intFinSum (fun z2 => ind2D R z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) = sumDeg :=
    intFinSum_congr (5 ^ n) (fun z1 hz1 => intFinSum_congr (5 ^ n) (fun z2 hz2 => (hdeg_supp z1 z2 hz1 hz2).symm))
  have hR_sq : intFinSum (fun z1 => intFinSum (fun z2 => ind2D R z1 z2 * ind2D R z1 z2) (5 ^ n)) (5 ^ n) = card2D n R :=
    intFinSum_congr (5 ^ n) (fun z1 _ => intFinSum_congr (5 ^ n) (fun z2 _ => by unfold ind2D; cases R z1 z2 <;> simp))
  rw [hL, hR_sq] at hcs
  exact hcs

/-! ### Part 4: Main Theorems 3 & 4 — Exact 2D Ruzsa Triangle Inequality & Sumset–Energy Duality -/

def diffSet2D (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (List.range (5 ^ n)).any (fun a1 => (List.range (5 ^ n)).any (fun a2 =>
    A a1 a2 && B (f5Sub n a1 x) (f5Sub n a2 y)))

theorem diffSet2D_mem_of (n : Nat) (A B : Nat → Nat → Bool) (a1 a2 b1 b2 : Nat)
    (ha1 : a1 < 5 ^ n) (ha2 : a2 < 5 ^ n) (hb1 : b1 < 5 ^ n) (hb2 : b2 < 5 ^ n)
    (hA : A a1 a2 = true) (hB : B b1 b2 = true) :
    diffSet2D n A B (f5Sub n a1 b1) (f5Sub n a2 b2) = true := by
  unfold diffSet2D
  rw [List.any_eq_true]
  refine ⟨a1, List.mem_range.mpr ha1, ?_⟩
  rw [List.any_eq_true]
  refine ⟨a2, List.mem_range.mpr ha2, ?_⟩
  have he1 : f5Sub n a1 (f5Sub n a1 b1) = b1 := by
    have h0 := f5Sub_sub_cancel n a1 0 b1 ha1 (Nat.pow_pos (by omega)) hb1
    rw [f5Sub_zero_right n a1 ha1, f5Sub_zero_right n b1 hb1] at h0
    exact h0
  have he2 : f5Sub n a2 (f5Sub n a2 b2) = b2 := by
    have h0 := f5Sub_sub_cancel n a2 0 b2 ha2 (Nat.pow_pos (by omega)) hb2
    rw [f5Sub_zero_right n a2 ha2, f5Sub_zero_right n b2 hb2] at h0
    exact h0
  rw [he1, he2, hA, hB]
  rfl

theorem diffSet2D_exists (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat)
    (hx : x < 5 ^ n) (hy : y < 5 ^ n) (h : diffSet2D n A B x y = true) :
    ∃ a1 a2 b1 b2, a1 < 5 ^ n ∧ a2 < 5 ^ n ∧ b1 < 5 ^ n ∧ b2 < 5 ^ n ∧
      A a1 a2 = true ∧ B b1 b2 = true ∧ f5Sub n a1 b1 = x ∧ f5Sub n a2 b2 = y := by
  unfold diffSet2D at h
  rw [List.any_eq_true] at h
  match h with
  | ⟨a1, ha1m, h2⟩ =>
    rw [List.any_eq_true] at h2
    match h2 with
    | ⟨a2, ha2m, hab⟩ =>
      simp only [Bool.and_eq_true] at hab
      have ha1 := List.mem_range.mp ha1m
      have ha2 := List.mem_range.mp ha2m
      refine ⟨a1, a2, f5Sub n a1 x, f5Sub n a2 y, ha1, ha2, f5Add_lt n _ _, f5Add_lt n _ _, hab.1, hab.2, ?_, ?_⟩
      · have h0 := f5Sub_sub_cancel n a1 0 x ha1 (Nat.pow_pos (by omega)) hx
        rw [f5Sub_zero_right n a1 ha1, f5Sub_zero_right n x hx] at h0
        exact h0
      · have h0 := f5Sub_sub_cancel n a2 0 y ha2 (Nat.pow_pos (by omega)) hy
        rw [f5Sub_zero_right n a2 ha2, f5Sub_zero_right n y hy] at h0
        exact h0

/-- **MAIN THEOREM 3 (EXACT 2D RUZSA TRIANGLE INEQUALITY ON `F_5^n × F_5^n` — ZERO MATHLIB!)**:
    For ANY three finite subsets `A, B, C ⊆ F_5^n × F_5^n`:
      **`card2D n A * card2D n (diffSet2D n B C) <= card2D n (diffSet2D n A B) * card2D n (diffSet2D n A C)`**! -/
theorem m03_2d_ruzsa_triangle_inequality (n : Nat) (A B C : Nat → Nat → Bool) :
    card2D n A * card2D n (diffSet2D n B C) <=
    card2D n (diffSet2D n A B) * card2D n (diffSet2D n A C) := by
  let pickB1 : Nat → Nat → Nat := fun x y =>
    if h : x < 5 ^ n ∧ y < 5 ^ n ∧ diffSet2D n B C x y = true then
      Classical.choose (diffSet2D_exists n B C x y h.1 h.2.1 h.2.2) else 0
  let pickB2 : Nat → Nat → Nat := fun x y =>
    if h : x < 5 ^ n ∧ y < 5 ^ n ∧ diffSet2D n B C x y = true then
      Classical.choose (Classical.choose_spec (diffSet2D_exists n B C x y h.1 h.2.1 h.2.2)) else 0
  let pickC1 : Nat → Nat → Nat := fun x y =>
    if h : x < 5 ^ n ∧ y < 5 ^ n ∧ diffSet2D n B C x y = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (diffSet2D_exists n B C x y h.1 h.2.1 h.2.2))) else 0
  let pickC2 : Nat → Nat → Nat := fun x y =>
    if h : x < 5 ^ n ∧ y < 5 ^ n ∧ diffSet2D n B C x y = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (diffSet2D_exists n B C x y h.1 h.2.1 h.2.2)))) else 0
  have hpick : ∀ x y, x < 5 ^ n → y < 5 ^ n → diffSet2D n B C x y = true →
      pickB1 x y < 5 ^ n ∧ pickB2 x y < 5 ^ n ∧ pickC1 x y < 5 ^ n ∧ pickC2 x y < 5 ^ n ∧
      B (pickB1 x y) (pickB2 x y) = true ∧ C (pickC1 x y) (pickC2 x y) = true ∧
      f5Sub n (pickB1 x y) (pickC1 x y) = x ∧ f5Sub n (pickB2 x y) (pickC2 x y) = y := by
    intro x y hx hy hbc
    have hcond : x < 5 ^ n ∧ y < 5 ^ n ∧ diffSet2D n B C x y = true := ⟨hx, hy, hbc⟩
    dsimp only [pickB1, pickB2, pickC1, pickC2]
    simp only [hcond]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (diffSet2D_exists n B C x y hx hy hbc))))
  let preImg : Nat → Nat → Nat → Nat → Int := fun u1 u2 v1 v2 =>
    intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y =>
      if A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
         f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
         f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2
      then 1 else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)
  have hL_eq : card2D n A * card2D n (diffSet2D n B C) =
      intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => preImg u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    have hsw : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
        intFinSum (fun u => intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y => F u a1 a2 x y) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y => intFinSum (fun u => F u a1 a2 x y) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro F
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro a1 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro a2 _
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro x _
      rw [intFinSum_swap]
    dsimp only [preImg]
    rw [intFinSum_congr (5 ^ n) (fun u1 _ => intFinSum_congr (5 ^ n) (fun u2 _ => intFinSum_congr (5 ^ n) (fun v1 _ => hsw _)))]
    rw [intFinSum_congr (5 ^ n) (fun u1 _ => intFinSum_congr (5 ^ n) (fun u2 _ => hsw _))]
    rw [intFinSum_congr (5 ^ n) (fun u1 _ => hsw _), hsw]
    have hcol : ∀ a1 a2 x y, a1 < 5 ^ n → a2 < 5 ^ n → x < 5 ^ n → y < 5 ^ n →
        intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 =>
          if A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
             f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
             f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2
          then (1 : Int) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        ind2D A a1 a2 * ind2D (diffSet2D n B C) x y := by
      intro a1 a2 x y _ _ _ _
      by_cases hAB : A a1 a2 = true ∧ diffSet2D n B C x y = true
      · have h4 : ∀ u1 u2 v1,
            intFinSum (fun v2 => if A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
              f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
              f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2 then (1 : Int) else 0) (5 ^ n) =
            if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1 then 1 else 0 := by
          intro u1 u2 v1
          by_cases hc : f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1
          · calc intFinSum (fun v2 => if A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
                  f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
                  f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2 then (1 : Int) else 0) (5 ^ n)
                = intFinSum (fun v2 => if v2 = f5Sub n a2 (pickC2 x y) then (1 : Int) else 0) (5 ^ n) :=
                    intFinSum_congr (5 ^ n) (fun v2 _ => by
                      by_cases hv : v2 = f5Sub n a2 (pickC2 x y) <;>
                        simp [hAB.1, hAB.2, hc.1, hc.2.1, hc.2.2, hv, eq_comm])
              _ = 1 := intFinSum_indicator (fun _ => 1) (f5Sub n a2 (pickC2 x y)) (5 ^ n) (f5Add_lt n _ _)
              _ = if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1 then 1 else 0 := by
                    simp [hc]
          · rw [intFinSum_eq_zero (5 ^ n) (fun v2 _ => by
              have hneg : ¬(A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
                  f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
                  f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2) :=
                fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
              simp [hneg])]
            simp [hc]
        rw [intFinSum_congr (5 ^ n) (fun u1 _ => intFinSum_congr (5 ^ n) (fun u2 _ => intFinSum_congr (5 ^ n) (fun v1 _ => h4 u1 u2 v1)))]
        have h3 : ∀ u1 u2,
            intFinSum (fun v1 => if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1 then (1 : Int) else 0) (5 ^ n) =
            if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 then 1 else 0 := by
          intro u1 u2
          by_cases hc : f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2
          · calc intFinSum (fun v1 => if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1 then (1 : Int) else 0) (5 ^ n)
                = intFinSum (fun v1 => if v1 = f5Sub n a1 (pickC1 x y) then (1 : Int) else 0) (5 ^ n) :=
                    intFinSum_congr (5 ^ n) (fun v1 _ => by
                      by_cases hv : v1 = f5Sub n a1 (pickC1 x y) <;> simp [hc.1, hc.2, hv, eq_comm])
              _ = 1 := intFinSum_indicator (fun _ => 1) (f5Sub n a1 (pickC1 x y)) (5 ^ n) (f5Add_lt n _ _)
              _ = if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 then 1 else 0 := by
                    simp [hc]
          · rw [intFinSum_eq_zero (5 ^ n) (fun v1 _ => by
              have hneg : ¬(f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧ f5Sub n a1 (pickC1 x y) = v1) :=
                fun h => hc ⟨h.1, h.2.1⟩
              simp [hneg])]
            simp [hc]
        rw [intFinSum_congr (5 ^ n) (fun u1 _ => intFinSum_congr (5 ^ n) (fun u2 _ => h3 u1 u2))]
        have h2 : ∀ u1,
            intFinSum (fun u2 => if f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 then (1 : Int) else 0) (5 ^ n) =
            if u1 = f5Sub n a1 (pickB1 x y) then 1 else 0 := by
          intro u1
          by_cases hc : u1 = f5Sub n a1 (pickB1 x y)
          · subst hc
            calc intFinSum (fun u2 => if f5Sub n a1 (pickB1 x y) = f5Sub n a1 (pickB1 x y) ∧ f5Sub n a2 (pickB2 x y) = u2 then (1 : Int) else 0) (5 ^ n)
                = intFinSum (fun u2 => if u2 = f5Sub n a2 (pickB2 x y) then (1 : Int) else 0) (5 ^ n) :=
                    intFinSum_congr (5 ^ n) (fun u2 _ => by
                      by_cases hu : u2 = f5Sub n a2 (pickB2 x y) <;> simp [hu, eq_comm])
              _ = 1 := intFinSum_indicator (fun _ => 1) (f5Sub n a2 (pickB2 x y)) (5 ^ n) (f5Add_lt n _ _)
              _ = if f5Sub n a1 (pickB1 x y) = f5Sub n a1 (pickB1 x y) then 1 else 0 := by simp
          · rw [intFinSum_eq_zero (5 ^ n) (fun u2 _ => by
              have hne : f5Sub n a1 (pickB1 x y) ≠ u1 := Ne.symm hc
              simp [hne])]
            simp [hc]
        rw [intFinSum_congr (5 ^ n) (fun u1 _ => h2 u1),
            intFinSum_indicator (fun _ => (1 : Int)) (f5Sub n a1 (pickB1 x y)) (5 ^ n) (f5Add_lt n _ _)]
        unfold ind2D
        simp [hAB.1, hAB.2]
      · rw [intFinSum_eq_zero (5 ^ n) (fun u1 _ =>
          intFinSum_eq_zero (5 ^ n) (fun u2 _ =>
            intFinSum_eq_zero (5 ^ n) (fun v1 _ =>
              intFinSum_eq_zero (5 ^ n) (fun v2 _ => by
                have hneg : ¬(A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
                    f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
                    f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2) :=
                  fun h => hAB ⟨h.1, h.2.1⟩
                simp [hneg]))))]
        unfold ind2D
        cases hA : A a1 a2 <;> cases hBC : diffSet2D n B C x y
        · simp
        · simp
        · simp
        · exact absurd ⟨hA, hBC⟩ hAB
    rw [intFinSum_congr (5 ^ n) (fun a1 ha1 => intFinSum_congr (5 ^ n) (fun a2 ha2 =>
        intFinSum_congr (5 ^ n) (fun x hx => intFinSum_congr (5 ^ n) (fun y hy => hcol a1 a2 x y ha1 ha2 hx hy))))]
    symm
    rw [intFinSum_congr (5 ^ n) (fun a1 _ => by
      rw [intFinSum_congr (5 ^ n) (fun a2 _ => by
        rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left (ind2D A a1 a2) _ (5 ^ n)), intFinSum_mul_left]),
        intFinSum_mul_right]), intFinSum_mul_right]
    rfl
  have hpt : ∀ u1 u2 v1 v2, u1 < 5 ^ n → u2 < 5 ^ n → v1 < 5 ^ n → v2 < 5 ^ n →
      preImg u1 u2 v1 v2 <= ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2 := by
    intro u1 u2 v1 v2 _ _ _ _
    let x0 := f5Sub n v1 u1
    let y0 := f5Sub n v2 u2
    let a10 := f5Add n u1 (pickB1 x0 y0)
    let a20 := f5Add n u2 (pickB2 x0 y0)
    have huniq : ∀ a1 a2 x y, a1 < 5 ^ n → a2 < 5 ^ n → x < 5 ^ n → y < 5 ^ n →
        (A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
         f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
         f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2) →
        x = x0 ∧ y = y0 ∧ a1 = a10 ∧ a2 = a20 ∧ diffSet2D n A B u1 u2 = true ∧ diffSet2D n A C v1 v2 = true := by
      intro a1 a2 x y ha1 ha2 hx hy hc
      have hp := hpick x y hx hy hc.2.1
      have hx0 : x = x0 := by
        dsimp only [x0]
        rw [← hc.2.2.2.2.1, ← hc.2.2.1, f5Sub_sub_cancel n a1 (pickC1 x y) (pickB1 x y) ha1 hp.2.2.1 hp.1]
        exact hp.2.2.2.2.2.2.1.symm
      have hy0 : y = y0 := by
        dsimp only [y0]
        rw [← hc.2.2.2.2.2, ← hc.2.2.2.1, f5Sub_sub_cancel n a2 (pickC2 x y) (pickB2 x y) ha2 hp.2.2.2.1 hp.2.1]
        exact hp.2.2.2.2.2.2.2.symm
      have ha10 : a1 = a10 := by
        dsimp only [a10]
        rw [← hx0, ← hy0, ← hc.2.2.1, f5Sub_add_cancel n a1 (pickB1 x y) ha1]
      have ha20 : a2 = a20 := by
        dsimp only [a20]
        rw [← hx0, ← hy0, ← hc.2.2.2.1, f5Sub_add_cancel n a2 (pickB2 x y) ha2]
      have hab : diffSet2D n A B u1 u2 = true := by
        rw [← hc.2.2.1, ← hc.2.2.2.1]
        exact diffSet2D_mem_of n A B a1 a2 (pickB1 x y) (pickB2 x y) ha1 ha2 hp.1 hp.2.1 hc.1 hp.2.2.2.2.1
      have hac : diffSet2D n A C v1 v2 = true := by
        rw [← hc.2.2.2.2.1, ← hc.2.2.2.2.2]
        exact diffSet2D_mem_of n A C a1 a2 (pickC1 x y) (pickC2 x y) ha1 ha2 hp.2.2.1 hp.2.2.2.1 hc.1 hp.2.2.2.2.2.1
      exact ⟨hx0, hy0, ha10, ha20, hab, hac⟩
    dsimp only [preImg]
    have hbound : intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y =>
          if A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
             f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
             f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2
          then (1 : Int) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) <=
        intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y =>
          if a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0 then ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2 else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      apply intFinSum_mono (5 ^ n); intro a1 ha1
      apply intFinSum_mono (5 ^ n); intro a2 ha2
      apply intFinSum_mono (5 ^ n); intro x hx
      apply intFinSum_mono (5 ^ n); intro y hy
      by_cases hc : A a1 a2 = true ∧ diffSet2D n B C x y = true ∧
          f5Sub n a1 (pickB1 x y) = u1 ∧ f5Sub n a2 (pickB2 x y) = u2 ∧
          f5Sub n a1 (pickC1 x y) = v1 ∧ f5Sub n a2 (pickC2 x y) = v2
      · have hu := huniq a1 a2 x y ha1 ha2 hx hy hc
        have h4 : a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0 := ⟨hu.2.2.1, hu.2.2.2.1, hu.1, hu.2.1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true h4)]
        unfold ind2D
        rw [hu.2.2.2.2.1, hu.2.2.2.2.2]
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        by_cases h4 : a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
          exact Int.mul_nonneg (ind2D_nonneg _ _ _) (ind2D_nonneg _ _ _)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
          exact Int.le_refl 0
    have hcol4 : intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun x => intFinSum (fun y =>
          if a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0 then ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2 else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2 := by
      let W := ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2
      have c1 : ∀ a1 a2 x,
          intFinSum (fun y => if a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0 then W else 0) (5 ^ n) =
          if a1 = a10 ∧ a2 = a20 ∧ x = x0 then W else 0 := by
        intro a1 a2 x
        by_cases h : a1 = a10 ∧ a2 = a20 ∧ x = x0
        · calc intFinSum (fun y => if a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0 then W else 0) (5 ^ n)
              = intFinSum (fun y => if y = y0 then W else 0) (5 ^ n) :=
                  intFinSum_congr (5 ^ n) (fun y _ => by simp [h.1, h.2.1, h.2.2])
            _ = W := intFinSum_indicator (fun _ => W) y0 (5 ^ n) (f5Add_lt n _ _)
            _ = if a1 = a10 ∧ a2 = a20 ∧ x = x0 then W else 0 := by simp [h]
        · rw [intFinSum_eq_zero (5 ^ n) (fun y _ => by
            have hneg : ¬(a1 = a10 ∧ a2 = a20 ∧ x = x0 ∧ y = y0) := fun hk => h ⟨hk.1, hk.2.1, hk.2.2.1⟩
            simp [hneg])]
          simp [h]
      rw [intFinSum_congr (5 ^ n) (fun a1 _ => intFinSum_congr (5 ^ n) (fun a2 _ => intFinSum_congr (5 ^ n) (fun x _ => c1 a1 a2 x)))]
      have c2 : ∀ a1 a2,
          intFinSum (fun x => if a1 = a10 ∧ a2 = a20 ∧ x = x0 then W else 0) (5 ^ n) =
          if a1 = a10 ∧ a2 = a20 then W else 0 := by
        intro a1 a2
        by_cases h : a1 = a10 ∧ a2 = a20
        · calc intFinSum (fun x => if a1 = a10 ∧ a2 = a20 ∧ x = x0 then W else 0) (5 ^ n)
              = intFinSum (fun x => if x = x0 then W else 0) (5 ^ n) :=
                  intFinSum_congr (5 ^ n) (fun x _ => by simp [h.1, h.2])
            _ = W := intFinSum_indicator (fun _ => W) x0 (5 ^ n) (f5Add_lt n _ _)
            _ = if a1 = a10 ∧ a2 = a20 then W else 0 := by simp [h]
        · rw [intFinSum_eq_zero (5 ^ n) (fun x _ => by
            have hneg : ¬(a1 = a10 ∧ a2 = a20 ∧ x = x0) := fun hk => h ⟨hk.1, hk.2.1⟩
            simp [hneg])]
          simp [h]
      rw [intFinSum_congr (5 ^ n) (fun a1 _ => intFinSum_congr (5 ^ n) (fun a2 _ => c2 a1 a2))]
      have c3 : ∀ a1,
          intFinSum (fun a2 => if a1 = a10 ∧ a2 = a20 then W else 0) (5 ^ n) =
          if a1 = a10 then W else 0 := by
        intro a1
        by_cases h : a1 = a10
        · calc intFinSum (fun a2 => if a1 = a10 ∧ a2 = a20 then W else 0) (5 ^ n)
              = intFinSum (fun a2 => if a2 = a20 then W else 0) (5 ^ n) :=
                  intFinSum_congr (5 ^ n) (fun a2 _ => by simp [h])
            _ = W := intFinSum_indicator (fun _ => W) a20 (5 ^ n) (f5Add_lt n _ _)
            _ = if a1 = a10 then W else 0 := by simp [h]
        · rw [intFinSum_eq_zero (5 ^ n) (fun a2 _ => by simp [h])]
          simp [h]
      rw [intFinSum_congr (5 ^ n) (fun a1 _ => c3 a1),
          intFinSum_indicator (fun _ => W) a10 (5 ^ n) (f5Add_lt n _ _)]
    rw [hcol4] at hbound
    exact hbound
  rw [hL_eq]
  have hsum := intFinSum_mono (5 ^ n) (fun u1 hu1 => intFinSum_mono (5 ^ n) (fun u2 hu2 =>
      intFinSum_mono (5 ^ n) (fun v1 hv1 => intFinSum_mono (5 ^ n) (fun v2 hv2 => hpt u1 u2 v1 v2 hu1 hu2 hv1 hv2))))
  have hR_eq : intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 =>
        ind2D (diffSet2D n A B) u1 u2 * ind2D (diffSet2D n A C) v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      card2D n (diffSet2D n A B) * card2D n (diffSet2D n A C) := by
    unfold card2D
    rw [intFinSum_congr (5 ^ n) (fun u1 _ => by
      rw [intFinSum_congr (5 ^ n) (fun u2 _ => by
        rw [intFinSum_congr (5 ^ n) (fun v1 _ => intFinSum_mul_left (ind2D (diffSet2D n A B) u1 u2) _ (5 ^ n)), intFinSum_mul_left]),
        intFinSum_mul_right]), intFinSum_mul_right]
  rw [hR_eq] at hsum
  exact hsum

/-- **MAIN THEOREM 4 (EXACT 2D CAUCHY–SCHWARZ SUMSET–ENERGY DUALITY)**:
    **`(card2D n S)^4 <= card2D n (diffSet2D n S S) * E_add2D_set n S`**! -/
theorem m03_2d_symmetric_diffset_card_floor (n : Nat) (S : Nat → Nat → Bool) :
    (card2D n S * card2D n S) * (card2D n S * card2D n S) <=
    card2D n (diffSet2D n S S) * E_add2D_set n S := by
  have hsupp : ∀ dh dg, dh < 5 ^ n → dg < 5 ^ n →
      rDiff2D n S dh dg = ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg) * rDiff2D n S dh dg := by
    intro dh dg hdh hdg
    unfold ind2D
    cases hD : diffSet2D n S S (f5Neg n dh) (f5Neg n dg)
    · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
      unfold rDiff2D
      exact intFinSum_eq_zero (5 ^ n) (fun h1 hh1 =>
        intFinSum_eq_zero (5 ^ n) (fun g1 hg1 => by
          cases hS1 : S h1 g1
          · simp [ind2D, hS1]
          · cases hS2 : S (f5Add n h1 dh) (f5Add n g1 dg)
            · simp [ind2D, hS2]
            · exfalso
              have hm := diffSet2D_mem_of n S S h1 g1 (f5Add n h1 dh) (f5Add n g1 dg)
                hh1 hg1 (f5Add_lt n h1 dh) (f5Add_lt n g1 dg) hS1 hS2
              have he1 : f5Sub n h1 (f5Add n h1 dh) = f5Neg n dh := by
                unfold f5Sub
                rw [f5Neg_add n h1 dh hh1 hdh, ← f5Add_assoc, f5Add_neg_self, f5Add_comm,
                    f5Add_zero_right n _ (f5Neg_lt n dh)]
              have he2 : f5Sub n g1 (f5Add n g1 dg) = f5Neg n dg := by
                unfold f5Sub
                rw [f5Neg_add n g1 dg hg1 hdg, ← f5Add_assoc, f5Add_neg_self, f5Add_comm,
                    f5Add_zero_right n _ (f5Neg_lt n dg)]
              rw [he1, he2, hD] at hm
              cases hm))
    · simp
  have hcs := int_cs_2d (fun dh dg => ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg)) (rDiff2D n S) (5 ^ n) (5 ^ n)
  have hL : intFinSum (fun dh => intFinSum (fun dg => ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg) * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) =
            card2D n S * card2D n S := by
    rw [intFinSum_congr (5 ^ n) (fun dh hdh => intFinSum_congr (5 ^ n) (fun dg hdg => (hsupp dh dg hdh hdg).symm)),
        sum_rDiff2D_eq_card_sq n S]
  have hD_sq : intFinSum (fun dh => intFinSum (fun dg => ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg) * ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg)) (5 ^ n)) (5 ^ n) =
               card2D n (diffSet2D n S S) := by
    calc intFinSum (fun dh => intFinSum (fun dg => ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg) * ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg)) (5 ^ n)) (5 ^ n)
        = intFinSum (fun dh => intFinSum (fun dg => ind2D (diffSet2D n S S) (f5Neg n dh) (f5Neg n dg)) (5 ^ n)) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_congr (5 ^ n) (fun dg _ => by
              unfold ind2D; cases diffSet2D n S S (f5Neg n dh) (f5Neg n dg) <;> simp))
      _ = intFinSum (fun dh => intFinSum (fun u => ind2D (diffSet2D n S S) (f5Neg n dh) u) (5 ^ n)) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_f5_neg n (fun u => ind2D (diffSet2D n S S) (f5Neg n dh) u))
      _ = card2D n (diffSet2D n S S) :=
            intFinSum_f5_neg n (fun v => intFinSum (fun u => ind2D (diffSet2D n S S) v u) (5 ^ n))
  rw [hL, hD_sq] at hcs
  exact hcs

/-! ### Part 5: Concrete Non-Vacuity & Sharpness Witnesses on `F_5 × F_5` -/

/-- Concrete non-vacuity of Main Theorem 1 on `F_5 × F_5` (`n = 1`): for the 5-point line
    `S = {(h, 0) | h ∈ F_5}` and strictly positive threshold `τ = 2`, we have `|S| = 5`,
    `E(S) = 125`, and `2 * τ * |S|^2 = 100 <= 125`, satisfying all hypotheses of
    `m03_2d_popular_diff_energy_and_card_floor`. -/
theorem nonvacuity_m03_2d_popular_diff :
    let S : Nat → Nat → Bool := fun _ g => g == 0
    let τ : Int := 2
    card2D 1 S = 5 ∧ E_add2D_set 1 S = 125 ∧
    2 * τ * (card2D 1 S * card2D 1 S) <= E_add2D_set 1 S ∧
    (let P : Nat → Nat → Bool := fun dh dg => decide (τ < rDiff2D 1 S dh dg)
     E_add2D_set 1 S <= 2 * intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D 1 S dh dg * rDiff2D 1 S dh dg else 0) (5 ^ 1)) (5 ^ 1) ∧
     E_add2D_set 1 S <= 2 * (card2D 1 S * card2D 1 S) * card2D 1 P) := by
  intro S τ
  have hcard : card2D 1 S = 5 := by decide
  have hE : E_add2D_set 1 S = 125 := by decide
  have hτ : 2 * τ * (card2D 1 S * card2D 1 S) <= E_add2D_set 1 S := by
    rw [hcard, hE]; omega
  exact ⟨hcard, hE, hτ, m03_2d_popular_diff_energy_and_card_floor 1 S τ hτ⟩

/-- Concrete non-vacuity and sharpness of Main Theorem 2 on `F_5 × F_5` (`n = 1`):
    for the proper nonempty right-side support `R = {(z1, 0)}` (`|R| = 5`) and the
    25-edge bipartite graph `E((u1, u2), (z1, z2)) := (u2 == 0) && (z2 == 0)`, the
    support hypothesis `hR_supp` holds and Cauchy–Schwarz is tight (`25^2 = 5 * 125`). -/
theorem nonvacuity_m03_2d_bipartite_twopath_cs :
    let R : Nat → Nat → Bool := fun _ z2 => z2 == 0
    let E : Nat → Nat → Nat → Nat → Bool := fun _ u2 _ z2 => (u2 == 0) && (z2 == 0)
    (∀ u1 u2 z1 z2, u1 < 5 ^ 1 → u2 < 5 ^ 1 → z1 < 5 ^ 1 → z2 < 5 ^ 1 → E u1 u2 z1 z2 = true → R z1 z2 = true) ∧
    card2D 1 R = 5 ∧
    (let sumCodeg := intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => codegL 1 E u1 u2 v1 v2) (5 ^ 1)) (5 ^ 1)) (5 ^ 1)) (5 ^ 1)
     let sumDeg := intFinSum (fun z1 => intFinSum (fun z2 => degR 1 E z1 z2) (5 ^ 1)) (5 ^ 1)
     sumDeg = 25 ∧ sumCodeg = 125 ∧
     sumCodeg = intFinSum (fun z1 => intFinSum (fun z2 => degR 1 E z1 z2 * degR 1 E z1 z2) (5 ^ 1)) (5 ^ 1) ∧
     sumDeg * sumDeg <= card2D 1 R * sumCodeg) := by
  intro R E
  have hR_supp : ∀ u1 u2 z1 z2, u1 < 5 ^ 1 → u2 < 5 ^ 1 → z1 < 5 ^ 1 → z2 < 5 ^ 1 →
      E u1 u2 z1 z2 = true → R z1 z2 = true := by
    intro _ u2 _ z2 _ _ _ _ hE
    dsimp only [E] at hE
    dsimp only [R]
    exact (Bool.and_eq_true _ _ |>.mp hE).2
  have hcard : card2D 1 R = 5 := by decide
  have hmain := m03_2d_bipartite_twopath_cs_lower 1 E R hR_supp
  have hdeg : intFinSum (fun z1 => intFinSum (fun z2 => degR 1 E z1 z2) (5 ^ 1)) (5 ^ 1) = 25 := by decide
  have hcodeg : intFinSum (fun z1 => intFinSum (fun z2 => degR 1 E z1 z2 * degR 1 E z1 z2) (5 ^ 1)) (5 ^ 1) = 125 := by decide
  refine ⟨hR_supp, hcard, hdeg, ?_, hmain.1, hmain.2⟩
  rw [hmain.1, hcodeg]

/-- Concrete sharpness witness for Main Theorems 3 and 4 on `F_5 × F_5` (`n = 1`):
    for the subgroup `S = {(h, 0) | h ∈ F_5}`, `|S| = |S - S| = 5` and `E(S) = 125`,
    attaining exact equality in both the 2D Ruzsa triangle inequality (`5 * 5 = 5 * 5`)
    and the 2D Cauchy–Schwarz sumset–energy floor (`5^4 = 625 = 5 * 125`). -/
theorem nonvacuity_m03_2d_ruzsa_and_diffset_floor :
    let S : Nat → Nat → Bool := fun _ g => g == 0
    card2D 1 S = 5 ∧ card2D 1 (diffSet2D 1 S S) = 5 ∧ E_add2D_set 1 S = 125 ∧
    card2D 1 S * card2D 1 (diffSet2D 1 S S) = card2D 1 (diffSet2D 1 S S) * card2D 1 (diffSet2D 1 S S) ∧
    (card2D 1 S * card2D 1 S) * (card2D 1 S * card2D 1 S) = card2D 1 (diffSet2D 1 S S) * E_add2D_set 1 S := by
  intro S
  have hcard : card2D 1 S = 5 := by decide
  have hdiff : card2D 1 (diffSet2D 1 S S) = 5 := by decide
  have hE : E_add2D_set 1 S = 125 := by decide
  refine ⟨hcard, hdiff, hE, ?_, ?_⟩
  · rw [hcard, hdiff]
  · rw [hcard, hdiff, hE]; rfl

end Erdos142.M03_2D_BSG_Ruzsa
