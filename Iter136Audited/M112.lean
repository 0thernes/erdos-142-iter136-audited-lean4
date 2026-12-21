set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M112 — Weighted 2D Additive Energy, Threshold Support Reduction & Symmetrizer Core on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_Weighted2D_DyadicSupport_SymmetrizerCore.lean`
- **Namespace:** `Erdos142.M03Weighted2DDyadicSupport`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/elaboration issues: `intFinSum_swap` zero-case
rewriting, single-line `; omega` / `; ·` sequencing in `intFinSum_base5_split`,
`int_sq_nonneg`, `int_cs_2d`, and `m03_weighted_2d_threshold_high_energy_survival`,
the `Int.le_total 1 S` edge case in `int_cs_2d`, over-unfolding of recursive `f5Add`
and `r_diff2D`, binder shadowing in `sum_r_diff2D_eq_mass_sq`, and implicit-argument
inference in `intFinSum_mono`. No mathematical defects were found in any of the 23
original theorem statements. All 23 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by supplementary
group-identity, sharpness, and all-dimension (`n >= 1`) non-vacuity theorems.

**Exact formal boundary:** This module machine-checks elementary integer finite-sum
identities, 2D Cauchy–Schwarz, base-5 group arithmetic (`f5Add` commutativity,
associativity, zero identity, and translation invariance) on `F_5^n × F_5^n`, the
exact mass-squared convolution identity, the cross-energy inner-product identity,
and the five main weighted 2D additive-energy inequalities/identities:
(1) low-tail ceiling `E_add2D n w <= T * (mass2D n w)^3` (sharp on point masses);
(2) zero-sqrt energy subadditivity `E_add2D n (u + v) <= 8 * (E_add2D n u + E_add2D n v)`
    (sharp for `v = u`);
(3) threshold high-energy survival `E_add2D n w <= 16 * E_add2D n w_hi` under the
    explicit low-tail condition `16 * T * (mass2D n w_lo)^3 <= E_add2D n w` (proved
    non-vacuous with strictly positive `T`, `mass2D n w_lo`, and energies for all `n >= 1`);
(4) weighted-to-indicator support transfer `E_add2D n w <= B^4 * E_add2D n (1_S)`
    (sharp for `w = B * 1_S`);
(5) symplectic-transpose invariance `E_add2D n w^T = E_add2D n w` and symmetrizer
    energy doubling `2 * E_add2D n w <= E_add2D n (w + w^T)`.
It does not formalize Balog–Szemerédi–Gowers, Freiman–Ruzsa, inverse `U^3` theory,
or any density bound for 4-AP-free subsets.
-/

namespace Erdos142.M03Weighted2DDyadicSupport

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
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem intFinSum_ge_term {f : Nat → Int} (k i0 : Nat) (hi0 : i0 < k)
    (hnn : ∀ i, i < k → 0 <= f i) : f i0 <= intFinSum f k := by
  have hpt : ∀ i, i < k → (if i = i0 then f i else 0) <= f i := by
    intro i hi
    by_cases heq : i = i0
    · simp [heq]
    · simp [heq, hnn i hi]
  have hm := intFinSum_mono k hpt
  rw [intFinSum_indicator f i0 k hi0] at hm
  exact hm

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
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_add_sq_le (a b : Int) : (a + b) * (a + b) <= 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  grind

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

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ m p q r, f5Add m (f5Add m p q) r = f5Add m p (f5Add m q r)
  | 0, _, _, _ => rfl
  | s + 1, p, q, r => by
    simp only [f5Add]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod,
        Nat.add_mul_div_left _ _ (by omega : 0 < 5),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 5)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod,
        Nat.add_mul_div_left _ _ (by omega : 0 < 5),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 5)), Nat.zero_add,
        f5Add_assoc s (p / 5) (q / 5) (r / 5)]
    congr 1
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  | n + 1, x, hx => by
    simp only [f5Add]
    have hdiv : x / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at hx
      omega
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.zero_div, f5Add_zero_right n (x / 5) hdiv]
    omega

theorem f5Add_zero_left (n x : Nat) (hx : x < 5 ^ n) : f5Add n 0 x = x := by
  rw [f5Add_comm]
  exact f5Add_zero_right n x hx

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        simp only [f5Add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega : 0 < 5), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨2, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨3, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨4, _⟩ =>
        simp [intFinSum]
        omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

/-! ### Part 2: 2D Difference Convolution, Energy & Main Theorems 1–5 -/

def mass2D (n : Nat) (w : Nat → Nat → Int) : Int :=
  intFinSum (fun h => intFinSum (fun g => w h g) (5 ^ n)) (5 ^ n)

def r_diff2D (n : Nat) (w : Nat → Nat → Int) (dh dg : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)

def r_cross2D (n : Nat) (u v : Nat → Nat → Int) (dh dg : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => u h1 g1 * v (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)

def E_add2D (n : Nat) (w : Nat → Nat → Int) : Int :=
  intFinSum (fun dh => intFinSum (fun dg => r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n)) (5 ^ n)

theorem E_add2D_nonneg (n : Nat) (w : Nat → Nat → Int) : 0 <= E_add2D n w :=
  intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))

theorem sum_r_diff2D_eq_mass_sq (n : Nat) (w : Nat → Nat → Int) :
    intFinSum (fun dh => intFinSum (fun dg => r_diff2D n w dh dg) (5 ^ n)) (5 ^ n) =
    mass2D n w * mass2D n w := by
  unfold r_diff2D mass2D
  have hsw : ∀ dh, intFinSum (fun dg => intFinSum (fun h1 => intFinSum (fun g1 =>
        w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun dg =>
        w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro dh
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h1 _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun dh _ => hsw dh), intFinSum_swap]
  have h1_eq : ∀ h1, intFinSum (fun dh => intFinSum (fun g1 => intFinSum (fun dg =>
        w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun g1 => w h1 g1) (5 ^ n) *
      intFinSum (fun h2 => intFinSum (fun g2 => w h2 g2) (5 ^ n)) (5 ^ n) := by
    intro h1
    rw [intFinSum_swap]
    have h2_eq : ∀ g1, intFinSum (fun dh => intFinSum (fun dg =>
          w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) =
        w h1 g1 * intFinSum (fun h2 => intFinSum (fun g2 => w h2 g2) (5 ^ n)) (5 ^ n) := by
      intro g1
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by
            rw [intFinSum_mul_left,
                intFinSum_congr (5 ^ n) (fun dg _ => by rw [f5Add_comm n g1 dg]),
                intFinSum_f5_translate (fun g2 => w (f5Add n h1 dh) g2) n g1]),
          intFinSum_mul_left]
      congr 1
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by rw [f5Add_comm n h1 dh])]
      exact intFinSum_f5_translate (fun h2 => intFinSum (fun g2 => w h2 g2) (5 ^ n)) n h1
    rw [intFinSum_congr (5 ^ n) (fun g1 _ => h2_eq g1), intFinSum_mul_right]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => h1_eq h1), intFinSum_mul_right]

/-- **MAIN THEOREM 1 (EXACT LOW-TAIL 2D ENERGY CEILING)**:
    For ANY `0 <= w <= T` on `F_5^n × F_5^n` with total mass `M = mass2D n w`:
    `E_add2D n w <= T * (M * M * M)`. -/
theorem m03_weighted_2d_low_tail_energy_bound (n : Nat) (w : Nat → Nat → Int) (T : Int)
    (hw_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g)
    (hw_ub : ∀ h g, h < 5 ^ n → g < 5 ^ n → w h g <= T) :
    E_add2D n w <= T * (mass2D n w * mass2D n w * mass2D n w) := by
  have hr_nn : ∀ dh dg, 0 <= r_diff2D n w dh dg := fun dh dg =>
    intFinSum_nonneg (5 ^ n) (fun h1 hh1 => intFinSum_nonneg (5 ^ n) (fun g1 hg1 =>
      Int.mul_nonneg (hw_nn h1 g1 hh1 hg1) (hw_nn _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg))))
  have hr_ub : ∀ dh dg, r_diff2D n w dh dg <= T * mass2D n w := fun dh dg => by
    unfold r_diff2D mass2D
    have hm := intFinSum_mono (5 ^ n) (fun h1 hh1 => intFinSum_mono (5 ^ n) (fun g1 hg1 =>
      Int.mul_le_mul_of_nonneg_left (hw_ub _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg)) (hw_nn h1 g1 hh1 hg1)))
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_right T _ (5 ^ n)), intFinSum_mul_right] at hm
    grind
  unfold E_add2D
  have hm2 := intFinSum_mono (5 ^ n) (fun dh _ => intFinSum_mono (5 ^ n) (fun dg _ =>
    Int.mul_le_mul_of_nonneg_right (hr_ub dh dg) (hr_nn dh dg)))
  rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_mul_left (T * mass2D n w) _ (5 ^ n)),
      intFinSum_mul_left, sum_r_diff2D_eq_mass_sq n w] at hm2
  grind

/-- Exact 2D Cross-Energy Inner-Product Identity:
    `∑_{dh, dg} r_cross2D(u, v)(dh, dg)^2 = ∑_{dh, dg} r_diff2D(u)(dh, dg) * r_diff2D(v)(dh, dg)`. -/
theorem cross_energy_eq_diff_inner (n : Nat) (u v : Nat → Nat → Int) :
    intFinSum (fun dh => intFinSum (fun dg => r_cross2D n u v dh dg * r_cross2D n u v dh dg) (5 ^ n)) (5 ^ n) =
    intFinSum (fun dh => intFinSum (fun dg => r_diff2D n u dh dg * r_diff2D n v dh dg) (5 ^ n)) (5 ^ n) := by
  have hL : ∀ dh dg, r_cross2D n u v dh dg * r_cross2D n u v dh dg =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun a => intFinSum (fun b =>
        u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b) *
        v (f5Add n h1 dh) (f5Add n g1 dg) * v (f5Add n (f5Add n h1 a) dh) (f5Add n (f5Add n g1 b) dg)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro dh dg
    unfold r_cross2D
    rw [← intFinSum_mul_right]
    apply intFinSum_congr (5 ^ n)
    intro h1 _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr (5 ^ n)
    intro g1 _
    rw [← intFinSum_f5_translate _ n h1, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro a _
    rw [← intFinSum_f5_translate _ n g1, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro b _
    rw [f5Add_comm n a h1, f5Add_comm n b g1]
    grind
  rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_congr (5 ^ n) (fun dg _ => hL dh dg))]
  have hsw_dg : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
      intFinSum (fun dg => intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun a => intFinSum (fun b => F dg h1 g1 a b) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun a => intFinSum (fun b => intFinSum (fun dg => F dg h1 g1 a b) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro F
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h1 _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro g1 _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro a _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun dh _ => hsw_dg _), hsw_dg]
  have hinner : ∀ h1 g1 a b,
      intFinSum (fun dh => intFinSum (fun dg =>
        u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b) *
        v (f5Add n h1 dh) (f5Add n g1 dg) * v (f5Add n (f5Add n h1 a) dh) (f5Add n (f5Add n g1 b) dg)) (5 ^ n)) (5 ^ n) =
      (u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b)) * r_diff2D n v a b := by
    intro h1 g1 a b
    have hrc : ∀ x y z, f5Add n (f5Add n x y) z = f5Add n (f5Add n x z) y := fun x y z => by
      rw [f5Add_assoc, f5Add_comm n y z, ← f5Add_assoc]
    rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_congr (5 ^ n) (fun dg _ => by
      rw [hrc h1 a dh, hrc g1 b dg, f5Add_comm n h1 dh, f5Add_comm n g1 dg]))]
    rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_f5_translate (fun g' =>
      u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b) * v (f5Add n dh h1) g' * v (f5Add n (f5Add n dh h1) a) (f5Add n g' b)) n g1)]
    rw [intFinSum_f5_translate (fun h' => intFinSum (fun g' =>
      u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b) * v h' g' * v (f5Add n h' a) (f5Add n g' b)) (5 ^ n)) n h1]
    unfold r_diff2D
    rw [intFinSum_congr (5 ^ n) (fun h' _ => by
          rw [intFinSum_congr (5 ^ n) (fun g' _ => by grind : ∀ g', g' < 5 ^ n →
                u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b) * v h' g' * v (f5Add n h' a) (f5Add n g' b) =
                (u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b)) * (v h' g' * v (f5Add n h' a) (f5Add n g' b))),
              intFinSum_mul_left]),
        intFinSum_mul_left]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun g1 _ =>
      intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hinner h1 g1 a b))))]
  have hsw2 : ∀ h1, intFinSum (fun g1 => intFinSum (fun a => intFinSum (fun b =>
        (u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b)) * r_diff2D n v a b) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun a => intFinSum (fun b => intFinSum (fun g1 =>
        (u h1 g1 * u (f5Add n h1 a) (f5Add n g1 b)) * r_diff2D n v a b) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro h1
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro a _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => hsw2 h1), intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro a _
  rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro b _
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_right (r_diff2D n v a b) _ (5 ^ n)),
      intFinSum_mul_right]
  rfl

/-- **MAIN THEOREM 2 (ZERO-SQRT 2D ENERGY SUBADDITIVITY)**:
    For EVERY `n : Nat` and ANY two 2D weights `u, v : F_5^n × F_5^n → Int`:
    `E_add2D n (fun h g => u h g + v h g) <= 8 * (E_add2D n u + E_add2D n v)`. -/
theorem m03_weighted_2d_sum_energy_convexity (n : Nat) (u v : Nat → Nat → Int) :
    E_add2D n (fun h g => u h g + v h g) <= 8 * (E_add2D n u + E_add2D n v) := by
  have hpt : ∀ dh dg, r_diff2D n (fun h g => u h g + v h g) dh dg =
      r_diff2D n u dh dg + r_diff2D n v dh dg + r_cross2D n u v dh dg + r_cross2D n v u dh dg := by
    intro dh dg
    unfold r_diff2D r_cross2D
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => by
          rw [intFinSum_congr (5 ^ n) (fun g1 _ => by grind : ∀ g1, g1 < 5 ^ n →
                (u h1 g1 + v h1 g1) * (u (f5Add n h1 dh) (f5Add n g1 dg) + v (f5Add n h1 dh) (f5Add n g1 dg)) =
                (u h1 g1 * u (f5Add n h1 dh) (f5Add n g1 dg) + v h1 g1 * v (f5Add n h1 dh) (f5Add n g1 dg)) +
                (u h1 g1 * v (f5Add n h1 dh) (f5Add n g1 dg) + v h1 g1 * u (f5Add n h1 dh) (f5Add n g1 dg))),
              intFinSum_add, intFinSum_add, intFinSum_add]),
        intFinSum_add, intFinSum_add, intFinSum_add]
    omega
  have h4sq : ∀ a b c d : Int,
      (a + b + c + d) * (a + b + c + d) <= 4 * (a * a + b * b + c * c + d * d) := by
    intro a b c d
    have h1 := int_add_sq_le (a + b) (c + d)
    have h2 := int_add_sq_le a b
    have h3 := int_add_sq_le c d
    have hass : a + b + (c + d) = a + b + c + d := by omega
    rw [hass] at h1
    omega
  have h1 : E_add2D n (fun h g => u h g + v h g) <=
      4 * (E_add2D n u + E_add2D n v +
           intFinSum (fun dh => intFinSum (fun dg => r_cross2D n u v dh dg * r_cross2D n u v dh dg) (5 ^ n)) (5 ^ n) +
           intFinSum (fun dh => intFinSum (fun dg => r_cross2D n v u dh dg * r_cross2D n v u dh dg) (5 ^ n)) (5 ^ n)) := by
    have hm :
        intFinSum (fun dh => intFinSum (fun dg =>
          r_diff2D n (fun h g => u h g + v h g) dh dg * r_diff2D n (fun h g => u h g + v h g) dh dg) (5 ^ n)) (5 ^ n) <=
        intFinSum (fun dh => intFinSum (fun dg =>
          4 * (r_diff2D n u dh dg * r_diff2D n u dh dg + r_diff2D n v dh dg * r_diff2D n v dh dg +
               r_cross2D n u v dh dg * r_cross2D n u v dh dg + r_cross2D n v u dh dg * r_cross2D n v u dh dg)) (5 ^ n)) (5 ^ n) :=
      intFinSum_mono (5 ^ n) (fun dh _ => intFinSum_mono (5 ^ n) (fun dg _ => by
        rw [hpt dh dg]
        exact h4sq (r_diff2D n u dh dg) (r_diff2D n v dh dg) (r_cross2D n u v dh dg) (r_cross2D n v u dh dg)))
    have hrhs :
        intFinSum (fun dh => intFinSum (fun dg =>
          4 * (r_diff2D n u dh dg * r_diff2D n u dh dg + r_diff2D n v dh dg * r_diff2D n v dh dg +
               r_cross2D n u v dh dg * r_cross2D n u v dh dg + r_cross2D n v u dh dg * r_cross2D n v u dh dg)) (5 ^ n)) (5 ^ n) =
        4 * (E_add2D n u + E_add2D n v +
             intFinSum (fun dh => intFinSum (fun dg => r_cross2D n u v dh dg * r_cross2D n u v dh dg) (5 ^ n)) (5 ^ n) +
             intFinSum (fun dh => intFinSum (fun dg => r_cross2D n v u dh dg * r_cross2D n v u dh dg) (5 ^ n)) (5 ^ n)) := by
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by
            rw [intFinSum_mul_left, intFinSum_add, intFinSum_add, intFinSum_add]),
          intFinSum_mul_left, intFinSum_add, intFinSum_add, intFinSum_add]
      rfl
    rw [hrhs] at hm
    exact hm
  have hcr_le : ∀ a b : Nat → Nat → Int,
      2 * intFinSum (fun dh => intFinSum (fun dg => r_cross2D n a b dh dg * r_cross2D n a b dh dg) (5 ^ n)) (5 ^ n) <=
      E_add2D n a + E_add2D n b := by
    intro a b
    rw [cross_energy_eq_diff_inner n a b]
    unfold E_add2D
    have hm :
        intFinSum (fun dh => intFinSum (fun dg => 2 * (r_diff2D n a dh dg * r_diff2D n b dh dg)) (5 ^ n)) (5 ^ n) <=
        intFinSum (fun dh => intFinSum (fun dg =>
          r_diff2D n a dh dg * r_diff2D n a dh dg + r_diff2D n b dh dg * r_diff2D n b dh dg) (5 ^ n)) (5 ^ n) :=
      intFinSum_mono (5 ^ n) (fun dh _ => intFinSum_mono (5 ^ n) (fun dg _ => by
        have hsq := int_sq_nonneg (r_diff2D n a dh dg - r_diff2D n b dh dg)
        grind))
    rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_mul_left 2 _ (5 ^ n)), intFinSum_mul_left,
        intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_add _ _ (5 ^ n)), intFinSum_add] at hm
    exact hm
  have hc1 := hcr_le u v
  have hc2 := hcr_le v u
  omega

/-- **MAIN THEOREM 3 (HIGH-THRESHOLD 2D ENERGY SURVIVAL)**:
    Splitting `w = w_hi + w_lo` at threshold `T`, if `16 * T * (mass2D n w_lo)^3 <= E_add2D n w`,
    then `E_add2D n w <= 16 * E_add2D n w_hi`. -/
theorem m03_weighted_2d_threshold_high_energy_survival (n : Nat) (w : Nat → Nat → Int) (T : Int)
    (hw_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g)
    (hT_nn : 0 <= T)
    (htail : 16 * T * (mass2D n (fun h g => if w h g <= T then w h g else 0) *
                       mass2D n (fun h g => if w h g <= T then w h g else 0) *
                       mass2D n (fun h g => if w h g <= T then w h g else 0)) <= E_add2D n w) :
    E_add2D n w <= 16 * E_add2D n (fun h g => if w h g <= T then 0 else w h g) := by
  let w_lo : Nat → Nat → Int := fun h g => if w h g <= T then w h g else 0
  let w_hi : Nat → Nat → Int := fun h g => if w h g <= T then 0 else w h g
  have hsum_eq : E_add2D n w = E_add2D n (fun h g => w_hi h g + w_lo h g) := by
    unfold E_add2D r_diff2D
    apply intFinSum_congr (5 ^ n)
    intro dh _
    apply intFinSum_congr (5 ^ n)
    intro dg _
    have hs : ∀ h1 g1, w h1 g1 = w_hi h1 g1 + w_lo h1 g1 := fun h1 g1 => by
      dsimp only [w_hi, w_lo]
      by_cases hle : w h1 g1 <= T <;> simp [hle]
    have hr : intFinSum (fun h1 => intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) =
              intFinSum (fun h1 => intFinSum (fun g1 =>
                (w_hi h1 g1 + w_lo h1 g1) *
                (w_hi (f5Add n h1 dh) (f5Add n g1 dg) + w_lo (f5Add n h1 dh) (f5Add n g1 dg))) (5 ^ n)) (5 ^ n) :=
      intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun g1 _ => by
        rw [hs h1 g1, hs (f5Add n h1 dh) (f5Add n g1 dg)]))
    rw [hr]
  have hconv := m03_weighted_2d_sum_energy_convexity n w_hi w_lo
  rw [← hsum_eq] at hconv
  have hlo_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w_lo h g := by
    intro h g hh hg
    dsimp only [w_lo]
    by_cases hle : w h g <= T
    · simp [hle, hw_nn h g hh hg]
    · simp [hle]
  have hlo_ub : ∀ h g, h < 5 ^ n → g < 5 ^ n → w_lo h g <= T := by
    intro h g _ _
    dsimp only [w_lo]
    by_cases hle : w h g <= T
    · simp [hle]
    · simp [hle, hT_nn]
  have hlo := m03_weighted_2d_low_tail_energy_bound n w_lo T hlo_nn hlo_ub
  have h16lo : 16 * E_add2D n w_lo <= E_add2D n w := by
    have hmul : 16 * E_add2D n w_lo <= 16 * (T * (mass2D n w_lo * mass2D n w_lo * mass2D n w_lo)) := by
      omega
    have hassoc : 16 * (T * (mass2D n w_lo * mass2D n w_lo * mass2D n w_lo)) =
        16 * T * (mass2D n w_lo * mass2D n w_lo * mass2D n w_lo) := by
      grind
    change 16 * T * (mass2D n w_lo * mass2D n w_lo * mass2D n w_lo) <= E_add2D n w at htail
    omega
  change E_add2D n w <= 16 * E_add2D n w_hi
  omega

/-- **MAIN THEOREM 4 (WEIGHTED-TO-UNWEIGHTED 2D SUPPORT INDICATOR TRANSFER)**:
    For ANY `0 <= w <= B` supported inside `S : Nat → Nat → Bool`:
    `E_add2D n w <= (B * B) * (B * B) * E_add2D n (fun h g => if S h g then 1 else 0)`. -/
theorem m03_weighted_2d_support_indicator_transfer (n : Nat) (w : Nat → Nat → Int) (S : Nat → Nat → Bool) (B : Int)
    (hB_nn : 0 <= B)
    (hw_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g)
    (hw_supp : ∀ h g, h < 5 ^ n → g < 5 ^ n → w h g <= B * (if S h g then 1 else 0)) :
    E_add2D n w <= (B * B) * (B * B) * E_add2D n (fun h g => if S h g then 1 else 0) := by
  let indS : Nat → Nat → Int := fun h g => if S h g then 1 else 0
  have hind_nn : ∀ h g, 0 <= indS h g := fun h g => by
    dsimp only [indS]
    cases S h g <;> simp
  have hr_le : ∀ dh dg, 0 <= r_diff2D n w dh dg ∧ r_diff2D n w dh dg <= (B * B) * r_diff2D n indS dh dg := by
    intro dh dg
    constructor
    · exact intFinSum_nonneg (5 ^ n) (fun h1 hh1 => intFinSum_nonneg (5 ^ n) (fun g1 hg1 =>
        Int.mul_nonneg (hw_nn h1 g1 hh1 hg1) (hw_nn _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg))))
    · unfold r_diff2D
      have hm :
          intFinSum (fun h1 => intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) <=
          intFinSum (fun h1 => intFinSum (fun g1 => (B * B) * (indS h1 g1 * indS (f5Add n h1 dh) (f5Add n g1 dg))) (5 ^ n)) (5 ^ n) :=
        intFinSum_mono (5 ^ n) (fun h1 hh1 => intFinSum_mono (5 ^ n) (fun g1 hg1 => by
          have hs1 := hw_supp h1 g1 hh1 hg1
          have hs2 := hw_supp (f5Add n h1 dh) (f5Add n g1 dg) (f5Add_lt n h1 dh) (f5Add_lt n g1 dg)
          have hmul := Int.mul_le_mul hs1 hs2 (hw_nn _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg))
            (Int.mul_nonneg hB_nn (hind_nn h1 g1))
          grind))
      rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_left (B * B) _ (5 ^ n)), intFinSum_mul_left] at hm
      exact hm
  unfold E_add2D
  have hm2 :
      intFinSum (fun dh => intFinSum (fun dg => r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n)) (5 ^ n) <=
      intFinSum (fun dh => intFinSum (fun dg =>
        ((B * B) * (B * B)) * (r_diff2D n indS dh dg * r_diff2D n indS dh dg)) (5 ^ n)) (5 ^ n) :=
    intFinSum_mono (5 ^ n) (fun dh _ => intFinSum_mono (5 ^ n) (fun dg _ => by
      have h1 := (hr_le dh dg).1
      have h2 := (hr_le dh dg).2
      have hsq := Int.mul_le_mul h2 h2 h1 (Int.le_trans h1 h2)
      grind))
  rw [intFinSum_congr (5 ^ n) (fun dh _ => intFinSum_mul_left ((B * B) * (B * B)) _ (5 ^ n)), intFinSum_mul_left] at hm2
  exact hm2

/-- **MAIN THEOREM 5a (EXACT SYMPLECTIC-TRANSPOSE INVARIANCE)**:
    For EVERY `n : Nat` and `w : F_5^n × F_5^n → Int`:
    `E_add2D n (fun h g => w g h) = E_add2D n w`. -/
theorem m03_symplectic_transpose_energy_invariance (n : Nat) (w : Nat → Nat → Int) :
    E_add2D n (fun h g => w g h) = E_add2D n w := by
  unfold E_add2D
  rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro dg _
  apply intFinSum_congr (5 ^ n)
  intro dh _
  have hr : r_diff2D n (fun h g => w g h) dh dg = r_diff2D n w dg dh := by
    unfold r_diff2D
    rw [intFinSum_swap]
  rw [hr]

/-- **MAIN THEOREM 5b (SYMMETRIZER ENERGY DOUBLING)**:
    For EVERY `n : Nat` and `w >= 0` on `F_5^n × F_5^n`:
    `2 * E_add2D n w <= E_add2D n (fun h g => w h g + w g h)`. -/
theorem m03_symmetrizer_energy_doubling (n : Nat) (w : Nat → Nat → Int)
    (hw_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g) :
    2 * E_add2D n w <= E_add2D n (fun h g => w h g + w g h) := by
  let wT : Nat → Nat → Int := fun h g => w g h
  have hr_ge : ∀ dh dg, r_diff2D n w dh dg + r_diff2D n wT dh dg <= r_diff2D n (fun h g => w h g + wT h g) dh dg := by
    intro dh dg
    unfold r_diff2D
    rw [← intFinSum_add]
    apply intFinSum_mono (5 ^ n)
    intro h1 hh1
    rw [← intFinSum_add]
    apply intFinSum_mono (5 ^ n)
    intro g1 hg1
    have hw1 := hw_nn h1 g1 hh1 hg1
    have hw2 := hw_nn g1 h1 hg1 hh1
    have hw3 := hw_nn _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg)
    have hw4 := hw_nn _ _ (f5Add_lt n g1 dg) (f5Add_lt n h1 dh)
    have hc1 := Int.mul_nonneg hw1 hw4
    have hc2 := Int.mul_nonneg hw2 hw3
    dsimp only [wT]
    grind
  have hr_nn : ∀ dh dg, 0 <= r_diff2D n w dh dg ∧ 0 <= r_diff2D n wT dh dg := fun dh dg =>
    ⟨intFinSum_nonneg (5 ^ n) (fun h1 hh1 => intFinSum_nonneg (5 ^ n) (fun g1 hg1 =>
       Int.mul_nonneg (hw_nn h1 g1 hh1 hg1) (hw_nn _ _ (f5Add_lt n h1 dh) (f5Add_lt n g1 dg)))),
     intFinSum_nonneg (5 ^ n) (fun h1 hh1 => intFinSum_nonneg (5 ^ n) (fun g1 hg1 =>
       Int.mul_nonneg (hw_nn g1 h1 hg1 hh1) (hw_nn _ _ (f5Add_lt n g1 dg) (f5Add_lt n h1 dh))))⟩
  have hstep : E_add2D n w + E_add2D n wT <= E_add2D n (fun h g => w h g + wT h g) := by
    unfold E_add2D
    rw [← intFinSum_add]
    apply intFinSum_mono (5 ^ n)
    intro dh _
    rw [← intFinSum_add]
    apply intFinSum_mono (5 ^ n)
    intro dg _
    have h1 := (hr_nn dh dg).1
    have h2 := (hr_nn dh dg).2
    have hge := hr_ge dh dg
    have hsq := Int.mul_le_mul hge hge (by omega) (by omega)
    have hcross := Int.mul_nonneg h1 h2
    grind
  rw [m03_symplectic_transpose_energy_invariance n w] at hstep
  change 2 * E_add2D n w <= E_add2D n (fun h g => w h g + wT h g)
  omega

/-! ### Part 3: Sharpness & All-Dimension Non-Vacuity Certificates -/

/-- Exact sharpness of Main Theorem 1: a point mass `T` at `(0, 0)` achieves equality
    `E_add2D n w = T * (mass2D n w)^3` in every dimension `n : Nat`. -/
theorem m03_weighted_2d_low_tail_energy_bound_sharp (n : Nat) (T : Int) :
    let w : Nat → Nat → Int := fun h g => if h = 0 ∧ g = 0 then T else 0
    mass2D n w = T ∧ E_add2D n w = T * (mass2D n w * mass2D n w * mass2D n w) := by
  intro w
  have h5pos : 0 < 5 ^ n := Nat.pow_pos (by omega : 0 < 5)
  have hmass : mass2D n w = T := by
    unfold mass2D
    have hrow : ∀ h, h < 5 ^ n →
        intFinSum (fun g => w h g) (5 ^ n) = (if h = 0 then T else 0) := by
      intro h _
      by_cases hh0 : h = 0
      · subst hh0
        have heq : intFinSum (fun g => w 0 g) (5 ^ n) =
            intFinSum (fun g => if g = 0 then T else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g _ => by simp [w])
        rw [heq, intFinSum_indicator (fun _ => T) 0 (5 ^ n) h5pos]
        simp
      · have hz : intFinSum (fun g => w h g) (5 ^ n) = intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g _ => by simp [w, hh0])
        rw [hz, intFinSum_zero]
        simp [hh0]
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_indicator (fun _ => T) 0 (5 ^ n) h5pos]
  have hrdiff : ∀ dh dg, dh < 5 ^ n → dg < 5 ^ n →
      r_diff2D n w dh dg = (if dh = 0 ∧ dg = 0 then T * T else 0) := by
    intro dh dg hdh hdg
    unfold r_diff2D
    have hrow : ∀ h1, h1 < 5 ^ n →
        intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n) =
        (if h1 = 0 then (if dh = 0 ∧ dg = 0 then T * T else 0) else 0) := by
      intro h1 _
      by_cases hh1 : h1 = 0
      · subst hh1
        have heq : intFinSum (fun g1 => w 0 g1 * w (f5Add n 0 dh) (f5Add n g1 dg)) (5 ^ n) =
            intFinSum (fun g1 => if g1 = 0 then (if dh = 0 ∧ dg = 0 then T * T else 0) else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g1 _ => by
            by_cases hg1 : g1 = 0
            · subst hg1
              rw [f5Add_zero_left n dh hdh, f5Add_zero_left n dg hdg]
              by_cases h00 : dh = 0 ∧ dg = 0 <;> simp [w, h00]
            · simp [w, hg1])
        rw [heq, intFinSum_indicator (fun _ => if dh = 0 ∧ dg = 0 then T * T else 0) 0 (5 ^ n) h5pos]
        simp
      · have hz : intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n) =
            intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g1 _ => by simp [w, hh1])
        rw [hz, intFinSum_zero]
        simp [hh1]
    rw [intFinSum_congr (5 ^ n) hrow,
        intFinSum_indicator (fun _ => if dh = 0 ∧ dg = 0 then T * T else 0) 0 (5 ^ n) h5pos]
  have hE : E_add2D n w = (T * T) * (T * T) := by
    unfold E_add2D
    have hrow : ∀ dh, dh < 5 ^ n →
        intFinSum (fun dg => r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n) =
        (if dh = 0 then (T * T) * (T * T) else 0) := by
      intro dh hdh
      by_cases hdh0 : dh = 0
      · subst hdh0
        have heq : intFinSum (fun dg => r_diff2D n w 0 dg * r_diff2D n w 0 dg) (5 ^ n) =
            intFinSum (fun dg => if dg = 0 then (T * T) * (T * T) else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun dg hdg => by
            rw [hrdiff 0 dg h5pos hdg]
            by_cases hdg0 : dg = 0 <;> simp [hdg0])
        rw [heq, intFinSum_indicator (fun _ => (T * T) * (T * T)) 0 (5 ^ n) h5pos]
        simp
      · have hz : intFinSum (fun dg => r_diff2D n w dh dg * r_diff2D n w dh dg) (5 ^ n) =
            intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun dg hdg => by
            rw [hrdiff dh dg hdh hdg]
            simp [hdh0])
        rw [hz, intFinSum_zero]
        simp [hdh0]
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_indicator (fun _ => (T * T) * (T * T)) 0 (5 ^ n) h5pos]
  refine ⟨hmass, ?_⟩
  rw [hE, hmass]
  grind

/-- Exact sharpness of Main Theorem 2: setting `v = u` achieves exact equality
    `E_add2D n (u + u) = 8 * (E_add2D n u + E_add2D n u)` for all `n` and `u`. -/
theorem m03_weighted_2d_sum_energy_convexity_sharp (n : Nat) (u : Nat → Nat → Int) :
    E_add2D n (fun h g => u h g + u h g) = 8 * (E_add2D n u + E_add2D n u) := by
  have hr : ∀ dh dg, r_diff2D n (fun h g => u h g + u h g) dh dg = 4 * r_diff2D n u dh dg := by
    intro dh dg
    unfold r_diff2D
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => by
          rw [intFinSum_congr (5 ^ n) (fun g1 _ => by grind : ∀ g1, g1 < 5 ^ n →
                (u h1 g1 + u h1 g1) * (u (f5Add n h1 dh) (f5Add n g1 dg) + u (f5Add n h1 dh) (f5Add n g1 dg)) =
                4 * (u h1 g1 * u (f5Add n h1 dh) (f5Add n g1 dg))),
              intFinSum_mul_left]),
        intFinSum_mul_left]
  unfold E_add2D
  rw [intFinSum_congr (5 ^ n) (fun dh _ => by
        rw [intFinSum_congr (5 ^ n) (fun dg _ => by
              rw [hr dh dg]
              grind : ∀ dg, dg < 5 ^ n →
              r_diff2D n (fun h g => u h g + u h g) dh dg * r_diff2D n (fun h g => u h g + u h g) dh dg =
              16 * (r_diff2D n u dh dg * r_diff2D n u dh dg)),
            intFinSum_mul_left]),
      intFinSum_mul_left]
  omega

/-- Exact sharpness of Main Theorem 4: a constant-weight indicator `w = B * 1_S`
    achieves exact equality `E_add2D n w = B^4 * E_add2D n (1_S)`. -/
theorem m03_weighted_2d_support_indicator_transfer_sharp (n : Nat) (S : Nat → Nat → Bool) (B : Int) :
    E_add2D n (fun h g => B * (if S h g then 1 else 0)) =
    (B * B) * (B * B) * E_add2D n (fun h g => if S h g then 1 else 0) := by
  let indS : Nat → Nat → Int := fun h g => if S h g then 1 else 0
  have hr : ∀ dh dg, r_diff2D n (fun h g => B * indS h g) dh dg = (B * B) * r_diff2D n indS dh dg := by
    intro dh dg
    unfold r_diff2D
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => by
          rw [intFinSum_congr (5 ^ n) (fun g1 _ => by grind : ∀ g1, g1 < 5 ^ n →
                (B * indS h1 g1) * (B * indS (f5Add n h1 dh) (f5Add n g1 dg)) =
                (B * B) * (indS h1 g1 * indS (f5Add n h1 dh) (f5Add n g1 dg))),
              intFinSum_mul_left]),
        intFinSum_mul_left]
  change E_add2D n (fun h g => B * indS h g) = (B * B) * (B * B) * E_add2D n indS
  unfold E_add2D
  rw [intFinSum_congr (5 ^ n) (fun dh _ => by
        rw [intFinSum_congr (5 ^ n) (fun dg _ => by
              rw [hr dh dg]
              grind : ∀ dg, dg < 5 ^ n →
              r_diff2D n (fun h g => B * indS h g) dh dg * r_diff2D n (fun h g => B * indS h g) dh dg =
              ((B * B) * (B * B)) * (r_diff2D n indS dh dg * r_diff2D n indS dh dg)),
            intFinSum_mul_left]),
      intFinSum_mul_left]

/-- All-dimension (`n >= 1`) non-vacuity of Main Theorem 3
    (`m03_weighted_2d_threshold_high_energy_survival`): exhibits an explicit weight `w`
    with `w(0, 0) = 3`, `w(1, 0) = 1`, `0` elsewhere, and threshold `T = 1`, satisfying
    every hypothesis with strictly positive low-tail mass (`mass2D n w_lo = 1`),
    strictly positive threshold (`T = 1`), `100 <= E_add2D n w`, and `81 <= E_add2D n w_hi`. -/
theorem nonvacuity_m03_weighted_2d_threshold_high_energy_survival (n : Nat) (hn : 1 <= n) :
    ∃ (w : Nat → Nat → Int) (T : Int),
      (∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g) ∧
      0 <= T ∧
      0 < T ∧
      0 < mass2D n (fun h g => if w h g <= T then w h g else 0) ∧
      16 * T * (mass2D n (fun h g => if w h g <= T then w h g else 0) *
                mass2D n (fun h g => if w h g <= T then w h g else 0) *
                mass2D n (fun h g => if w h g <= T then w h g else 0)) <= E_add2D n w ∧
      0 < E_add2D n (fun h g => if w h g <= T then 0 else w h g) ∧
      E_add2D n w <= 16 * E_add2D n (fun h g => if w h g <= T then 0 else w h g) := by
  let w : Nat → Nat → Int := fun h g => if h = 0 ∧ g = 0 then 3 else if h = 1 ∧ g = 0 then 1 else 0
  refine ⟨w, 1, ?_⟩
  have h1lt : 1 < 5 ^ n := by
    have hpow : 5 ^ 1 <= 5 ^ n := Nat.pow_le_pow_right (by omega : 0 < 5) hn
    simp only [Nat.pow_one] at hpow
    omega
  have h0lt : 0 < 5 ^ n := by omega
  have hw_nn : ∀ h g, h < 5 ^ n → g < 5 ^ n → 0 <= w h g := by
    intro h g _ _
    dsimp only [w]
    by_cases h0 : h = 0 ∧ g = 0
    · simp [h0]
    · by_cases h1 : h = 1 ∧ g = 0 <;> simp [h0, h1]
  have hlo_eq : ∀ h g, (if w h g <= 1 then w h g else 0) = (if h = 1 ∧ g = 0 then 1 else 0) := by
    intro h g
    dsimp only [w]
    by_cases h0 : h = 0 ∧ g = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · by_cases h1 : h = 1 ∧ g = 0
      · rcases h1 with ⟨rfl, rfl⟩
        simp
      · simp [h0, h1]
  have hmass_lo : mass2D n (fun h g => if w h g <= 1 then w h g else 0) = 1 := by
    unfold mass2D
    have hrow : ∀ h, h < 5 ^ n →
        intFinSum (fun g => if w h g <= 1 then w h g else 0) (5 ^ n) = (if h = 1 then 1 else 0) := by
      intro h _
      by_cases hh1 : h = 1
      · subst hh1
        have heq : intFinSum (fun g => if w 1 g <= 1 then w 1 g else 0) (5 ^ n) =
            intFinSum (fun g => if g = 0 then (1 : Int) else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g _ => by rw [hlo_eq 1 g]; simp)
        rw [heq, intFinSum_indicator (fun _ => (1 : Int)) 0 (5 ^ n) h0lt]
        simp
      · have hz : intFinSum (fun g => if w h g <= 1 then w h g else 0) (5 ^ n) =
            intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g _ => by rw [hlo_eq h g]; simp [hh1])
        rw [hz, intFinSum_zero]
        simp [hh1]
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_indicator (fun _ => (1 : Int)) 1 (5 ^ n) h1lt]
  have hr00 : r_diff2D n w 0 0 = 10 := by
    unfold r_diff2D
    have hrow : ∀ h1, h1 < 5 ^ n →
        intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 0) (f5Add n g1 0)) (5 ^ n) =
        (if h1 = 0 then (9 : Int) else 0) + (if h1 = 1 then (1 : Int) else 0) := by
      intro h1 hh1
      by_cases h0 : h1 = 0
      · subst h0
        have heq : intFinSum (fun g1 => w 0 g1 * w (f5Add n 0 0) (f5Add n g1 0)) (5 ^ n) =
            intFinSum (fun g1 => if g1 = 0 then (9 : Int) else 0) (5 ^ n) :=
          intFinSum_congr (5 ^ n) (fun g1 hg1 => by
            rw [f5Add_zero_right n 0 h0lt, f5Add_zero_right n g1 hg1]
            by_cases hg0 : g1 = 0 <;> simp [w, hg0])
        rw [heq, intFinSum_indicator (fun _ => (9 : Int)) 0 (5 ^ n) h0lt]
        simp
      · by_cases hh1_eq : h1 = 1
        · subst hh1_eq
          have heq : intFinSum (fun g1 => w 1 g1 * w (f5Add n 1 0) (f5Add n g1 0)) (5 ^ n) =
              intFinSum (fun g1 => if g1 = 0 then (1 : Int) else 0) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun g1 hg1 => by
              rw [f5Add_zero_right n 1 h1lt, f5Add_zero_right n g1 hg1]
              by_cases hg0 : g1 = 0 <;> simp [w, hg0])
          rw [heq, intFinSum_indicator (fun _ => (1 : Int)) 0 (5 ^ n) h0lt]
          simp
        · have hz : intFinSum (fun g1 => w h1 g1 * w (f5Add n h1 0) (f5Add n g1 0)) (5 ^ n) =
              intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun g1 hg1 => by
              rw [f5Add_zero_right n h1 hh1, f5Add_zero_right n g1 hg1]
              simp [w, h0, hh1_eq])
          rw [hz, intFinSum_zero]
          simp [h0, hh1_eq]
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_add,
        intFinSum_indicator (fun _ => (9 : Int)) 0 (5 ^ n) h0lt,
        intFinSum_indicator (fun _ => (1 : Int)) 1 (5 ^ n) h1lt]
    omega
  have hE_ge : 100 <= E_add2D n w := by
    unfold E_add2D
    have houter := intFinSum_ge_term (5 ^ n) 0 h0lt (fun dh _ =>
      intFinSum_nonneg (5 ^ n) (fun dg _ => int_sq_nonneg (r_diff2D n w dh dg)))
    have hinner := intFinSum_ge_term (5 ^ n) 0 h0lt (fun dg _ =>
      int_sq_nonneg (r_diff2D n w 0 dg))
    rw [hr00] at hinner
    omega
  have htail : 16 * (1 : Int) *
      (mass2D n (fun h g => if w h g <= 1 then w h g else 0) *
       mass2D n (fun h g => if w h g <= 1 then w h g else 0) *
       mass2D n (fun h g => if w h g <= 1 then w h g else 0)) <= E_add2D n w := by
    rw [hmass_lo]
    omega
  have hhi_eq : ∀ h g, (if w h g <= 1 then 0 else w h g) = (if h = 0 ∧ g = 0 then 3 else 0) := by
    intro h g
    dsimp only [w]
    by_cases h0 : h = 0 ∧ g = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · by_cases h1 : h = 1 ∧ g = 0
      · rcases h1 with ⟨rfl, rfl⟩
        simp
      · simp [h0, h1]
  have hEhi_pos : 0 < E_add2D n (fun h g => if w h g <= 1 then 0 else w h g) := by
    have hrhi00 : r_diff2D n (fun h g => if w h g <= 1 then 0 else w h g) 0 0 = 9 := by
      unfold r_diff2D
      have hrow : ∀ h1, h1 < 5 ^ n →
          intFinSum (fun g1 =>
            (if w h1 g1 <= 1 then 0 else w h1 g1) *
            (if w (f5Add n h1 0) (f5Add n g1 0) <= 1 then 0 else w (f5Add n h1 0) (f5Add n g1 0))) (5 ^ n) =
          (if h1 = 0 then (9 : Int) else 0) := by
        intro h1 hh1
        by_cases h0 : h1 = 0
        · subst h0
          have heq : intFinSum (fun g1 =>
              (if w 0 g1 <= 1 then 0 else w 0 g1) *
              (if w (f5Add n 0 0) (f5Add n g1 0) <= 1 then 0 else w (f5Add n 0 0) (f5Add n g1 0))) (5 ^ n) =
              intFinSum (fun g1 => if g1 = 0 then (9 : Int) else 0) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun g1 hg1 => by
              rw [f5Add_zero_right n 0 h0lt, f5Add_zero_right n g1 hg1, hhi_eq 0 g1]
              by_cases hg0 : g1 = 0 <;> simp [hg0])
          rw [heq, intFinSum_indicator (fun _ => (9 : Int)) 0 (5 ^ n) h0lt]
          simp
        · have hz : intFinSum (fun g1 =>
              (if w h1 g1 <= 1 then 0 else w h1 g1) *
              (if w (f5Add n h1 0) (f5Add n g1 0) <= 1 then 0 else w (f5Add n h1 0) (f5Add n g1 0))) (5 ^ n) =
              intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun g1 hg1 => by
              rw [f5Add_zero_right n h1 hh1, f5Add_zero_right n g1 hg1, hhi_eq h1 g1]
              simp [h0])
          rw [hz, intFinSum_zero]
          simp [h0]
      rw [intFinSum_congr (5 ^ n) hrow, intFinSum_indicator (fun _ => (9 : Int)) 0 (5 ^ n) h0lt]
    unfold E_add2D
    have houter := intFinSum_ge_term (5 ^ n) 0 h0lt (fun dh _ =>
      intFinSum_nonneg (5 ^ n) (fun dg _ =>
        int_sq_nonneg (r_diff2D n (fun h g => if w h g <= 1 then 0 else w h g) dh dg)))
    have hinner := intFinSum_ge_term (5 ^ n) 0 h0lt (fun dg _ =>
      int_sq_nonneg (r_diff2D n (fun h g => if w h g <= 1 then 0 else w h g) 0 dg))
    rw [hrhi00] at hinner
    omega
  have hsurv := m03_weighted_2d_threshold_high_energy_survival n w 1 hw_nn (by omega) htail
  exact ⟨hw_nn, by omega, by omega, by rw [hmass_lo]; omega, htail, hEhi_pos, hsurv⟩

end Erdos142.M03Weighted2DDyadicSupport
