set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M111 — Exact 2D Off-Diagonal Cross-Stripping & Constant-1 Energy Floor on `F_5^n`

- **Original atlas filename:** `M03_OffDiagonalCrossStrip_EnergyFloorCore.lean`
- **Namespace:** `Erdos142.M03OffDiagonalCrossStrip`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to Lean 4.36.0 tactic and API incompatibilities: (1) the zero-case
of `intFinSum_swap` simplified the target before `rw [ihr]`; (2) single-line `;` tactic
chaining after `by omega`/`by simp`/`by grind` in `intFinSum_indicator`,
`intFinSum_base5_split`, `int_sq_nonneg`, `int_cs_1d`, and `intFinSum_2d_cross_strip_exact`
caused subsequent tactics to parse inside the preceding `by` block, while `int_cs_1d`
additionally branched on `Int.le_total 1 S` (leaving `S = 1` in the negative branch) and
rewrote `S`/`B` before `change`; (3) `f5Add_assoc` and `intFinSum_f5_translate` suffered from `unfold f5Add` unfolding either too little or too much, and `f5Add_zero_right`
left `f5Add 0 x 0` un-unfolded in the zero case; (4) `f5_autocorr_sq_sum_eq_U2` rewrote `e1` before
`e2`, breaking `e2`'s pattern; and (5) `m03_offdiag_pure_2d_energy_floor_const1` referenced
the removed name `Int.ofNat_pos.mpr` instead of `Int.natCast_pos.mpr`. No mathematical
defects were found in any of the 21 original theorem statements. All 21 original theorems
are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core.

**Supplementary audit theorems:** Alongside all 21 original theorems verbatim, this module
proves:
- `intFinSum_const`, `intFinSum_2d_cross_strip_M0_boundary` (necessity of `0 < M` in
  Theorem 1),
- `r_auto_zero_eq_L2` (showing `r_auto n f 0 = L2_f5 n f`, so `hpt00` in Theorem 3 follows
  automatically from `hcol0`),
- `f5_autocorr_fourth_sharp_const` (exact equality attainment in Theorem 2B for all `n` and
  all constant functions),
- `m03_offdiag_bilinear_spectrum_floor_minimal` (Theorem 3 without the derivable `hpt00`
  assumption) and `m03_offdiag_cross_strip_to_energy_floor` (explicit coupling of Theorems
  3 and 4 under cross-dominance),
- `nonvacuity_m03_offdiag_bilinear_spectrum_floor` (all-dimension `n : Nat` joint
  satisfiability of Theorem 3's hypotheses with `0 < U3` and strictly positive off-diagonal
  mass for `1 <= n`), `nonvacuity_m03_offdiag_bilinear_spectrum_floor_f5_two_point` (a
  concrete `F_5^1` witness using the actual two-point indicator `1_{0, 1}` and its exact
  `Z[zeta_5]` bilinear spectrum values),
- `nonvacuity_m03_offdiag_pure_2d_energy_floor_const1` (all-dimension `n : Nat` and
  all `0 < U3` joint satisfiability of Theorem 4's hypotheses attaining exact equality,
  confirming sharpness of the constant `1`), and
- `nonvacuity_m03_offdiag_cross_strip_to_energy_floor` (all `1 <= n` joint satisfiability
  of the coupled Theorem 3 -> Theorem 4 pipeline).

**Exact formal boundary:** This module unconditionally proves (1) finite-sum algebra, 1D
integer Cauchy-Schwarz, and base-5 vector-space addition (`f5Add`) with translation
invariance on `F_5^n`; (2) the exact 2D cross-stripping inclusion-exclusion identity for
every `0 < M` and arbitrary `w : Nat -> Nat -> Int`; and (3) the exact physical-space
autocorrelation-to-`U^2` identity `sum_{h < 5^n} r_auto(h)^2 = U2_f5 n f` and 4th-moment
bound `sum_{h < 5^n} (4 * r_auto(h)^2)^2 <= 16 * L2^2 * U2_f5 n f`. Theorems 3 and 4
(`m03_offdiag_bilinear_spectrum_floor` and `m03_offdiag_pure_2d_energy_floor_const1`) are
explicit **conditional implications**: this standalone file does not define the `Z[zeta_5]`
DFT or bilinear spectrum `W_spec`, does not prove the external `U^3` spectral sandwich,
row-0 bound, column-0 identity, or quartic shift-coupling inequality (formalized in
neighboring modules), and does not prove that the half-floor hypothesis `4 * 5^n * U3 <=
S_off` holds unconditionally (indeed, constant and indicator-singleton functions have
vanishing off-diagonal spectrum).
-/

namespace Erdos142.M03OffDiagonalCrossStrip

/-! ### Part 1: Finite Sums over `Int`, 1D Cauchy-Schwarz & `F_5^n` Arithmetic -/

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
    simp only [intFinSum]
    rw [intFinSum_const c k]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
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
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) :=
          Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S =
                   A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B =
               B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

private theorem f5Add_succ (n x y : Nat) :
    f5Add (n + 1) x y = (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) := rfl

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [f5Add_succ, f5Add_succ, Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    rw [f5Add_succ, f5Add_succ, f5Add_succ, f5Add_succ]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 =
               (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 =
               f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)),
          Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 =
               (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 =
               f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)),
          Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    rw [Nat.add_mod ((x % 5 + y % 5) % 5), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_mod (x % 5), Nat.mod_mod]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    rw [f5Add_succ]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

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
        rw [f5Add_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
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

/-! ### Part 2: Theorem 1 — Exact 2D Inclusion-Exclusion Cross-Stripping Identity -/

def wOff (w : Nat → Nat → Int) (h g : Nat) : Int :=
  if h = 0 ∨ g = 0 then 0 else w h g

/-- **MAIN THEOREM 1 (EXACT 2D CROSS-STRIPPING IDENTITY)**:
    For every `M >= 1` and any 2D function `w : Nat -> Nat -> Int`:
    `sum_{h, g < M} wOff w h g + sum_{g < M} w 0 g + sum_{h < M} w h 0 =
     sum_{h, g < M} w h g + w 0 0`. -/
theorem intFinSum_2d_cross_strip_exact (M : Nat) (hM : 0 < M) (w : Nat → Nat → Int) :
    intFinSum (fun h => intFinSum (fun g => wOff w h g) M) M +
    intFinSum (fun g => w 0 g) M + intFinSum (fun h => w h 0) M =
    intFinSum (fun h => intFinSum (fun g => w h g) M) M + w 0 0 := by
  have hpt : ∀ h g,
      wOff w h g + (if h = 0 then w 0 g else 0) + (if g = 0 then w h 0 else 0) =
      w h g + (if h = 0 ∧ g = 0 then w 0 0 else 0) := by
    intro h g
    unfold wOff
    by_cases hh : h = 0 <;> by_cases hg : g = 0
    · subst hh
      subst hg
      simp
    · subst hh
      simp [hg]
    · subst hg
      simp [hh]
    · simp [hh, hg]
  have hsum := intFinSum_congr M (fun h _ => intFinSum_congr M (fun g _ => hpt h g))
  rw [intFinSum_congr M (fun h _ => by rw [intFinSum_add, intFinSum_add]),
      intFinSum_add, intFinSum_add] at hsum
  rw [intFinSum_congr M (fun h _ => intFinSum_add _ _ M), intFinSum_add] at hsum
  have hrow0 :
      intFinSum (fun h => intFinSum (fun g => if h = 0 then w 0 g else 0) M) M =
      intFinSum (fun g => w 0 g) M := by
    have h1 : ∀ h, h < M →
        intFinSum (fun g => if h = 0 then w 0 g else 0) M =
        if h = 0 then intFinSum (fun g => w 0 g) M else 0 := by
      intro h _
      by_cases hh : h = 0
      · simp [hh]
      · simp [hh, intFinSum_zero]
    rw [intFinSum_congr M h1,
        intFinSum_indicator (fun _ => intFinSum (fun g => w 0 g) M) 0 M hM]
  have hcol0 :
      intFinSum (fun h => intFinSum (fun g => if g = 0 then w h 0 else 0) M) M =
      intFinSum (fun h => w h 0) M := by
    apply intFinSum_congr M
    intro h _
    exact intFinSum_indicator (fun _ => w h 0) 0 M hM
  have hpt00 :
      intFinSum (fun h => intFinSum (fun g => if h = 0 ∧ g = 0 then w 0 0 else 0) M) M =
      w 0 0 := by
    have h1 : ∀ h, h < M →
        intFinSum (fun g => if h = 0 ∧ g = 0 then w 0 0 else 0) M =
        if h = 0 then w 0 0 else 0 := by
      intro h _
      by_cases hh : h = 0
      · subst hh
        simp only [true_and, ite_true]
        exact intFinSum_indicator (fun _ => w 0 0) 0 M hM
      · simp only [hh, false_and, ite_false]
        exact intFinSum_zero M
    rw [intFinSum_congr M h1, intFinSum_indicator (fun _ => w 0 0) 0 M hM]
  rw [hrow0, hcol0, hpt00] at hsum
  exact hsum

/-- Boundary necessity of `0 < M` in `intFinSum_2d_cross_strip_exact`: at `M = 0`, the
    cross-stripping identity holds if and only if `w 0 0 = 0`. -/
theorem intFinSum_2d_cross_strip_M0_boundary (w : Nat → Nat → Int) :
    (intFinSum (fun h => intFinSum (fun g => wOff w h g) 0) 0 +
      intFinSum (fun g => w 0 g) 0 + intFinSum (fun h => w h 0) 0 =
      intFinSum (fun h => intFinSum (fun g => w h g) 0) 0 + w 0 0) ↔
    w 0 0 = 0 := by
  simp only [intFinSum]
  omega

/-! ### Part 3: Theorems 2, 3 & 4 — `g = 0` Autocorrelation Bound & Off-Diagonal Floor -/

def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)

def r_auto (n : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun x => f x * f (f5Add n x h)) (5 ^ n)

def U2_f5 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun x =>
    f x * f (f5Add n x h1) * f (f5Add n x h2) * f (f5Add n (f5Add n x h1) h2))
    (5 ^ n)) (5 ^ n)) (5 ^ n)

/-- Zero-shift autocorrelation equals `L2_f5 n f` for every `n` and `f`. -/
theorem r_auto_zero_eq_L2 (n : Nat) (f : Nat → Int) :
    r_auto n f 0 = L2_f5 n f := by
  unfold r_auto L2_f5
  apply intFinSum_congr (5 ^ n)
  intro x hx
  rw [f5Add_zero_right n x hx]

/-- **MAIN THEOREM 2A (EXACT PHYSICAL-SPACE AUTOCORRELATION-TO-`U^2` IDENTITY)**:
    `sum_{h < 5^n} (r_auto n f h)^2 = U2_f5 n f`. -/
theorem f5_autocorr_sq_sum_eq_U2 (n : Nat) (f : Nat → Int) :
    intFinSum (fun h => r_auto n f h * r_auto n f h) (5 ^ n) = U2_f5 n f := by
  have hexp : ∀ h, r_auto n f h * r_auto n f h =
      intFinSum (fun x => intFinSum (fun h2 =>
        f x * f (f5Add n x h) * f (f5Add n x h2) * f (f5Add n (f5Add n x h) h2))
        (5 ^ n)) (5 ^ n) := by
    intro h
    unfold r_auto
    rw [← intFinSum_mul_right]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [← intFinSum_mul_left, ← intFinSum_f5_translate _ n x]
    apply intFinSum_congr (5 ^ n)
    intro h2 _
    have e1 : f5Add n h2 x = f5Add n x h2 := f5Add_comm n h2 x
    have e2 : f5Add n (f5Add n h2 x) h = f5Add n (f5Add n x h) h2 := by
      rw [e1, f5Add_assoc, f5Add_comm n h2 h, ← f5Add_assoc]
    rw [e2, e1]
    grind
  rw [intFinSum_congr (5 ^ n) (fun h _ => hexp h)]
  unfold U2_f5
  apply intFinSum_congr (5 ^ n)
  intro h1 _
  rw [intFinSum_swap]

/-- **MAIN THEOREM 2B (EXACT `g = 0` COLUMN 4TH-MOMENT BOUND)**:
    `sum_{h < 5^n} (4 * r_auto(h)^2)^2 <= 16 * (L2_f5 n f)^2 * U2_f5 n f`. -/
theorem f5_autocorr_fourth_le_L2sq_U2 (n : Nat) (f : Nat → Int) :
    intFinSum (fun h =>
      (4 * (r_auto n f h * r_auto n f h)) * (4 * (r_auto n f h * r_auto n f h))) (5 ^ n) <=
    16 * (L2_f5 n f * L2_f5 n f) * U2_f5 n f := by
  have hpt : ∀ h, h < 5 ^ n →
      (4 * (r_auto n f h * r_auto n f h)) * (4 * (r_auto n f h * r_auto n f h)) <=
      (16 * (L2_f5 n f * L2_f5 n f)) * (r_auto n f h * r_auto n f h) := by
    intro h _
    have hcs := int_cs_1d f (fun x => f (f5Add n x h)) (5 ^ n)
    have htr : intFinSum (fun x => f (f5Add n x h) * f (f5Add n x h)) (5 ^ n) = L2_f5 n f :=
      intFinSum_f5_translate (fun x => f x * f x) n h
    rw [htr] at hcs
    have h1 : r_auto n f h * r_auto n f h <= L2_f5 n f * L2_f5 n f := hcs
    have hm := Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg (r_auto n f h))
    grind
  have hs := intFinSum_mono (5 ^ n) hpt
  rw [intFinSum_mul_left, f5_autocorr_sq_sum_eq_U2 n f] at hs
  exact hs

/-- Sharpness of `f5_autocorr_fourth_le_L2sq_U2`: exact equality holds for every dimension `n`
    and every constant function `fun _ => c` on `F_5^n`. -/
theorem f5_autocorr_fourth_sharp_const (n : Nat) (c : Int) :
    intFinSum (fun h =>
      (4 * (r_auto n (fun _ => c) h * r_auto n (fun _ => c) h)) *
      (4 * (r_auto n (fun _ => c) h * r_auto n (fun _ => c) h))) (5 ^ n) =
    16 * (L2_f5 n (fun _ => c) * L2_f5 n (fun _ => c)) * U2_f5 n (fun _ => c) := by
  have hr : ∀ h, r_auto n (fun _ => c) h = ((5 ^ n : Nat) : Int) * (c * c) := by
    intro h
    unfold r_auto
    exact intFinSum_const (c * c) (5 ^ n)
  have hL2 : L2_f5 n (fun _ => c) = ((5 ^ n : Nat) : Int) * (c * c) := by
    unfold L2_f5
    exact intFinSum_const (c * c) (5 ^ n)
  have hU2 : U2_f5 n (fun _ => c) =
      ((5 ^ n : Nat) : Int) * ((((5 ^ n : Nat) : Int) * (c * c)) *
      (((5 ^ n : Nat) : Int) * (c * c))) := by
    rw [← f5_autocorr_sq_sum_eq_U2]
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hr h])]
    exact intFinSum_const _ (5 ^ n)
  rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hr h]), intFinSum_const, hL2, hU2]
  grind

/-- **MAIN THEOREM 3 (EXACT OFF-DIAGONAL BILINEAR SPECTRAL LOWER BOUND)**:
    Conditional on any 2D spectral weight `W : Nat -> Nat -> Int` obeying:
    - total `U^3` floor `8 * 5^n * U3 <= sum_{h, g} W(h, g)^2`,
    - row `h = 0` bound `sum_g W(0, g)^2 <= 16 * 5^n * U2(f^2)`,
    - column `g = 0` identity `forall h < 5^n, W(h, 0) = 4 * r_auto(h)^2`,
    - origin `(0, 0)` identity `W(0, 0) = 4 * L2^2` (note: also implied by `hcol0`),
    we obtain the stripped off-diagonal lower bound:
    `8 * 5^n * U3 + 16 * L2^4 <= sum_{h != 0, g != 0} W(h, g)^2 + 16 * 5^n * U2(f^2) +
     16 * L2^2 * U2(f)`. -/
theorem m03_offdiag_bilinear_spectrum_floor (n : Nat) (f : Nat → Int) (W : Nat → Nat → Int)
    (U3 : Int)
    (hU3_lb : 8 * ((5 ^ n : Nat) : Int) * U3 <=
      intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n))
    (hrow0 : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
      16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x))
    (hcol0 : ∀ h, h < 5 ^ n → W h 0 = 4 * (r_auto n f h * r_auto n f h))
    (hpt00 : W 0 0 = 4 * (L2_f5 n f * L2_f5 n f)) :
    let L2 := L2_f5 n f
    8 * ((5 ^ n : Nat) : Int) * U3 + 16 * ((L2 * L2) * (L2 * L2)) <=
    intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
      (5 ^ n) +
    16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) + 16 * (L2 * L2) * U2_f5 n f := by
  intro L2
  have hstrip :=
    intFinSum_2d_cross_strip_exact (5 ^ n) (Nat.pow_pos (by omega)) (fun h g => W h g * W h g)
  have hcol_le :
      intFinSum (fun h => W h 0 * W h 0) (5 ^ n) <= 16 * (L2 * L2) * U2_f5 n f := by
    rw [intFinSum_congr (5 ^ n) (fun h hh => by rw [hcol0 h hh])]
    exact f5_autocorr_fourth_le_L2sq_U2 n f
  have h00_sq : W 0 0 * W 0 0 = 16 * ((L2 * L2) * (L2 * L2)) := by
    rw [hpt00]
    grind
  omega

/-- Minimal-hypothesis companion to Theorem 3: derives `hpt00` automatically from `hcol0`
    and `r_auto_zero_eq_L2`. -/
theorem m03_offdiag_bilinear_spectrum_floor_minimal (n : Nat) (f : Nat → Int)
    (W : Nat → Nat → Int) (U3 : Int)
    (hU3_lb : 8 * ((5 ^ n : Nat) : Int) * U3 <=
      intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n))
    (hrow0 : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
      16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x))
    (hcol0 : ∀ h, h < 5 ^ n → W h 0 = 4 * (r_auto n f h * r_auto n f h)) :
    let L2 := L2_f5 n f
    8 * ((5 ^ n : Nat) : Int) * U3 + 16 * ((L2 * L2) * (L2 * L2)) <=
    intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
      (5 ^ n) +
    16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) + 16 * (L2 * L2) * U2_f5 n f := by
  have hpt00 : W 0 0 = 4 * (L2_f5 n f * L2_f5 n f) := by
    have h0 := hcol0 0 (Nat.pow_pos (by omega))
    rw [r_auto_zero_eq_L2] at h0
    exact h0
  exact m03_offdiag_bilinear_spectrum_floor n f W U3 hU3_lb hrow0 hcol0 hpt00

/-- **MAIN THEOREM 4 (EXACT CONSTANT-1 PURE OFF-DIAGONAL 2D ADDITIVE ENERGY FLOOR)**:
    Conditional algebraic implication: whenever `0 < U3`, `4 * 5^n * U3 <= S_off`, and the
    quartic shift-coupling inequality `S_off^4 <= 256 * 5^n * L2^4 * U3 * E_add_off` hold,
    canceling `4^4 = 256` and `5^n * U3 > 0` yields `(5^n)^3 * U3^3 <= L2^4 * E_add_off`. -/
theorem m03_offdiag_pure_2d_energy_floor_const1 (n : Nat) (L2 U3 S_off E_add_off : Int)
    (hU3_pos : 0 < U3) (hS_half : 4 * ((5 ^ n : Nat) : Int) * U3 <= S_off)
    (hSC : (S_off * S_off) * (S_off * S_off) <=
           256 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2)) * U3 * E_add_off) :
    let N : Int := ((5 ^ n : Nat) : Int)
    (N * N * N) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_add_off := by
  intro N
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have h4NU_nn : 0 <= 4 * N * U3 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hN_pos)) (Int.le_of_lt hU3_pos)
  have hsq2 := Int.mul_le_mul hS_half hS_half h4NU_nn (Int.le_trans h4NU_nn hS_half)
  have hsq4 := Int.mul_le_mul hsq2 hsq2 (Int.mul_nonneg h4NU_nn h4NU_nn) (int_sq_nonneg S_off)
  have hcomb : (256 * N * U3) * ((N * N * N) * (U3 * U3 * U3)) <=
               (256 * N * U3) * (((L2 * L2) * (L2 * L2)) * E_add_off) := by grind
  have hfac_pos : 0 < 256 * N * U3 := Int.mul_pos (Int.mul_pos (by omega) hN_pos) hU3_pos
  by_cases hle : (N * N * N) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_add_off
  · exact hle
  · exfalso
    have hlt :=
      Int.mul_lt_mul_of_pos_left
        (by omega : ((L2 * L2) * (L2 * L2)) * E_add_off < (N * N * N) * (U3 * U3 * U3))
        hfac_pos
    omega

/-- End-to-end conditional coupling of Theorem 3 and Theorem 4: whenever the stripped
    row-0 and col-0 cross terms are dominated by `4 * 5^n * U3 + 16 * L2^4`, Theorem 3
    supplies the half-floor `4 * 5^n * U3 <= S_off` needed by Theorem 4. -/
theorem m03_offdiag_cross_strip_to_energy_floor (n : Nat) (f : Nat → Int)
    (W : Nat → Nat → Int) (U3 E_add_off : Int)
    (hU3_pos : 0 < U3)
    (hU3_lb : 8 * ((5 ^ n : Nat) : Int) * U3 <=
      intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n))
    (hrow0 : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
      16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x))
    (hcol0 : ∀ h, h < 5 ^ n → W h 0 = 4 * (r_auto n f h * r_auto n f h))
    (hcross : 16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) +
      16 * (L2_f5 n f * L2_f5 n f) * U2_f5 n f <=
      4 * ((5 ^ n : Nat) : Int) * U3 +
      16 * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)))
    (hSC :
      let S_off :=
        intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
          (5 ^ n)
      let L2 := L2_f5 n f
      (S_off * S_off) * (S_off * S_off) <=
      256 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2)) * U3 * E_add_off) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let L2 := L2_f5 n f
    (N * N * N) * (U3 * U3 * U3) <= ((L2 * L2) * (L2 * L2)) * E_add_off := by
  have hfloor := m03_offdiag_bilinear_spectrum_floor_minimal n f W U3 hU3_lb hrow0 hcol0
  let S_off :=
    intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n)) (5 ^ n)
  have hS_half : 4 * ((5 ^ n : Nat) : Int) * U3 <= S_off := by
    change 4 * ((5 ^ n : Nat) : Int) * U3 <=
      intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
        (5 ^ n)
    have h84 : 8 * ((5 ^ n : Nat) : Int) * U3 = 2 * (4 * ((5 ^ n : Nat) : Int) * U3) := by grind
    dsimp only at hfloor
    omega
  exact m03_offdiag_pure_2d_energy_floor_const1 n (L2_f5 n f) U3 S_off E_add_off
    hU3_pos hS_half hSC

/-! ### Part 4: Non-Vacuity & Sharpness Witnesses for Conditional Theorems 3 & 4 -/

private theorem delta0_L2 (n : Nat) :
    L2_f5 n (fun x => if x = 0 then (1 : Int) else 0) = 1 := by
  unfold L2_f5
  have hcongr : intFinSum
      (fun x => (if x = 0 then (1 : Int) else 0) * (if x = 0 then (1 : Int) else 0)) (5 ^ n) =
      intFinSum (fun x => if x = 0 then (1 : Int) else 0) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  rw [hcongr]
  exact intFinSum_indicator (fun _ => (1 : Int)) 0 (5 ^ n) (Nat.pow_pos (by omega))

private theorem delta0_r_auto (n h : Nat) (hh : h < 5 ^ n) :
    r_auto n (fun x => if x = 0 then (1 : Int) else 0) h = if h = 0 then 1 else 0 := by
  unfold r_auto
  have hcongr : intFinSum
      (fun x => (if x = 0 then (1 : Int) else 0) *
                (if f5Add n x h = 0 then (1 : Int) else 0)) (5 ^ n) =
      intFinSum (fun x => if x = 0 then (if h = 0 then (1 : Int) else 0) else 0) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro x _
    by_cases hx : x = 0
    · subst hx
      rw [f5Add_comm n 0 h, f5Add_zero_right n h hh]
      simp
    · simp [hx]
  rw [hcongr]
  exact intFinSum_indicator (fun _ => if h = 0 then (1 : Int) else 0) 0 (5 ^ n)
    (Nat.pow_pos (by omega))

private theorem delta0_U2 (n : Nat) :
    U2_f5 n (fun x => if x = 0 then (1 : Int) else 0) = 1 := by
  rw [← f5_autocorr_sq_sum_eq_U2]
  have hcongr : intFinSum
      (fun h => r_auto n (fun x => if x = 0 then (1 : Int) else 0) h *
                r_auto n (fun x => if x = 0 then (1 : Int) else 0) h) (5 ^ n) =
      intFinSum (fun h => if h = 0 then (1 : Int) else 0) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro h hh
    rw [delta0_r_auto n h hh]
    by_cases hh0 : h = 0
    · simp [hh0]
    · simp [hh0]
  rw [hcongr]
  exact intFinSum_indicator (fun _ => (1 : Int)) 0 (5 ^ n) (Nat.pow_pos (by omega))

private theorem delta0_U2_sq (n : Nat) :
    U2_f5 n (fun x =>
      (if x = 0 then (1 : Int) else 0) * (if x = 0 then (1 : Int) else 0)) = 1 := by
  have hfun : (fun x =>
      (if x = 0 then (1 : Int) else 0) * (if x = 0 then (1 : Int) else 0)) =
      (fun x => if x = 0 then (1 : Int) else 0) := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  rw [hfun]
  exact delta0_U2 n

private theorem intFinSum_nonzero_const (c : Int) (M : Nat) (hM : 0 < M) :
    intFinSum (fun i => if i = 0 then (0 : Int) else c) M = ((M : Int) - 1) * c := by
  have hpt : ∀ i, i < M → (if i = 0 then (0 : Int) else c) + (if i = 0 then c else 0) = c := by
    intro i _
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have hs := intFinSum_congr M hpt
  rw [intFinSum_add, intFinSum_indicator (fun _ => c) 0 M hM, intFinSum_const c M] at hs
  grind

/-- Parametric all-dimension non-vacuity of Theorem 3 (`m03_offdiag_bilinear_spectrum_floor`):
    for EVERY `n : Nat`, there exist `f`, `W`, and `U3 > 0` jointly satisfying all four
    hypotheses (`hU3_lb`, `hrow0`, `hcol0`, `hpt00`), with exact off-diagonal mass
    `S_off = (5^n - 1)^2` (strictly positive whenever `1 <= n`). -/
theorem nonvacuity_m03_offdiag_bilinear_spectrum_floor (n : Nat) :
    ∃ (f : Nat → Int) (W : Nat → Nat → Int) (U3 : Int),
      0 < U3 ∧
      8 * ((5 ^ n : Nat) : Int) * U3 <=
        intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n) ∧
      intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
        16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) ∧
      (∀ h, h < 5 ^ n → W h 0 = 4 * (r_auto n f h * r_auto n f h)) ∧
      W 0 0 = 4 * (L2_f5 n f * L2_f5 n f) ∧
      intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
        (5 ^ n) = (((5 ^ n : Nat) : Int) - 1) * (((5 ^ n : Nat) : Int) - 1) := by
  let f : Nat → Int := fun x => if x = 0 then 1 else 0
  let W : Nat → Nat → Int := fun h g => if h = 0 then 4 else if g = 0 then 0 else 1
  refine ⟨f, W, 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have hM : 0 < 5 ^ n := Nat.pow_pos (by omega)
    have hrow : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) = 16 * ((5 ^ n : Nat) : Int) := by
      have hcongr : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) =
          intFinSum (fun _ => (16 : Int)) (5 ^ n) := by
        apply intFinSum_congr (5 ^ n)
        intro g _
        simp [W]
      rw [hcongr, intFinSum_const]
      grind
    have hge : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
        intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n) := by
      have hpt : ∀ h, h < 5 ^ n →
          (if h = 0 then intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) else 0) <=
          intFinSum (fun g => W h g * W h g) (5 ^ n) := by
        intro h _
        by_cases hh : h = 0
        · subst hh
          simp
        · simp only [hh, ite_false]
          exact intFinSum_nonneg (5 ^ n) (fun g _ => int_sq_nonneg (W h g))
      have hm := intFinSum_mono (5 ^ n) hpt
      rw [intFinSum_indicator (fun _ => intFinSum (fun g => W 0 g * W 0 g) (5 ^ n)) 0 (5 ^ n) hM]
        at hm
      exact hm
    have hNpos : 0 < ((5 ^ n : Nat) : Int) := Int.natCast_pos.mpr hM
    omega
  · rw [delta0_U2_sq n]
    have hcongr : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) =
        intFinSum (fun _ => (16 : Int)) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro g _
      simp [W]
    rw [hcongr, intFinSum_const]
    grind
  · intro h hh
    rw [delta0_r_auto n h hh]
    by_cases hh0 : h = 0
    · simp [W, hh0]
    · simp [W, hh0]
  · rw [delta0_L2 n]
    simp [W]
  · have hM : 0 < 5 ^ n := Nat.pow_pos (by omega)
    have hinner : ∀ h, h < 5 ^ n →
        intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n) =
        if h = 0 then 0 else ((5 ^ n : Nat) : Int) - 1 := by
      intro h _
      by_cases hh : h = 0
      · subst hh
        simp only [ite_true]
        rw [intFinSum_congr (g := fun _ => (0 : Int)) (5 ^ n) (fun g _ => by simp [wOff])]
        exact intFinSum_zero (5 ^ n)
      · simp only [hh, ite_false]
        have hc : intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n) =
            intFinSum (fun g => if g = 0 then (0 : Int) else 1) (5 ^ n) := by
          apply intFinSum_congr (5 ^ n)
          intro g _
          by_cases hg : g = 0
          · simp [wOff, hh, hg]
          · simp [wOff, W, hh, hg]
        rw [hc, intFinSum_nonzero_const 1 (5 ^ n) hM]
        grind
    rw [intFinSum_congr (5 ^ n) hinner, intFinSum_nonzero_const _ (5 ^ n) hM]

/-- Concrete `F_5^1` witness for Theorem 3 using the genuine two-point indicator
    `f = 1_{0, 1}` and its exact `Z[zeta_5]` bilinear spectrum values (`W 0 0 = 16`,
    `W 0 g = 6` for `g != 0`, `W 1 g = W 4 g = 4`, `W 2 g = W 3 g = 0`), verifying all
    four hypotheses with `U3 = 8 > 0` and strictly positive off-diagonal sum `S_off = 128`. -/
theorem nonvacuity_m03_offdiag_bilinear_spectrum_floor_f5_two_point :
    let f : Nat → Int := fun x => if x = 0 ∨ x = 1 then 1 else 0
    let W : Nat → Nat → Int := fun h g =>
      if h = 0 then (if g = 0 then 16 else 6)
      else if h = 1 ∨ h = 4 then 4
      else 0
    let U3 : Int := 8
    0 < U3 ∧
    8 * ((5 ^ 1 : Nat) : Int) * U3 <=
      intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ 1)) (5 ^ 1) ∧
    intFinSum (fun g => W 0 g * W 0 g) (5 ^ 1) <=
      16 * ((5 ^ 1 : Nat) : Int) * U2_f5 1 (fun x => f x * f x) ∧
    (∀ h, h < 5 ^ 1 → W h 0 = 4 * (r_auto 1 f h * r_auto 1 f h)) ∧
    W 0 0 = 4 * (L2_f5 1 f * L2_f5 1 f) ∧
    intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ 1))
      (5 ^ 1) = 128 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro h hh
    match h with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => omega
  · decide
  · decide

/-- Universal all-dimension non-vacuity and constant-1 sharpness of Theorem 4
    (`m03_offdiag_pure_2d_energy_floor_const1`): for EVERY `n : Nat` and EVERY `U3 > 0`,
    all three hypotheses hold simultaneously and the conclusion holds with EXACT equality. -/
theorem nonvacuity_m03_offdiag_pure_2d_energy_floor_const1 (n : Nat) (U3 : Int)
    (hU3_pos : 0 < U3) :
    let N : Int := ((5 ^ n : Nat) : Int)
    ∃ L2 S_off E_add_off : Int,
      0 < U3 ∧
      4 * N * U3 <= S_off ∧
      (S_off * S_off) * (S_off * S_off) <=
        256 * N * ((L2 * L2) * (L2 * L2)) * U3 * E_add_off ∧
      (N * N * N) * (U3 * U3 * U3) = ((L2 * L2) * (L2 * L2)) * E_add_off := by
  intro N
  refine ⟨1, 4 * N * U3, (N * N * N) * (U3 * U3 * U3), hU3_pos, Int.le_refl _, ?_, ?_⟩
  · have hid : ((4 * N * U3) * (4 * N * U3)) * ((4 * N * U3) * (4 * N * U3)) =
        256 * N * ((1 * 1) * (1 * 1)) * U3 * ((N * N * N) * (U3 * U3 * U3)) := by grind
    omega
  · grind

/-- All-dimension (`1 <= n`) joint non-vacuity of the coupled Theorem 3 -> Theorem 4
    pipeline (`m03_offdiag_cross_strip_to_energy_floor`). -/
theorem nonvacuity_m03_offdiag_cross_strip_to_energy_floor (n : Nat) (hn : 1 <= n) :
    ∃ (f : Nat → Int) (W : Nat → Nat → Int) (U3 E_add_off : Int),
      0 < U3 ∧
      8 * ((5 ^ n : Nat) : Int) * U3 <=
        intFinSum (fun h => intFinSum (fun g => W h g * W h g) (5 ^ n)) (5 ^ n) ∧
      intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) <=
        16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) ∧
      (∀ h, h < 5 ^ n → W h 0 = 4 * (r_auto n f h * r_auto n f h)) ∧
      16 * ((5 ^ n : Nat) : Int) * U2_f5 n (fun x => f x * f x) +
        16 * (L2_f5 n f * L2_f5 n f) * U2_f5 n f <=
        4 * ((5 ^ n : Nat) : Int) * U3 +
        16 * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) ∧
      (let S_off :=
        intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
          (5 ^ n)
       let L2 := L2_f5 n f
       (S_off * S_off) * (S_off * S_off) <=
         256 * ((5 ^ n : Nat) : Int) * ((L2 * L2) * (L2 * L2)) * U3 * E_add_off) := by
  let f : Nat → Int := fun x => if x = 0 then 1 else 0
  let W : Nat → Nat → Int := fun h g => if h = 0 then 4 else if g = 0 then 0 else 4
  let N : Int := ((5 ^ n : Nat) : Int)
  let D : Int := (N - 1) * (N - 1)
  have hM : 0 < 5 ^ n := Nat.pow_pos (by omega)
  have h5_le_pow : 5 <= 5 ^ n := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have hk : 1 <= 5 ^ k := Nat.pow_pos (by omega)
      omega
  have hN_ge5 : 5 <= N := Int.ofNat_le.mpr h5_le_pow
  have hSoff :
      intFinSum (fun h => intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n))
        (5 ^ n) = 16 * D := by
    have hinner : ∀ h, h < 5 ^ n →
        intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n) =
        if h = 0 then 0 else 16 * (N - 1) := by
      intro h _
      by_cases hh : h = 0
      · subst hh
        simp only [ite_true]
        rw [intFinSum_congr (g := fun _ => (0 : Int)) (5 ^ n) (fun g _ => by simp [wOff])]
        exact intFinSum_zero (5 ^ n)
      · simp only [hh, ite_false]
        have hc : intFinSum (fun g => wOff (fun a b => W a b * W a b) h g) (5 ^ n) =
            intFinSum (fun g => if g = 0 then (0 : Int) else 16) (5 ^ n) := by
          apply intFinSum_congr (5 ^ n)
          intro g _
          by_cases hg : g = 0
          · simp [wOff, hh, hg]
          · simp [wOff, W, hh, hg]
        rw [hc, intFinSum_nonzero_const 16 (5 ^ n) hM]
        grind
    rw [intFinSum_congr (5 ^ n) hinner, intFinSum_nonzero_const _ (5 ^ n) hM]
    grind
  have hrow_eq : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) = 16 * N := by
    have hc : intFinSum (fun g => W 0 g * W 0 g) (5 ^ n) =
        intFinSum (fun _ => (16 : Int)) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro g _
      simp [W]
    rw [hc, intFinSum_const]
    grind
  have hcol_eq : intFinSum (fun h => W h 0 * W h 0) (5 ^ n) = 16 := by
    have hc : intFinSum (fun h => W h 0 * W h 0) (5 ^ n) =
        intFinSum (fun h => if h = 0 then (16 : Int) else 0) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro h _
      by_cases hh : h = 0
      · simp [W, hh]
      · simp [W, hh]
    rw [hc]
    exact intFinSum_indicator (fun _ => (16 : Int)) 0 (5 ^ n) hM
  refine ⟨f, W, 4, 64 * ((D * D) * (D * D)), by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have hstrip :=
      intFinSum_2d_cross_strip_exact (5 ^ n) hM (fun h g => W h g * W h g)
    have h00 : W 0 0 * W 0 0 = 16 := by simp [W]
    rw [hSoff, hrow_eq, hcol_eq, h00] at hstrip
    have hN_le_D : N <= D := by
      have hsq : 0 <= (N - 3) * (N - 3) := int_sq_nonneg (N - 3)
      have hid : D - N = (N - 3) * (N - 3) + (3 * N - 8) := by grind
      omega
    omega
  · rw [delta0_U2_sq n, hrow_eq]
    grind
  · intro h hh
    rw [delta0_r_auto n h hh]
    by_cases hh0 : h = 0
    · simp [W, hh0]
    · simp [W, hh0]
  · rw [delta0_U2_sq n, delta0_L2 n, delta0_U2 n]
    omega
  · dsimp only
    rw [hSoff, delta0_L2 n]
    have hD4_nn : 0 <= (D * D) * (D * D) := int_sq_nonneg (D * D)
    have hmul := Int.mul_le_mul_of_nonneg_right (by omega : 1 <= N) hD4_nn
    have hid1 : ((16 * D) * (16 * D)) * ((16 * D) * (16 * D)) =
        65536 * ((D * D) * (D * D)) := by grind
    have hid2 : 256 * N * ((1 * 1) * (1 * 1)) * 4 * (64 * ((D * D) * (D * D))) =
        65536 * (N * ((D * D) * (D * D))) := by grind
    rw [hid1, hid2]
    omega

end Erdos142.M03OffDiagonalCrossStrip
