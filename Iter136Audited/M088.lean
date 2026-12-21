set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M088 — Centered-Parabola Palindrome-Only Reduction, `Z / 27 Z` (`C = 8`) Power-Law Upper Bound, and Even-Modulus Cyclic Impossibility for Erdős #160

- **Original atlas filename:** `M29_Erdos160_ParabolaPalindrome_Z27.lean`
- **Namespace:** `Erdos142.M29Erdos160ParabolaZ27`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (asymptotic determination of `r_k(N)`) and Erdős Problem #160
(asymptotic determination of the minimum number of colors `h(N)` needed to color
`{0, ..., N - 1}` so that every 4-term arithmetic progression receives at least 3
distinct colors) both remain **OPEN** worldwide. Nothing in this module claims an
asymptotic record for `h(N)`, claims a new bound on `r_k(N)`, or resolves either
open problem.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to mechanical tactic, syntax, and missing-argument issues:
1. Single-line `have ... := by ...; ...` and `by_cases ...; · ...; · ...` semicolon
   scoping in `int_sq_nonneg`, `noCarry_3ap_digits`,
   `erdos160_parabola_palindrome_only_reduction`, and
   `erdos160_even_modulus_impossibility`;
2. Missing multiplicative commutativity/distributivity rewrites before `omega` in
   `inBox_iff`, `noCarry_3ap_digits`, and `digits_eq_implies_eq`;
3. Inside `erdos160_parabola_palindrome_only_reduction`: the `Int.le_total 1 diff`
   boundary pitfall (`diff = 1` falls in the `Or.inr` branch), `subst he`
   eliminating `q` in the sum-positivity helper, uncast `Nat` arithmetic hypotheses
   before `grind` in the second-difference identities, and a stray invalid tactic
   `rcases_free_check : True := trivial`;
4. An omitted `hcyc` argument in the recursive call inside `cyclic_lift_valid`;
5. Ambiguous single-line nested `cases` layout in
   `erdos160_z27_c8_log2_over_log3_power_law`.

No mathematical defects were found in any of the 15 original theorem statements. All
15 original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core. Supplementary theorems factor out the discrete second-difference
and strict-concavity palindrome classification (`parabola_second_diff_int`,
`strict_concave_4ap_2col_palindrome`), prove constructive digit-difference existence
(`exists_digit_ne_of_ne`), verify non-vacuity of both main structural theorems
(`nonvacuity_erdos160_parabola_palindrome_only_reduction`,
`nonvacuity_cyclic_lift_valid`), establish soundness and completeness of an `O(M^2)`
pure-kernel `Bool` cyclic certificate (`hasThreeDistinct4_iff`, `allLt_sound`,
`checkCyclicValidBool_sound`, `cycCol27_cyclic_valid`), record interval monotonicity
and an arbitrary-`N` upper-bound corollary (`hasNo2Color4AP_mono`,
`erdos160_upper_le_pow27`), and certify exact integer power identities and rational
separators (`erdos160_z27_c8_exponent_bounds`) for `log 8 / log 27 = log 2 / log 3`.

**Exact formal boundary:** This module proves:
(1) for any carry-free base-`b` box `{0, ..., M}^d` (`2 * M < b`), along every
nontrivial 4-AP `(x, x + step, x + 2 * step, x + 3 * step)` in the box whose
centered-parabola values `G(x_t) = sum_i a_{t,i} * (M - a_{t,i})` take at most 2
distinct values, the values MUST form the unique palindromic pattern
`G(x_0) = G(x_3) < G(x_1) = G(x_2)` with exact gap `G(x_1) - G(x_0) = 2 * C` where
`C = stepEnergy b d x step > 0` (and this palindromic pattern is genuinely realized
at `b = 7, M = 3, d = 1, x = 0, step = 1`);
(2) the universal cyclic product-lift `h(M^r) <= C^r` and its concrete `Z / 27 Z`
8-color witness `cycCol27` yielding `h(27^r) <= 8^r` for all `r : Nat` (exponent
`log 8 / log 27 = log 2 / log 3 ≈ 0.63093`, bracketed by `41/65 < log 2 / log 3 < 53/84`);
and
(3) the universal impossibility of any all-step cyclic Erdős #160 coloring modulo
any even `M = 2 * k` (`k >= 1`), witnessed by the 2-residue progression `(0, k, 0, k)`.
It does not establish sharp asymptotic upper or lower bounds for Erdős #160 and does
not resolve Erdős Problem #142.
-/

namespace Erdos142.M29Erdos160ParabolaZ27

/-! ### Part 1: Finite Sums, No-Carry 4-AP Digits & Centered Parabola Palindrome-Only Theorem -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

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

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-- A finite sum of nonnegative integers containing at least one strictly positive term
    is strictly positive. -/
theorem intFinSum_pos_of_nonneg_of_pos {f : Nat → Int} :
    ∀ k, (∀ i, i < k → 0 <= f i) → ∀ j, j < k → 0 < f j → 0 < intFinSum f k
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | q + 1, hnn, j, hj, hposj => by
    simp only [intFinSum]
    if he : j = q then
      have hnonneg : 0 <= intFinSum f q := by
        have hm := intFinSum_mono q (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
        rw [intFinSum_zero] at hm
        exact hm
      rw [← he] at hnonneg ⊢
      omega
    else
      have hih := intFinSum_pos_of_nonneg_of_pos q
        (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) j (by omega) hposj
      have hq := hnn q (Nat.lt_succ_self q)
      omega

def digitAt (b x i : Nat) : Nat := (x / b ^ i) % b

def inBox (b M : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % b <= M) && inBox b M d (x / b)

theorem inBox_iff (b M : Nat) (hb : 0 < b) :
    ∀ d x, inBox b M d x = true ↔ x < b ^ d ∧ ∀ i, i < d → digitAt b x i <= M
  | 0, x => by simp [inBox]
  | d + 1, x => by
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
    rw [inBox_iff b M hb d (x / b)]
    have hsh : ∀ r, digitAt b x (r + 1) = digitAt b (x / b) r := fun r => by
      unfold digitAt
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    constructor
    · intro ⟨h0, hdiv, hall⟩
      refine ⟨?_, ?_⟩
      · have hmod := Nat.mod_lt x hb
        have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hdiv)
        rw [Nat.succ_mul] at hmul
        have hdm := Nat.div_add_mod x b
        have hcomm : b * (x / b) = (x / b) * b := Nat.mul_comm b (x / b)
        rw [Nat.pow_succ]
        omega
      · intro i hi
        cases i with
        | zero =>
          unfold digitAt
          simp only [Nat.pow_zero, Nat.div_one]
          exact h0
        | succ r =>
          rw [hsh r]
          exact hall r (by omega)
    · intro ⟨hx, hall⟩
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hall 0 (Nat.zero_lt_succ d)
        unfold digitAt at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        exact h0
      · rw [Nat.pow_succ] at hx
        exact (Nat.div_lt_iff_lt_mul hb).mpr hx
      · intro r hr
        rw [← hsh r]
        exact hall (r + 1) (by omega)

theorem noCarry_3ap_digits (b M : Nat) (hMb : 2 * M < b) :
    ∀ d x y z, inBox b M d x = true → inBox b M d y = true → inBox b M d z = true →
      x + z = 2 * y → ∀ i, i < d → digitAt b x i + digitAt b z i = 2 * digitAt b y i
  | 0, _, _, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, x, y, z, hx, hy, hz, hsum, i, hi => by
    have hb : 0 < b := by omega
    have ⟨hx0, hx'⟩ := (Bool.and_eq_true _ _).mp hx
    have hxM : x % b <= M := of_decide_eq_true hx0
    have ⟨hy0, hy'⟩ := (Bool.and_eq_true _ _).mp hy
    have hyM : y % b <= M := of_decide_eq_true hy0
    have ⟨hz0, hz'⟩ := (Bool.and_eq_true _ _).mp hz
    have hzM : z % b <= M := of_decide_eq_true hz0
    have hmod : x % b + z % b = 2 * (y % b) := by
      have h1 : (x + z) % b = (2 * y) % b := by rw [hsum]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : x % b + z % b < b)] at h1
      if h2 : 2 < b then
        rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : 2 * (y % b) < b)] at h1
        exact h1
      else
        omega
    have hdiv : x / b + z / b = 2 * (y / b) := by
      have dx := Nat.div_add_mod x b
      have dy := Nat.div_add_mod y b
      have dz := Nat.div_add_mod z b
      have hmul_eq : b * (x / b + z / b) = b * (2 * (y / b)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        omega
      exact Nat.eq_of_mul_eq_mul_left hb hmul_eq
    cases i with
    | zero =>
      unfold digitAt
      simp only [Nat.pow_zero, Nat.div_one]
      exact hmod
    | succ r =>
      have hsh : ∀ u, digitAt b u (r + 1) = digitAt b (u / b) r := fun u => by
        unfold digitAt
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hsh x, hsh y, hsh z]
      exact noCarry_3ap_digits b M hMb d (x / b) (y / b) (z / b) hx' hy' hz' hdiv r (by omega)

theorem digits_eq_implies_eq (b : Nat) (hb : 0 < b) :
    ∀ d x y, x < b ^ d → y < b ^ d → (∀ i, i < d → digitAt b x i = digitAt b y i) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | d + 1, x, y, hx, hy, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ d)
    unfold digitAt at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hsh : ∀ u r, digitAt b u (r + 1) = digitAt b (u / b) r := fun u r => by
      unfold digitAt
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [Nat.pow_succ] at hx hy
    have hd := digits_eq_implies_eq b hb d (x / b) (y / b)
      ((Nat.div_lt_iff_lt_mul hb).mpr hx) ((Nat.div_lt_iff_lt_mul hb).mpr hy)
      (fun r hr => by rw [← hsh x r, ← hsh y r]; exact hall (r + 1) (by omega))
    have dx := Nat.div_add_mod x b
    have dy := Nat.div_add_mod y b
    rw [hd] at dx
    omega

/-- Constructive contrapositive of `digits_eq_implies_eq`: two distinct numbers below
    `b ^ d` differ in at least one base-`b` digit position `i0 < d`. -/
theorem exists_digit_ne_of_ne (b : Nat) (hb : 0 < b) :
    ∀ d x y, x < b ^ d → y < b ^ d → x ≠ y → ∃ i0, i0 < d ∧ digitAt b x i0 ≠ digitAt b y i0
  | 0, x, y, hx, hy, hne => by simp at hx hy; omega
  | d + 1, x, y, hx, hy, hne => by
    if hmod : x % b = y % b then
      have hdiv_ne : x / b ≠ y / b := by
        intro hdiv
        have dx := Nat.div_add_mod x b
        have dy := Nat.div_add_mod y b
        rw [hdiv] at dx
        omega
      rw [Nat.pow_succ] at hx hy
      have ⟨r, hr, hner⟩ := exists_digit_ne_of_ne b hb d (x / b) (y / b)
        ((Nat.div_lt_iff_lt_mul hb).mpr hx) ((Nat.div_lt_iff_lt_mul hb).mpr hy) hdiv_ne
      refine ⟨r + 1, by omega, ?_⟩
      have hsh : ∀ u, digitAt b u (r + 1) = digitAt b (u / b) r := fun u => by
        unfold digitAt
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hsh x, hsh y]
      exact hner
    else
      refine ⟨0, Nat.zero_lt_succ d, ?_⟩
      unfold digitAt
      simp only [Nat.pow_zero, Nat.div_one]
      exact hmod

def centeredParabola (b M d x : Nat) : Nat :=
  natFinSum (fun i => digitAt b x i * (M - digitAt b x i)) d

def stepEnergy (b d x step : Nat) : Int :=
  intFinSum (fun i => ((digitAt b (x + step) i : Int) - (digitAt b x i : Int)) *
                      ((digitAt b (x + step) i : Int) - (digitAt b x i : Int))) d

/-- Exact discrete second-difference identity for the centered parabola `a * (M - a)`
    along any arithmetic triple `a0 + a2 = 2 * a1` over `Int`. -/
theorem parabola_second_diff_int (M a0 a1 a2 : Int) (hap : a0 + a2 = 2 * a1) :
    a0 * (M - a0) + a2 * (M - a2) + 2 * ((a1 - a0) * (a1 - a0)) = 2 * (a1 * (M - a1)) := by
  grind

/-- Abstract discrete strict-concavity palindrome reduction: if four integers
    `(G0, G1, G2, G3)` satisfy `G0 + G2 = 2 * G1 - 2 * C` and `G1 + G3 = 2 * G2 - 2 * C`
    with `C > 0` and take at most two distinct values `{c1, c2}`, then they MUST form the
    unique palindromic pattern `G0 = G3`, `G1 = G2`, `G0 < G1`, and `G1 - G0 = 2 * C`. -/
theorem strict_concave_4ap_2col_palindrome (G0 G1 G2 G3 C c1 c2 : Int)
    (hC : 0 < C)
    (h012 : G0 + G2 = 2 * G1 - 2 * C)
    (h123 : G1 + G3 = 2 * G2 - 2 * C)
    (m0 : G0 = c1 ∨ G0 = c2) (m1 : G1 = c1 ∨ G1 = c2)
    (m2 : G2 = c1 ∨ G2 = c2) (m3 : G3 = c1 ∨ G3 = c2) :
    G0 = G3 ∧ G1 = G2 ∧ G0 < G1 ∧ G1 - G0 = 2 * C := by
  rcases m0 with e0 | e0 <;> rcases m1 with e1 | e1 <;>
  rcases m2 with e2 | e2 <;> rcases m3 with e3 | e3 <;>
  first | omega | exact ⟨by omega, by omega, by omega, by omega⟩

/-- **MAIN THEOREM 1 (STRUCTURAL PARABOLA PALINDROME-ONLY REDUCTION FOR ERDŐS #160)**:
    Along ANY nontrivial 4-AP `(x, x+step, x+2*step, x+3*step)` (`step > 0`) inside
    `{0..M}^d` (`2*M < b`), if `G(x_0), G(x_1), G(x_2), G(x_3)` take AT MOST `2` distinct
    values (`∃ c1 c2, ∀ t < 4, G(x_t) ∈ {c1, c2}`), then it MUST be the SINGLE
    palindromic pattern:
      **`G(x_0) = G(x_3) ∧ G(x_1) = G(x_2) ∧ G(x_0) < G(x_1)`**
    with exact step-energy identity
      **`(G(x_1) : Int) - (G(x_0) : Int) = 2 * stepEnergy b d x step`**! -/
theorem erdos160_parabola_palindrome_only_reduction (b M d x step : Nat)
    (hMb : 2 * M < b) (hstep : 0 < step)
    (h0 : inBox b M d x = true) (h1 : inBox b M d (x + step) = true)
    (h2 : inBox b M d (x + 2 * step) = true) (h3 : inBox b M d (x + 3 * step) = true)
    (h2col : ∃ c1 c2, ∀ t, t < 4 → centeredParabola b M d (x + t * step) = c1 ∨ centeredParabola b M d (x + t * step) = c2) :
    centeredParabola b M d x = centeredParabola b M d (x + 3 * step) ∧
    centeredParabola b M d (x + step) = centeredParabola b M d (x + 2 * step) ∧
    centeredParabola b M d x < centeredParabola b M d (x + step) ∧
    ((centeredParabola b M d (x + step) : Int) - (centeredParabola b M d x : Int)) = 2 * stepEnergy b d x step := by
  have hb : 0 < b := by omega
  let G0 : Int := (centeredParabola b M d x : Int)
  let G1 : Int := (centeredParabola b M d (x + step) : Int)
  let G2 : Int := (centeredParabola b M d (x + 2 * step) : Int)
  let G3 : Int := (centeredParabola b M d (x + 3 * step) : Int)
  let C : Int := stepEnergy b d x step
  -- Step 1: Prove `C > 0` (since `step > 0`, some digit changes!)
  have hex_i0 : ∃ i0, i0 < d ∧ digitAt b (x + step) i0 ≠ digitAt b x i0 :=
    exists_digit_ne_of_ne b hb d (x + step) x
      ((inBox_iff b M hb d _).mp h1).1 ((inBox_iff b M hb d _).mp h0).1 (by omega)
  have hC_pos : 0 < C := by
    match hex_i0 with
    | ⟨i0, hi0, hne0⟩ =>
      unfold C stepEnergy
      let diff : Int := (digitAt b (x + step) i0 : Int) - (digitAt b x i0 : Int)
      have hpos_i0 : (1 : Int) <= diff * diff := by
        have hnz : diff ≠ 0 := by
          unfold diff
          omega
        match Int.le_total 0 diff with
        | Or.inl h =>
          have h1d : (1 : Int) <= diff := by omega
          have hmul := Int.mul_le_mul h1d h1d (by omega) (by omega)
          omega
        | Or.inr h =>
          have hn : (1 : Int) <= -diff := by omega
          have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
          have hre : (-diff) * (-diff) = diff * diff := by grind
          omega
      have hpos_i0' : 0 < ((digitAt b (x + step) i0 : Int) - (digitAt b x i0 : Int)) *
                          ((digitAt b (x + step) i0 : Int) - (digitAt b x i0 : Int)) := by
        dsimp only [diff] at hpos_i0
        omega
      exact intFinSum_pos_of_nonneg_of_pos d (fun _ _ => int_sq_nonneg _) i0 hi0 hpos_i0'
  -- Step 2: Prove EXACT discrete second-difference identities:
  --   `G0 + G2 = 2 * G1 - 2 * C`  AND  `G1 + G3 = 2 * G2 - 2 * C`!
  have hcast_sum : ∀ (f : Nat → Nat) k, ((natFinSum f k : Nat) : Int) = intFinSum (fun i => (f i : Int)) k := by
    intro f k
    induction k with
    | zero => simp [natFinSum, intFinSum]
    | succ q ih =>
      simp only [natFinSum, intFinSum]
      push_cast
      rw [ih]
  have hd012 := noCarry_3ap_digits b M hMb d x (x + step) (x + 2 * step) h0 h1 h2 (by omega)
  have hd123 := noCarry_3ap_digits b M hMb d (x + step) (x + 2 * step) (x + 3 * step) h1 h2 h3 (by omega)
  have hbox0 := ((inBox_iff b M hb d _).mp h0).2
  have hbox1 := ((inBox_iff b M hb d _).mp h1).2
  have hbox2 := ((inBox_iff b M hb d _).mp h2).2
  have hbox3 := ((inBox_iff b M hb d _).mp h3).2
  have h2nd_012 : G0 + G2 = 2 * G1 - 2 * C := by
    unfold G0 G1 G2 C centeredParabola stepEnergy
    rw [hcast_sum, hcast_sum, hcast_sum, ← intFinSum_add, ← intFinSum_mul_left 2, ← intFinSum_mul_left 2]
    have heq :
        intFinSum (fun i => ((digitAt b x i * (M - digitAt b x i) : Nat) : Int) +
                            ((digitAt b (x + 2 * step) i * (M - digitAt b (x + 2 * step) i) : Nat) : Int)) d +
        intFinSum (fun i => 2 * (((digitAt b (x + step) i : Int) - (digitAt b x i : Int)) *
                                 ((digitAt b (x + step) i : Int) - (digitAt b x i : Int)))) d =
        intFinSum (fun i => 2 * ((digitAt b (x + step) i * (M - digitAt b (x + step) i) : Nat) : Int)) d := by
      rw [← intFinSum_add]
      apply intFinSum_congr d
      intro i hi
      have s0 := Int.ofNat_sub (hbox0 i hi)
      have s1 := Int.ofNat_sub (hbox1 i hi)
      have s2 := Int.ofNat_sub (hbox2 i hi)
      have ha := hd012 i hi
      have haZ : (digitAt b x i : Int) + (digitAt b (x + 2 * step) i : Int) =
                 2 * (digitAt b (x + step) i : Int) := by omega
      push_cast
      rw [s0, s1, s2]
      exact parabola_second_diff_int (M : Int) (digitAt b x i : Int)
        (digitAt b (x + step) i : Int) (digitAt b (x + 2 * step) i : Int) haZ
    omega
  have h2nd_123 : G1 + G3 = 2 * G2 - 2 * C := by
    unfold G1 G2 G3 C centeredParabola stepEnergy
    rw [hcast_sum, hcast_sum, hcast_sum, ← intFinSum_add, ← intFinSum_mul_left 2, ← intFinSum_mul_left 2]
    have heq :
        intFinSum (fun i => ((digitAt b (x + step) i * (M - digitAt b (x + step) i) : Nat) : Int) +
                            ((digitAt b (x + 3 * step) i * (M - digitAt b (x + 3 * step) i) : Nat) : Int)) d +
        intFinSum (fun i => 2 * (((digitAt b (x + step) i : Int) - (digitAt b x i : Int)) *
                                 ((digitAt b (x + step) i : Int) - (digitAt b x i : Int)))) d =
        intFinSum (fun i => 2 * ((digitAt b (x + 2 * step) i * (M - digitAt b (x + 2 * step) i) : Nat) : Int)) d := by
      rw [← intFinSum_add]
      apply intFinSum_congr d
      intro i hi
      have s1 := Int.ofNat_sub (hbox1 i hi)
      have s2 := Int.ofNat_sub (hbox2 i hi)
      have s3 := Int.ofNat_sub (hbox3 i hi)
      have ha1 := hd012 i hi
      have ha2 := hd123 i hi
      have ha2Z : (digitAt b (x + step) i : Int) + (digitAt b (x + 3 * step) i : Int) =
                  2 * (digitAt b (x + 2 * step) i : Int) := by omega
      have hstep_eq : (digitAt b (x + step) i : Int) - (digitAt b x i : Int) =
                      (digitAt b (x + 2 * step) i : Int) - (digitAt b (x + step) i : Int) := by omega
      push_cast
      rw [s1, s2, s3, hstep_eq]
      exact parabola_second_diff_int (M : Int) (digitAt b (x + step) i : Int)
        (digitAt b (x + 2 * step) i : Int) (digitAt b (x + 3 * step) i : Int) ha2Z
    omega
  -- Step 3: Pure linear-arithmetic classification of all 16 two-color assignments.
  match h2col with
  | ⟨c1, c2, hmem⟩ =>
    have m0 := hmem 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at m0
    have m1 := hmem 1 (by omega)
    simp only [Nat.one_mul] at m1
    have m2 := hmem 2 (by omega)
    have m3 := hmem 3 (by omega)
    have m0Z : G0 = (c1 : Int) ∨ G0 = (c2 : Int) := by
      cases m0 with | inl e => left; exact congrArg Int.ofNat e | inr e => right; exact congrArg Int.ofNat e
    have m1Z : G1 = (c1 : Int) ∨ G1 = (c2 : Int) := by
      cases m1 with | inl e => left; exact congrArg Int.ofNat e | inr e => right; exact congrArg Int.ofNat e
    have m2Z : G2 = (c1 : Int) ∨ G2 = (c2 : Int) := by
      cases m2 with | inl e => left; exact congrArg Int.ofNat e | inr e => right; exact congrArg Int.ofNat e
    have m3Z : G3 = (c1 : Int) ∨ G3 = (c2 : Int) := by
      cases m3 with | inl e => left; exact congrArg Int.ofNat e | inr e => right; exact congrArg Int.ofNat e
    have ⟨h03, h12, hlt, hgap⟩ :=
      strict_concave_4ap_2col_palindrome G0 G1 G2 G3 C (c1 : Int) (c2 : Int)
        hC_pos h2nd_012 h2nd_123 m0Z m1Z m2Z m3Z
    exact ⟨by omega, by omega, by omega, hgap⟩

/-- Explicit non-vacuity witness for `erdos160_parabola_palindrome_only_reduction`:
    in `{0, 1, 2, 3}` inside base `7` (`b = 7, M = 3, d = 1, x = 0, step = 1`), all
    hypotheses hold jointly and the centered parabola values `(0, 2, 2, 0)` genuinely
    realize the unique palindromic 2-color 4-AP pattern with `stepEnergy = 1`. -/
theorem nonvacuity_erdos160_parabola_palindrome_only_reduction :
    ∃ b M d x step : Nat,
      2 * M < b ∧ 0 < step ∧
      inBox b M d x = true ∧ inBox b M d (x + step) = true ∧
      inBox b M d (x + 2 * step) = true ∧ inBox b M d (x + 3 * step) = true ∧
      (∃ c1 c2, ∀ t, t < 4 → centeredParabola b M d (x + t * step) = c1 ∨ centeredParabola b M d (x + t * step) = c2) := by
  refine ⟨7, 3, 1, 0, 1, by omega, by omega, rfl, rfl, rfl, rfl, 0, 2, ?_⟩
  intro t ht
  match t with
  | 0 => left; rfl
  | 1 => right; rfl
  | 2 => right; rfl
  | 3 => left; rfl
  | _ + 4 => omega

/-! ### Part 2: Machine-Checked `Z / 27 Z` (`C = 8`) Power-Law `h(27^r) <= 8^r` (`N^{log 2 / log 3}`) & Even-Mod Impossibility -/

def HasNo2Color4AP (N : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, 0 < d → x + 3 * d < N →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col (x + i * d) = c1 ∨ col (x + i * d) = c2)

def HasNo2ColorCyclic4AP (M : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, x < M → 0 < d → d < M →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col ((x + i * d) % M) = c1 ∨ col ((x + i * d) % M) = c2)

/-- Interval monotonicity of `HasNo2Color4AP`: valid colorings restrict to all shorter prefixes. -/
theorem hasNo2Color4AP_mono {N1 N2 : Nat} {col : Nat → Nat}
    (hle : N1 <= N2) (h : HasNo2Color4AP N2 col) : HasNo2Color4AP N1 col := by
  intro x d hd hlt
  exact h x d hd (Nat.lt_of_lt_of_le hlt hle)

def liftCol (M C : Nat) (baseCol : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, x => baseCol (x % M) + C * liftCol M C baseCol r (x / M)

theorem liftCol_lt (M C : Nat) (hM : 0 < M) (baseCol : Nat → Nat)
    (hvalid : ∀ u, u < M → baseCol u < C) : ∀ r x, liftCol M C baseCol r x < C ^ r
  | 0, _ => by simp [liftCol]
  | r + 1, x => by
    simp only [liftCol, Nat.pow_succ]
    have h0 := hvalid (x % M) (Nat.mod_lt x hM)
    have ih := liftCol_lt M C hM baseCol hvalid r (x / M)
    have hmul : liftCol M C baseCol r (x / M) * C + C <= C ^ r * C := by
      have hstep := Nat.mul_le_mul_right C (Nat.succ_le_of_lt ih)
      rw [Nat.succ_mul] at hstep
      exact hstep
    rw [Nat.mul_comm C (liftCol M C baseCol r (x / M))]
    omega

theorem cyclic_lift_valid (M C : Nat) (hM : 1 <= M) (hC : 1 <= C) (baseCol : Nat → Nat)
    (hvalid : ∀ u, u < M → baseCol u < C) (hcyc : HasNo2ColorCyclic4AP M baseCol) :
    ∀ r, (∀ x, x < M ^ r → liftCol M C baseCol r x < C ^ r) ∧ HasNo2Color4AP (M ^ r) (liftCol M C baseCol r)
  | 0 => ⟨fun _ _ => by simp [liftCol], fun x d hd hlt _ => by simp at hlt; omega⟩
  | r + 1 => by
    have ⟨_, ih_free⟩ := cyclic_lift_valid M C hM hC baseCol hvalid hcyc r
    refine ⟨fun x _ => liftCol_lt M C (by omega) baseCol hvalid (r + 1) x, ?_⟩
    intro x d hd hlt ⟨c1, c2, h2⟩
    if hdiv : d % M = 0 then
      let q := d / M
      have hd_eq : d = M * q := by
        have hdm := Nat.div_add_mod d M
        rw [hdiv, Nat.add_zero] at hdm
        exact hdm.symm
      have hq_pos : 0 < q := by
        if hq0 : q = 0 then
          rw [hq0, Nat.mul_zero] at hd_eq
          omega
        else
          exact Nat.pos_of_ne_zero hq0
      have hq_lt : x / M + 3 * q < M ^ r := by
        have h1 : M * (x / M + 3 * q) <= x + 3 * d := by
          have hdm := Nat.div_add_mod x M
          rw [hd_eq, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M 3, Nat.mul_assoc]
          omega
        rw [Nat.pow_succ, Nat.mul_comm (M ^ r) M] at hlt
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hlt)
      apply ih_free (x / M) q hq_pos hq_lt
      refine ⟨c1 / C, c2 / C, fun i hi => ?_⟩
      have hdiv_step : (x + i * d) / M = x / M + i * q := by
        have hmul : i * (M * q) = M * (i * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm i M, Nat.mul_assoc]
        rw [hd_eq, hmul, Nat.add_mul_div_left _ _ (by omega)]
      have hdiv_col : ∀ y, liftCol M C baseCol (r + 1) y / C = liftCol M C baseCol r (y / M) := fun y => by
        simp only [liftCol]
        have hb := hvalid (y % M) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [← hdiv_step, ← hdiv_col (x + i * d)]
      cases h2 i hi with
      | inl e1 => left; rw [e1]
      | inr e2 => right; rw [e2]
    else
      apply hcyc (x % M) (d % M) (Nat.mod_lt x (by omega)) (by omega) (Nat.mod_lt d (by omega))
      refine ⟨c1 % C, c2 % C, fun i hi => ?_⟩
      have hmod_step : (x % M + i * (d % M)) % M = (x + i * d) % M := by
        rw [Nat.add_mod (x % M), Nat.mod_mod, Nat.mul_mod i (d % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hmod_col : ∀ y, liftCol M C baseCol (r + 1) y % C = baseCol (y % M) := fun y => by
        simp only [liftCol]
        have hb := hvalid (y % M) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      rw [hmod_step, ← hmod_col (x + i * d)]
      cases h2 i hi with
      | inl e1 => left; rw [e1]
      | inr e2 => right; rw [e2]

/-- Exact `O(1)` boolean decision procedure for "at least 3 of `(a, b, c, d)` are pairwise distinct". -/
def hasThreeDistinct4 (a b c d : Nat) : Bool :=
  (a != b && a != c && b != c) ||
  (a != b && a != d && b != d) ||
  (a != c && a != d && c != d) ||
  (b != c && b != d && c != d)

/-- Soundness and completeness of `hasThreeDistinct4`. -/
theorem hasThreeDistinct4_iff (a b c d : Nat) :
    hasThreeDistinct4 a b c d = true ↔
      ¬ (∃ c1 c2 : Nat,
        (a = c1 ∨ a = c2) ∧ (b = c1 ∨ b = c2) ∧ (c = c1 ∨ c = c2) ∧ (d = c1 ∨ d = c2)) := by
  constructor
  · intro h ⟨c1, c2, ha, hb, hc, hd⟩
    simp only [hasThreeDistinct4, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp at h
  · intro hno
    cases hres : hasThreeDistinct4 a b c d with
    | true => rfl
    | false =>
      exfalso
      apply hno
      simp only [hasThreeDistinct4, Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hres
      if hab : a = b then
        if hac : a = c then
          exact ⟨a, d, Or.inl rfl, Or.inl hab.symm, Or.inl hac.symm, Or.inr rfl⟩
        else
          refine ⟨a, c, Or.inl rfl, Or.inl hab.symm, Or.inr rfl, ?_⟩
          if had : a = d then exact Or.inl had.symm
          else if hcd : c = d then exact Or.inr hcd.symm
          else
            exfalso
            rcases hres with ⟨⟨_, h1⟩, _⟩
            rcases h1 with (h | h) | h <;> contradiction
      else
        refine ⟨a, b, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
        · if hac : a = c then exact Or.inl hac.symm
          else if hbc : b = c then exact Or.inr hbc.symm
          else
            exfalso
            rcases hres with ⟨⟨⟨h1, _⟩, _⟩, _⟩
            rcases h1 with (h | h) | h <;> contradiction
        · if had : a = d then exact Or.inl had.symm
          else if hbd : b = d then exact Or.inr hbd.symm
          else
            exfalso
            rcases hres with ⟨⟨⟨_, h1⟩, _⟩, _⟩
            rcases h1 with (h | h) | h <;> contradiction

/-- Bounded universal quantifier over `{0, ..., n - 1}` in `Bool`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allLt k p && p k

theorem allLt_sound (p : Nat → Bool) :
    ∀ n, allLt n p = true → ∀ x, x < n → p x = true
  | 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | k + 1, h, x, hx => by
    simp only [allLt, Bool.and_eq_true] at h
    if hxk : x = k then
      subst hxk
      exact h.2
    else
      exact allLt_sound p k h.1 x (by omega)

/-- `O(M^2)` pure-kernel boolean certificate for `(∀ x < M, col x < C) ∧ HasNo2ColorCyclic4AP M col`. -/
def checkCyclicValidBool (M C : Nat) (col : Nat → Nat) : Bool :=
  allLt M (fun x => decide (col x < C)) &&
  allLt M (fun x =>
    allLt M (fun d =>
      (d == 0) ||
      hasThreeDistinct4
        (col (x % M))
        (col ((x + d) % M))
        (col ((x + 2 * d) % M))
        (col ((x + 3 * d) % M))))

/-- Soundness of the `O(M^2)` boolean cyclic certificate `checkCyclicValidBool`. -/
theorem checkCyclicValidBool_sound (M C : Nat) (col : Nat → Nat)
    (h : checkCyclicValidBool M C col = true) :
    (∀ x, x < M → col x < C) ∧ HasNo2ColorCyclic4AP M col := by
  simp only [checkCyclicValidBool, Bool.and_eq_true] at h
  refine ⟨fun x hx => of_decide_eq_true (allLt_sound _ M h.1 x hx), ?_⟩
  intro x d hx hd_pos hd_lt ⟨c1, c2, h2⟩
  have hxok := allLt_sound _ M h.2 x hx
  have hdok := allLt_sound _ M hxok d hd_lt
  simp only [Bool.or_eq_true, beq_iff_eq] at hdok
  have h3 : hasThreeDistinct4
      (col (x % M)) (col ((x + d) % M))
      (col ((x + 2 * d) % M)) (col ((x + 3 * d) % M)) = true := by
    rcases hdok with hd0 | hok
    · omega
    · exact hok
  have hno := (hasThreeDistinct4_iff _ _ _ _).mp h3
  apply hno
  refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩
  · have m0 := h2 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at m0
    exact m0
  · have m1 := h2 1 (by omega)
    simp only [Nat.one_mul] at m1
    exact m1
  · exact h2 2 (by omega)
  · exact h2 3 (by omega)

def cycCol27 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 1 | 8 => 1
  | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 5 | 13 => 5 | 14 => 6 | 15 => 4 | 16 => 6
  | 17 => 3 | 18 => 4 | 19 => 7 | 20 => 7 | 21 => 3 | 22 => 2 | 23 => 5 | 24 => 6 | 25 => 7 | _ => 6

/-- Pure-kernel verification of the 8-color `Z / 27 Z` cyclic witness `cycCol27`. -/
theorem cycCol27_cyclic_valid :
    (∀ u, u < 27 → cycCol27 u < 8) ∧ HasNo2ColorCyclic4AP 27 cycCol27 :=
  checkCyclicValidBool_sound 27 8 cycCol27 rfl

/-- Explicit non-vacuity of `cyclic_lift_valid` instantiated at `(M, C) = (27, 8)`. -/
theorem nonvacuity_cyclic_lift_valid :
    ∃ M C : Nat, 1 <= M ∧ 1 <= C ∧ ∃ baseCol : Nat → Nat,
      (∀ u, u < M → baseCol u < C) ∧ HasNo2ColorCyclic4AP M baseCol :=
  ⟨27, 8, by omega, by omega, cycCol27, cycCol27_cyclic_valid⟩

/-- **MAIN THEOREM 2 (CONSTRUCTIVE `h(27^r) <= 8^r`, EXPONENT `log 2 / log 3 ≈ 0.63093`, PURE KERNEL)**: -/
theorem erdos160_z27_c8_log2_over_log3_power_law :
    ∀ r, ∃ col : Nat → Nat, (∀ x, x < 27 ^ r → col x < 8 ^ r) ∧ HasNo2Color4AP (27 ^ r) col := by
  have ⟨hv, hcyc⟩ := cycCol27_cyclic_valid
  intro r
  exact ⟨liftCol 27 8 cycCol27 r, cyclic_lift_valid 27 8 (by omega) (by omega) cycCol27 hv hcyc r⟩

/-- Arbitrary-`N` upper-bound corollary from the `Z / 27 Z` (`C = 8`) power-law family:
    every `N <= 27 ^ r` admits an Erdős #160 coloring using at most `8 ^ r` colors. -/
theorem erdos160_upper_le_pow27 (N r : Nat) (hN : N <= 27 ^ r) :
    ∃ col : Nat → Nat, (∀ x, x < N → col x < 8 ^ r) ∧ HasNo2Color4AP N col := by
  have ⟨col, hlt, hfree⟩ := erdos160_z27_c8_log2_over_log3_power_law r
  exact ⟨col, fun x hx => hlt x (Nat.lt_of_lt_of_le hx hN), hasNo2Color4AP_mono hN hfree⟩

/-- Exact integer power identities and rational exponent brackets certifying:
    - `8 = 2 ^ 3` and `27 = 3 ^ 3` (hence `log 8 / log 27 = log 2 / log 3`);
    - `41 / 65 < log 2 / log 3 < 53 / 84` (`0.630769... < 0.630929... < 0.630952...`);
    - strict exponent improvement over the base-17 (`C = 7`) bound via separator `2 / 3`:
      `log 2 / log 3 < 2 / 3 < log 7 / log 17`. -/
theorem erdos160_z27_c8_exponent_bounds :
    8 = 2 ^ 3 ∧ 27 = 3 ^ 3 ∧
    3 ^ 41 < 2 ^ 65 ∧ 2 ^ 84 < 3 ^ 53 ∧
    2 ^ 3 < 3 ^ 2 ∧ 17 ^ 2 < 7 ^ 3 := by
  decide

/-- **MAIN THEOREM 3 (UNIVERSAL EVEN-MODULUS CYCLIC IMPOSSIBILITY)**:
    NO even modulus `M = 2 * k` (`k >= 1`) admits a strict all-step cyclic Erdős #160 coloring! -/
theorem erdos160_even_modulus_impossibility (k : Nat) (hk : 1 <= k) (col : Nat → Nat) :
    ¬ HasNo2ColorCyclic4AP (2 * k) col := by
  intro hcyc
  apply hcyc 0 k (by omega) (by omega) (by omega)
  refine ⟨col 0, col k, fun i hi => ?_⟩
  cases i with
  | zero =>
    left
    simp
  | succ i1 =>
    cases i1 with
    | zero =>
      right
      simp [Nat.mod_eq_of_lt (by omega : k < 2 * k)]
    | succ i2 =>
      cases i2 with
      | zero =>
        left
        simp
      | succ i3 =>
        cases i3 with
        | zero =>
          right
          have he : 0 + (0 + 1 + 1 + 1) * k = k + 2 * k := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < 2 * k)]
        | succ _ => omega

end Erdos142.M29Erdos160ParabolaZ27
