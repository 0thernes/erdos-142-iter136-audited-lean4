set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M083 — Centered-Parabola Behrend Construction with Exact Chebyshev Variance Concentration

- **Original atlas filename:** `M11_Behrend_Chebyshev_Elkin_Core.lean`
- **Namespace:** `Erdos142.M11BehrendChebyshevElkin`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic-script syntax and rewriting defects (one-line `by ...; ...`
tactic precedence bugs, looping `simp` in base-split zero cases, over-unfolding of
recursive `boxSum`/`encodeBox` definitions, nonlinear `omega` goals, and `Int.le_total 1`
case-split pitfalls). No mathematical defects were found in any of the 26 original
theorem statements. All 26 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, accompanied by five supplementary theorems
giving the exact closed-form first and second central moments of `paraG M`
(`coordS1_paraG_exact`, `coordV1_paraG_exact`), explicit nonvacuity of the Chebyshev
hypothesis (`nonvacuity_m11_elkin_chebyshev`, `nonvacuity_m11_elkin_chebyshev_exists`),
and an unconditional Chebyshev-concentrated Behrend corollary
(`m11_elkin_chebyshev_unconditional`).

**Exact formal boundary:** This module machine-checks (1) finite-sum combinatorics over
`Nat` and `Int` including base-`b` sum splitting; (2) the exact zero-mean and
independent-coordinate variance identities on `{0 .. M}^d`,
`∑_{u < (M+1)^d} ((M+1) * boxSum M g d u - d * S1)^2 = d * (M+1)^(d-1) * V1`;
(3) the exact integer Chebyshev half-mass window bound whenever
`2 * d * V1 <= (M+1)^3 * L^2`; (4) carry-free base-`(2*M+1)` encoding of `{0 .. M}^d`
and strict concavity of `centeredParabola`, proving every shell `R` is 3-AP-free;
(5) the Chebyshev-concentrated Behrend lower bound
`(M+1)^d <= 2 * (2*L + 1) * |A|` inside `{0 .. (2*M+1)^d - 1}`; and (6) the exact
coordinate variance identity
`180 * coordV1 M (paraG M) = (M+1)^3 * (M-1) * M * (M+2) * (M+3)`, confirming the
`L = Θ(√d · M^2)` shell-window scaling for all `d >= 1, M >= 1`. It does not formalize
real-analytic parameter optimization yielding `N * exp(-c * sqrt(log N))`, does not
formalize Elkin's full geometric annulus construction (with positive `(log N)^(1/4)`
factor), and does not resolve Erdős Problem #142.
-/

namespace Erdos142.M11BehrendChebyshevElkin

/-! ### Part 1: Finite Sums over `Nat` & `Int` + Exact Product-Box Variance Identity -/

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

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k,
        natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → natFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [natFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : natFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc natFinSum (fun i => if i = M then g i else 0) M
            = natFinSum (fun _ => 0) M := natFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := natFinSum_zero M
      simp [hz]
    · simp [heq, natFinSum_indicator g x0 M (by omega)]

theorem natFinSum_base_split (b : Nat) (hb : 0 < b) (f : Nat → Nat) :
    ∀ m, natFinSum f (b * m) = natFinSum (fun r => natFinSum (fun q => f (r + b * q)) m) b
  | 0 => by
    simp only [Nat.mul_zero, natFinSum]
    rw [natFinSum_zero]
  | m + 1 => by
    have hsplit : ∀ k, natFinSum f (b * m + k) =
        natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ r ihr =>
        have he : b * m + (r + 1) = (b * m + r) + 1 := by omega
        rw [he]
        simp only [natFinSum]
        rw [ihr, Nat.add_comm r (b * m)]
        omega
    rw [Nat.mul_succ, hsplit b, natFinSum_base_split b hb f m]
    rw [← natFinSum_add (fun r => natFinSum (fun q => f (r + b * q)) m)
                        (fun r => f (r + b * m)) b]
    apply natFinSum_congr b
    intro r _
    simp [natFinSum]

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

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_base_split (b : Nat) (hb : 0 < b) (f : Nat → Int) :
    ∀ m, intFinSum f (b * m) = intFinSum (fun r => intFinSum (fun q => f (r + b * q)) m) b
  | 0 => by
    simp only [Nat.mul_zero, intFinSum]
    rw [intFinSum_zero]
  | m + 1 => by
    have hsplit : ∀ k, intFinSum f (b * m + k) =
        intFinSum f (b * m) + intFinSum (fun r => f (r + b * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : b * m + (r + 1) = (b * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (b * m)]
        omega
    rw [Nat.mul_succ, hsplit b, intFinSum_base_split b hb f m]
    rw [← intFinSum_add (fun r => intFinSum (fun q => f (r + b * q)) m)
                        (fun r => f (r + b * m)) b]
    apply intFinSum_congr b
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

/-! ### Part 2: Exact Product-Box Mean & Independent-Coordinate Variance Identity -/

def boxSum (M : Nat) (g : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | d + 1, u => g (u % (M + 1)) + boxSum M g d (u / (M + 1))

private theorem boxSum_succ (M : Nat) (g : Nat → Int) (d u : Nat) :
    boxSum M g (d + 1) u = g (u % (M + 1)) + boxSum M g d (u / (M + 1)) := rfl

def coordS1 (M : Nat) (g : Nat → Int) : Int := intFinSum g (M + 1)

def coordV1 (M : Nat) (g : Nat → Int) : Int :=
  intFinSum
    (fun a =>
      (((M + 1 : Nat) : Int) * g a - coordS1 M g) *
      (((M + 1 : Nat) : Int) * g a - coordS1 M g))
    (M + 1)

theorem box_centered_mean_zero (M : Nat) (g : Nat → Int) :
    ∀ d, intFinSum (fun u => ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g)
           ((M + 1) ^ d) = 0
  | 0 => by simp [boxSum, intFinSum]
  | d + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, intFinSum_base_split (M + 1) (by omega)]
    have h1 : ∀ a, a < M + 1 →
        intFinSum
          (fun q => ((M + 1 : Nat) : Int) * boxSum M g (d + 1) (a + (M + 1) * q) -
                    ((d + 1 : Nat) : Int) * coordS1 M g)
          ((M + 1) ^ d) =
        (((M + 1) ^ d : Nat) : Int) * (((M + 1 : Nat) : Int) * g a - coordS1 M g) := by
      intro a ha
      have hcon : ∀ q, q < (M + 1) ^ d →
          ((M + 1 : Nat) : Int) * boxSum M g (d + 1) (a + (M + 1) * q) -
            ((d + 1 : Nat) : Int) * coordS1 M g =
          (((M + 1 : Nat) : Int) * g a - coordS1 M g) +
          (((M + 1 : Nat) : Int) * boxSum M g d q - (d : Int) * coordS1 M g) := by
        intro q _
        rw [boxSum_succ]
        have hm : (a + (M + 1) * q) % (M + 1) = a := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hd : (a + (M + 1) * q) / (M + 1) = q := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
        rw [hm, hd]
        grind
      rw [intFinSum_congr ((M + 1) ^ d) hcon, intFinSum_add, intFinSum_const,
          box_centered_mean_zero M g d, Int.add_zero]
    rw [intFinSum_congr (M + 1) h1, intFinSum_mul_left]
    have hsub : intFinSum (fun a => ((M + 1 : Nat) : Int) * g a - coordS1 M g) (M + 1) = 0 := by
      rw [intFinSum_congr (M + 1)
            (fun a _ => by grind :
              ∀ a, a < M + 1 →
                ((M + 1 : Nat) : Int) * g a - coordS1 M g =
                ((M + 1 : Nat) : Int) * g a + (-coordS1 M g)),
          intFinSum_add, intFinSum_mul_left, intFinSum_const]
      unfold coordS1
      grind
    rw [hsub, Int.mul_zero]

/-- **MAIN M11 THEOREM 1 (EXACT INDEPENDENT-COORDINATE BOX VARIANCE IDENTITY)**:
    For EVERY `d >= 1`, EVERY `M : Nat`, and EVERY `g : Nat → Int`:
      `∑_{u < (M+1)^d} ((M+1) * boxSum M g d u - d * S1)^2 = d * (M+1)^(d-1) * V1`. -/
theorem box_centered_variance_exact (M : Nat) (g : Nat → Int) :
    ∀ d, 1 <= d →
      intFinSum
        (fun u =>
          (((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g) *
          (((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g))
        ((M + 1) ^ d) =
      (d : Int) * (((M + 1) ^ (d - 1) : Nat) : Int) * coordV1 M g
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Int.ofNat_one, Int.one_mul, Int.mul_one]
    unfold coordV1
    apply intFinSum_congr (M + 1)
    intro a ha
    rw [boxSum_succ]
    simp only [boxSum, Nat.mod_eq_of_lt ha, Int.add_zero]
  | d + 2, _ => by
    have ih := box_centered_variance_exact M g (d + 1) (by omega)
    rw [Nat.pow_succ (M + 1) (d + 1), Nat.mul_comm, intFinSum_base_split (M + 1) (by omega)]
    let ca : Nat → Int := fun a => ((M + 1 : Nat) : Int) * g a - coordS1 M g
    let cq : Nat → Int := fun q =>
      ((M + 1 : Nat) : Int) * boxSum M g (d + 1) q - ((d + 1 : Nat) : Int) * coordS1 M g
    have h1 : ∀ a, a < M + 1 →
        intFinSum
          (fun q =>
            (((M + 1 : Nat) : Int) * boxSum M g (d + 2) (a + (M + 1) * q) -
              ((d + 2 : Nat) : Int) * coordS1 M g) *
            (((M + 1 : Nat) : Int) * boxSum M g (d + 2) (a + (M + 1) * q) -
              ((d + 2 : Nat) : Int) * coordS1 M g))
          ((M + 1) ^ (d + 1)) =
        (((M + 1) ^ (d + 1) : Nat) : Int) * (ca a * ca a) +
        (((d + 1 : Nat) : Int) * (((M + 1) ^ d : Nat) : Int) * coordV1 M g) := by
      intro a ha
      have hcon : ∀ q, q < (M + 1) ^ (d + 1) →
          (((M + 1 : Nat) : Int) * boxSum M g (d + 2) (a + (M + 1) * q) -
            ((d + 2 : Nat) : Int) * coordS1 M g) *
          (((M + 1 : Nat) : Int) * boxSum M g (d + 2) (a + (M + 1) * q) -
            ((d + 2 : Nat) : Int) * coordS1 M g) =
          (ca a * ca a) + (2 * ca a) * cq q + (cq q * cq q) := by
        intro q _
        dsimp only [ca, cq]
        rw [boxSum_succ]
        have hm : (a + (M + 1) * q) % (M + 1) = a := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hd : (a + (M + 1) * q) / (M + 1) = q := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
        rw [hm, hd]
        grind
      rw [intFinSum_congr ((M + 1) ^ (d + 1)) hcon, intFinSum_add, intFinSum_add,
          intFinSum_const, intFinSum_mul_left]
      have hmz : intFinSum cq ((M + 1) ^ (d + 1)) = 0 := box_centered_mean_zero M g (d + 1)
      have hvq : intFinSum (fun q => cq q * cq q) ((M + 1) ^ (d + 1)) =
          ((d + 1 : Nat) : Int) * (((M + 1) ^ d : Nat) : Int) * coordV1 M g := ih
      rw [hmz, hvq]
      grind
    rw [intFinSum_congr (M + 1) h1, intFinSum_add, intFinSum_mul_left, intFinSum_const]
    have hV : intFinSum (fun a => ca a * ca a) (M + 1) = coordV1 M g := rfl
    rw [hV]
    have hp : (((M + 1) ^ (d + 2 - 1) : Nat) : Int) =
        ((M + 1 : Nat) : Int) * (((M + 1) ^ d : Nat) : Int) := by
      have he : d + 2 - 1 = d + 1 := by omega
      rw [he, Nat.pow_succ, Int.natCast_mul]
      grind
    have hp2 : (((M + 1) ^ (d + 1) : Nat) : Int) =
        ((M + 1 : Nat) : Int) * (((M + 1) ^ d : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]
      grind
    rw [hp, hp2]
    grind

/-! ### Part 3: Exact Integer Chebyshev Half-Mass Window -/

/-- **MAIN M11 THEOREM 2 (EXACT INTEGER CHEBYSHEV HALF-MASS CONCENTRATION ON `{0..M}^d`)**:
    For ANY `d >= 1, M : Nat, L >= 1` with `2 * d * V1 <= (M + 1)^3 * L^2`:
    at least half of all `(M + 1)^d` points `u < (M + 1)^d` satisfy
      `-(M + 1) * L < (M + 1) * boxSum M g d u - d * S1 < (M + 1) * L`. -/
theorem box_chebyshev_half_mass_window (M d L : Nat) (hd : 1 <= d) (hL : 1 <= L) (g : Nat → Int)
    (hcheb : 2 * (d : Int) * coordV1 M g <= (((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int)) :
    (M + 1) ^ d <=
      2 * natFinSum (fun u => if decide (
            -((M + 1 : Nat) : Int) * (L : Int) <
              ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g ∧
            ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g <
              ((M + 1 : Nat) : Int) * (L : Int))
          then 1 else 0) ((M + 1) ^ d) := by
  let Nbox := (M + 1) ^ d
  let T : Int := ((M + 1 : Nat) : Int) * (L : Int)
  let inWin : Nat → Bool := fun u =>
    decide (-T < ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g ∧
            ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g < T)
  let nIn := natFinSum (fun u => if inWin u then 1 else 0) Nbox
  let nOut := natFinSum (fun u => if inWin u then 0 else 1) Nbox
  have hpart : nIn + nOut = Nbox := by
    dsimp only [nIn, nOut]
    rw [← natFinSum_add]
    rw [natFinSum_congr Nbox (g := fun _ => 1) (fun u _ => by cases inWin u <;> simp),
        natFinSum_const, Nat.mul_one]
  -- Pointwise Markov bound: for every `u ∉ inWin`, `T^2 <= dev(u)^2`.
  have hmarkov : (T * T) * (nOut : Int) <=
      intFinSum
        (fun u =>
          (((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g) *
          (((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g))
        Nbox := by
    have hsum_out :
        (T * T) * (nOut : Int) = intFinSum (fun u => if inWin u then (0 : Int) else T * T) Nbox := by
      dsimp only [nOut]
      have hcast : ∀ k (f : Nat → Bool),
          (T * T) * ((natFinSum (fun u => if f u then 0 else 1) k : Nat) : Int) =
          intFinSum (fun u => if f u then (0 : Int) else T * T) k := by
        intro k f
        induction k with
        | zero => simp [natFinSum, intFinSum]
        | succ q ih =>
          simp only [natFinSum, intFinSum, Int.natCast_add]
          rw [Int.mul_add, ih]
          cases f q <;> simp
      exact hcast Nbox inWin
    rw [hsum_out]
    apply intFinSum_mono Nbox
    intro u _
    cases hw : inWin u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let dev := ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g
      have hnot : ¬ (-T < dev ∧ dev < T) := by
        dsimp only [inWin] at hw
        exact of_decide_eq_false hw
      have hT_pos : 0 <= T := Int.mul_nonneg (Int.natCast_nonneg (M + 1)) (Int.natCast_nonneg L)
      by_cases h1 : T <= dev
      · exact Int.mul_le_mul h1 h1 hT_pos (by omega)
      · have h2 : T <= -dev := by omega
        have hm := Int.mul_le_mul h2 h2 hT_pos (by omega)
        have hre : (-dev) * (-dev) = dev * dev := by grind
        rw [hre] at hm
        exact hm
    · simp only [↓reduceIte]
      exact int_sq_nonneg _
  rw [box_centered_variance_exact M g d hd] at hmarkov
  -- Multiply by `2`: `2 * T^2 * nOut <= 2 * d * (M+1)^(d-1) * V1 <= (M+1)^(d+2) * L^2 = T^2 * (M+1)^d`.
  have h2out : 2 * (T * T) * (nOut : Int) <= (T * T) * (Nbox : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hmarkov (by omega : (0 : Int) <= 2)
    have h2 := Int.mul_le_mul_of_nonneg_left hcheb (Int.natCast_nonneg ((M + 1) ^ (d - 1)))
    have hmid : 2 * ((d : Int) * (((M + 1) ^ (d - 1) : Nat) : Int) * coordV1 M g) =
                (((M + 1) ^ (d - 1) : Nat) : Int) * (2 * (d : Int) * coordV1 M g) := by grind
    have hpow : (((M + 1) ^ (d - 1) : Nat) : Int) *
                  ((((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int)) =
                (T * T) * (Nbox : Int) := by
      dsimp only [T, Nbox]
      have he : (M + 1) ^ (d - 1) * (M + 1) ^ 3 = (M + 1) ^ 2 * (M + 1) ^ d := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
      have hc : ((((M + 1) ^ (d - 1) * (M + 1) ^ 3 : Nat) : Int)) =
                ((((M + 1) ^ 2 * (M + 1) ^ d : Nat) : Int)) := by rw [he]
      simp only [Int.natCast_mul] at hc ⊢
      have hsq : (((M + 1) ^ 2 : Nat) : Int) = ((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int) := by
        rw [Nat.pow_two, Int.natCast_mul]
      rw [hsq] at hc
      grind
    rw [← Int.mul_assoc] at h1
    rw [hmid] at h1
    rw [hpow] at h2
    exact Int.le_trans h1 h2
  have hT2_pos : 0 < T * T := by
    have h1 : (0 : Int) < ((M + 1 : Nat) : Int) := Int.natCast_pos.mpr (by omega)
    have h2 : (0 : Int) < (L : Int) := Int.natCast_pos.mpr (by omega)
    have hTp : 0 < T := Int.mul_pos h1 h2
    exact Int.mul_pos hTp hTp
  have hout_le : 2 * nOut <= Nbox := by
    by_cases hle : 2 * (nOut : Int) <= (Nbox : Int)
    · omega
    · exfalso
      have hdiff_pos : 0 < 2 * (nOut : Int) - (Nbox : Int) := by omega
      have hprod_pos : 0 < (T * T) * (2 * (nOut : Int) - (Nbox : Int)) :=
        Int.mul_pos hT2_pos hdiff_pos
      have hre : (T * T) * (2 * (nOut : Int) - (Nbox : Int)) =
                 2 * (T * T) * (nOut : Int) - (T * T) * (Nbox : Int) := by grind
      omega
  have hnIn_eq :
      nIn = natFinSum (fun u => if decide (
            -((M + 1 : Nat) : Int) * (L : Int) <
              ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g ∧
            ((M + 1 : Nat) : Int) * boxSum M g d u - (d : Int) * coordS1 M g <
              ((M + 1 : Nat) : Int) * (L : Int))
          then 1 else 0) ((M + 1) ^ d) := by
    dsimp only [nIn, inWin, T, Nbox]
    apply natFinSum_congr ((M + 1) ^ d)
    intro u _
    simp only [Int.neg_mul]
  rw [← hnIn_eq]
  omega

/-! ### Part 4: Embedding `{0..M}^d` Into `{0 .. (2*M + 1)^d - 1}` & Exact Chebyshev-Behrend Bound -/

def encodeBox (b M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, u => u % (M + 1) + b * encodeBox b M d (u / (M + 1))

private theorem encodeBox_succ (b M d u : Nat) :
    encodeBox b M (d + 1) u = u % (M + 1) + b * encodeBox b M d (u / (M + 1)) := rfl

def digitAt (b x i : Nat) : Nat := (x / b ^ i) % b

def inBox (b M : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % b <= M) && inBox b M d (x / b)

private theorem inBox_succ (b M d x : Nat) :
    inBox b M (d + 1) x = (decide (x % b <= M) && inBox b M d (x / b)) := rfl

theorem encodeBox_lt (b M : Nat) (hMb : M < b) :
    ∀ d u, u < (M + 1) ^ d → encodeBox b M d u < b ^ d
  | 0, _, _ => by simp [encodeBox]
  | d + 1, u, hu => by
    rw [encodeBox_succ, Nat.pow_succ]
    have hq : u / (M + 1) < (M + 1) ^ d := by
      rw [Nat.pow_succ] at hu
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hu
    have ih := encodeBox_lt b M hMb d (u / (M + 1)) hq
    have hm : u % (M + 1) < b := by
      have hml := Nat.mod_lt u (by omega : 0 < M + 1)
      omega
    have hmul : encodeBox b M d (u / (M + 1)) * b + b <= b ^ d * b := by
      have hle := Nat.mul_le_mul_right b (Nat.succ_le_of_lt ih)
      rw [Nat.succ_mul] at hle
      exact hle
    rw [Nat.mul_comm b (encodeBox b M d (u / (M + 1)))]
    omega

theorem encodeBox_inj (b M : Nat) (hMb : M < b) :
    ∀ d u v, u < (M + 1) ^ d → v < (M + 1) ^ d → encodeBox b M d u = encodeBox b M d v → u = v
  | 0, u, v, hu, hv, _ => by
    simp only [Nat.pow_zero] at hu hv
    omega
  | d + 1, u, v, hu, hv, heq => by
    rw [encodeBox_succ, encodeBox_succ] at heq
    have hu_m : u % (M + 1) < b := by
      have hml := Nat.mod_lt u (by omega : 0 < M + 1)
      omega
    have hv_m : v % (M + 1) < b := by
      have hml := Nat.mod_lt v (by omega : 0 < M + 1)
      omega
    have hb : 0 < b := by omega
    have hm : u % (M + 1) = v % (M + 1) := by
      have h1 : (u % (M + 1) + b * encodeBox b M d (u / (M + 1))) % b =
                (v % (M + 1) + b * encodeBox b M d (v / (M + 1))) % b := by rw [heq]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hu_m, Nat.mod_eq_of_lt hv_m] at h1
      exact h1
    have hd : encodeBox b M d (u / (M + 1)) = encodeBox b M d (v / (M + 1)) := by
      have h1 : (u % (M + 1) + b * encodeBox b M d (u / (M + 1))) / b =
                (v % (M + 1) + b * encodeBox b M d (v / (M + 1))) / b := by rw [heq]
      rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt hu_m, Nat.div_eq_of_lt hv_m] at h1
      omega
    have hq_u : u / (M + 1) < (M + 1) ^ d := by
      rw [Nat.pow_succ] at hu
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hu
    have hq_v : v / (M + 1) < (M + 1) ^ d := by
      rw [Nat.pow_succ] at hv
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hv
    have eq_q := encodeBox_inj b M hMb d (u / (M + 1)) (v / (M + 1)) hq_u hq_v hd
    rw [← Nat.div_add_mod u (M + 1), ← Nat.div_add_mod v (M + 1), hm, eq_q]

def paraG (M : Nat) (a : Nat) : Int := (a : Int) * ((M : Int) - (a : Int))

theorem encodeBox_inBox (b M : Nat) (hMb : M < b) :
    ∀ d u, u < (M + 1) ^ d → inBox b M d (encodeBox b M d u) = true
  | 0, _, _ => by simp [encodeBox, inBox]
  | d + 1, u, hu => by
    rw [encodeBox_succ, inBox_succ]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hb : 0 < b := by omega
    have hum : u % (M + 1) <= M := by
      have hml := Nat.mod_lt u (by omega : 0 < M + 1)
      omega
    have hum_b : u % (M + 1) < b := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hum_b,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hum_b, Nat.zero_add]
    refine ⟨hum, encodeBox_inBox b M hMb d (u / (M + 1)) ?_⟩
    rw [Nat.pow_succ] at hu
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hu

def centeredParabola (b M d x : Nat) : Nat :=
  natFinSum (fun i => digitAt b x i * (M - digitAt b x i)) d

private theorem natFinSum_shift (f : Nat → Nat) :
    ∀ k, natFinSum f (k + 1) = f 0 + natFinSum (fun i => f (i + 1)) k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    change natFinSum f (k + 1) + f (k + 1) =
           f 0 + (natFinSum (fun i => f (i + 1)) k + f (k + 1))
    rw [natFinSum_shift f k]
    omega

theorem centeredParabola_encodeBox_eq (b M : Nat) (hMb : M < b) :
    ∀ d u, ((centeredParabola b M d (encodeBox b M d u) : Nat) : Int) = boxSum M (paraG M) d u
  | 0, _ => by simp [centeredParabola, natFinSum, boxSum]
  | d + 1, u => by
    have hb : 0 < b := by omega
    have hum : u % (M + 1) <= M := by
      have hml := Nat.mod_lt u (by omega : 0 < M + 1)
      omega
    have hum_b : u % (M + 1) < b := by omega
    have h0 : digitAt b (encodeBox b M (d + 1) u) 0 = u % (M + 1) := by
      unfold digitAt
      rw [encodeBox_succ]
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hum_b]
    have htail : ∀ i, i < d →
        digitAt b (encodeBox b M (d + 1) u) (i + 1) =
        digitAt b (encodeBox b M d (u / (M + 1))) i := by
      intro i _
      unfold digitAt
      rw [encodeBox_succ, Nat.pow_succ, Nat.mul_comm (b ^ i) b, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hum_b, Nat.zero_add]
    have hcp : centeredParabola b M (d + 1) (encodeBox b M (d + 1) u) =
        u % (M + 1) * (M - u % (M + 1)) +
        centeredParabola b M d (encodeBox b M d (u / (M + 1))) := by
      unfold centeredParabola
      rw [natFinSum_shift _ d, h0]
      congr 1
      apply natFinSum_congr d
      intro i hi
      rw [htail i hi]
    rw [hcp, Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hum,
        centeredParabola_encodeBox_eq b M hMb d (u / (M + 1)), boxSum_succ]
    rfl

def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true → x + z = 2 * y → x = y

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

theorem nat_pigeonhole_max (f : Nat → Nat) :
    ∀ K, 0 < K → ∃ R, R < K ∧ natFinSum f K <= K * f R
  | 0, h => absurd h (Nat.not_lt_zero 0)
  | 1, _ => ⟨0, by omega, by simp [natFinSum]⟩
  | K + 2, _ => by
    match nat_pigeonhole_max f (K + 1) (by omega) with
    | ⟨R0, hR0, hle0⟩ =>
      by_cases hcmp : f R0 <= f (K + 1)
      · refine ⟨K + 1, by omega, ?_⟩
        change natFinSum f (K + 1) + f (K + 1) <= (K + 2) * f (K + 1)
        have hmul := Nat.mul_le_mul_left (K + 1) hcmp
        rw [Nat.succ_mul (K + 1)]
        omega
      · refine ⟨R0, by omega, ?_⟩
        change natFinSum f (K + 1) + f (K + 1) <= (K + 2) * f R0
        rw [Nat.succ_mul (K + 1)]
        omega

/-- Strict concavity of `centeredParabola` on `inBox (2*M+1) M d` implies EVERY shell `R` is 3-AP-free. -/
theorem shell_is_3ap_free (M d R : Nat) :
    Is3APFreeInt ((2 * M + 1) ^ d)
      (fun x => inBox (2 * M + 1) M d x && decide (centeredParabola (2 * M + 1) M d x = R)) := by
  let b := 2 * M + 1
  have hb : 0 < b := by omega
  have hsh : ∀ u r, digitAt b u (r + 1) = digitAt b (u / b) r := fun u r => by
    unfold digitAt
    rw [Nat.pow_succ, Nat.mul_comm (b ^ r) b, ← Nat.div_div_eq_div_mul]
  have hin_iff : ∀ k x, inBox b M k x = true ↔ x < b ^ k ∧ ∀ i, i < k → digitAt b x i <= M := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [inBox]
    | succ q ih =>
      intro x
      rw [inBox_succ]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (x / b)]
      constructor
      · intro ⟨h0, hdiv, hall⟩
        refine ⟨?_, ?_⟩
        · have hmod := Nat.mod_lt x hb
          have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hdiv)
          rw [Nat.succ_mul] at hmul
          have hdm := Nat.div_add_mod x b
          rw [Nat.mul_comm b (x / b)] at hdm
          rw [Nat.pow_succ]
          omega
        · intro i hi
          cases i with
          | zero =>
            unfold digitAt
            simp only [Nat.pow_zero, Nat.div_one]
            exact h0
          | succ r =>
            rw [hsh x r]
            exact hall r (by omega)
      · intro ⟨hx, hall⟩
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hall 0 (Nat.zero_lt_succ q)
          unfold digitAt at h0
          simp only [Nat.pow_zero, Nat.div_one] at h0
          exact h0
        · rw [Nat.pow_succ] at hx
          exact (Nat.div_lt_iff_lt_mul hb).mpr hx
        · intro r hr
          rw [← hsh x r]
          exact hall (r + 1) (by omega)
  have hnc : ∀ k x y z, inBox b M k x = true → inBox b M k y = true → inBox b M k z = true →
      x + z = 2 * y → ∀ i, i < k → digitAt b x i + digitAt b z i = 2 * digitAt b y i := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ _ _ _ _ hi
      omega
    | succ q ih =>
      intro x y z hx hy hz hsum i hi
      rw [inBox_succ] at hx hy hz
      have ⟨hx0, hx'⟩ := (Bool.and_eq_true _ _).mp hx
      have hxM : x % b <= M := of_decide_eq_true hx0
      have ⟨hy0, hy'⟩ := (Bool.and_eq_true _ _).mp hy
      have hyM : y % b <= M := of_decide_eq_true hy0
      have ⟨hz0, hz'⟩ := (Bool.and_eq_true _ _).mp hz
      have hzM : z % b <= M := of_decide_eq_true hz0
      have hmod : x % b + z % b = 2 * (y % b) := by
        have h1 : (x + z) % b = (2 * y) % b := by rw [hsum]
        rw [Nat.add_mod, Nat.mul_mod] at h1
        rw [Nat.mod_eq_of_lt (by omega : x % b + z % b < b)] at h1
        by_cases h2 : 2 < b
        · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : 2 * (y % b) < b)] at h1
          exact h1
        · have hb1 : b = 1 := by omega
          have hx0' : x % b = 0 := by rw [hb1]; exact Nat.mod_one x
          have hy0' : y % b = 0 := by rw [hb1]; exact Nat.mod_one y
          have hz0' : z % b = 0 := by rw [hb1]; exact Nat.mod_one z
          omega
      have hdiv : x / b + z / b = 2 * (y / b) := by
        have dx := Nat.div_add_mod x b
        have dy := Nat.div_add_mod y b
        have dz := Nat.div_add_mod z b
        have hmul : b * (x / b + z / b) = b * (2 * (y / b)) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
          omega
        exact Nat.eq_of_mul_eq_mul_left hb hmul
      cases i with
      | zero =>
        unfold digitAt
        simp only [Nat.pow_zero, Nat.div_one]
        exact hmod
      | succ r =>
        rw [hsh x r, hsh y r, hsh z r]
        exact ih (x / b) (y / b) (z / b) hx' hy' hz' hdiv r (by omega)
  have hdeq : ∀ k x y, x < b ^ k → y < b ^ k →
      (∀ i, i < k → digitAt b x i = digitAt b y i) → x = y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy _
      simp only [Nat.pow_zero] at hx hy
      omega
    | succ q ih =>
      intro x y hx hy hall
      have h0 := hall 0 (Nat.zero_lt_succ q)
      unfold digitAt at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      rw [Nat.pow_succ] at hx hy
      have hd := ih (x / b) (y / b)
        ((Nat.div_lt_iff_lt_mul hb).mpr hx) ((Nat.div_lt_iff_lt_mul hb).mpr hy)
        (fun r hr => by rw [← hsh x r, ← hsh y r]; exact hall (r + 1) (by omega))
      rw [← Nat.div_add_mod x b, ← Nat.div_add_mod y b, h0, hd]
  intro x y z _ _ _ hx hy hz hap
  have ⟨hbx, hRx⟩ := (Bool.and_eq_true _ _).mp hx
  have ⟨hby, hRy⟩ := (Bool.and_eq_true _ _).mp hy
  have ⟨hbz, hRz⟩ := (Bool.and_eq_true _ _).mp hz
  have ⟨hx_lt, hx_dig⟩ := (hin_iff d x).mp hbx
  have ⟨hy_lt, hy_dig⟩ := (hin_iff d y).mp hby
  have ⟨_, hz_dig⟩ := (hin_iff d z).mp hbz
  have hdig_ap := hnc d x y z hbx hby hbz hap
  apply hdeq d x y hx_lt hy_lt
  intro i0 hi0
  by_cases heq : digitAt b x i0 = digitAt b y i0
  · exact heq
  · exfalso
    have hpt : ∀ i, i < d →
        digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) <=
        2 * (digitAt b y i * (M - digitAt b y i)) := by
      intro i hi
      have hxi := hx_dig i hi
      have hyi := hy_dig i hi
      have hzi := hz_dig i hi
      have hapi := hdig_ap i hi
      have hsq := int_sq_nonneg ((digitAt b x i : Int) - (digitAt b y i : Int))
      have s1 := Int.ofNat_sub hxi
      have s2 := Int.ofNat_sub hyi
      have s3 := Int.ofNat_sub hzi
      have hapi_int : (digitAt b x i : Int) + (digitAt b z i : Int) = 2 * (digitAt b y i : Int) := by
        omega
      have hi_le :
          ((digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) : Nat) : Int) <=
          ((2 * (digitAt b y i * (M - digitAt b y i)) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [s1, s2, s3]
        have hz_eq : (digitAt b z i : Int) = 2 * (digitAt b y i : Int) - (digitAt b x i : Int) := by
          omega
        have hid :
            2 * ((digitAt b y i : Int) * ((M : Int) - (digitAt b y i : Int))) -
            ((digitAt b x i : Int) * ((M : Int) - (digitAt b x i : Int)) +
             (digitAt b z i : Int) * ((M : Int) - (digitAt b z i : Int))) =
            2 * (((digitAt b x i : Int) - (digitAt b y i : Int)) *
                 ((digitAt b x i : Int) - (digitAt b y i : Int))) := by
          rw [hz_eq]
          grind
        omega
      omega
    have hst :
        digitAt b x i0 * (M - digitAt b x i0) + digitAt b z i0 * (M - digitAt b z i0) <
        2 * (digitAt b y i0 * (M - digitAt b y i0)) := by
      have hxi := hx_dig i0 hi0
      have hyi := hy_dig i0 hi0
      have hzi := hz_dig i0 hi0
      have hapi := hdig_ap i0 hi0
      have s1 := Int.ofNat_sub hxi
      have s2 := Int.ofNat_sub hyi
      have s3 := Int.ofNat_sub hzi
      have hapi_int : (digitAt b x i0 : Int) + (digitAt b z i0 : Int) =
          2 * (digitAt b y i0 : Int) := by omega
      have hpos :
          (1 : Int) <= ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) *
                       ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) := by
        let diff : Int := (digitAt b x i0 : Int) - (digitAt b y i0 : Int)
        have hnz : diff ≠ 0 := by dsimp only [diff]; omega
        match Int.le_total 0 diff with
        | Or.inl h =>
          have h1 : 1 <= diff := by omega
          have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
          exact hm
        | Or.inr h =>
          have hn : 1 <= -diff := by omega
          have hm := Int.mul_le_mul hn hn (by omega) (by omega)
          have h2 : (-diff) * (-diff) = diff * diff := by grind
          rw [h2] at hm
          exact hm
      have hi_lt :
          ((digitAt b x i0 * (M - digitAt b x i0) + digitAt b z i0 * (M - digitAt b z i0) : Nat) : Int) <
          ((2 * (digitAt b y i0 * (M - digitAt b y i0)) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [s1, s2, s3]
        have hz_eq : (digitAt b z i0 : Int) = 2 * (digitAt b y i0 : Int) - (digitAt b x i0 : Int) := by
          omega
        have hid :
            2 * ((digitAt b y i0 : Int) * ((M : Int) - (digitAt b y i0 : Int))) -
            ((digitAt b x i0 : Int) * ((M : Int) - (digitAt b x i0 : Int)) +
             (digitAt b z i0 : Int) * ((M : Int) - (digitAt b z i0 : Int))) =
            2 * (((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) *
                 ((digitAt b x i0 : Int) - (digitAt b y i0 : Int))) := by
          rw [hz_eq]
          grind
        omega
      omega
    have hlt_s : ∀ k,
        (∀ i, i < k →
          digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) <=
          2 * (digitAt b y i * (M - digitAt b y i))) →
        ∀ j, j < k →
          digitAt b x j * (M - digitAt b x j) + digitAt b z j * (M - digitAt b z j) <
          2 * (digitAt b y j * (M - digitAt b y j)) →
        natFinSum (fun i => digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i)) k <
        natFinSum (fun i => 2 * (digitAt b y i * (M - digitAt b y i))) k := by
      intro k
      induction k with
      | zero =>
        intro _ _ hj
        omega
      | succ q ih =>
        intro hle j hj hltj
        simp only [natFinSum]
        by_cases he : j = q
        · rw [he] at hltj
          have hmono := natFinSum_mono q (fun i hi => hle i (Nat.lt_succ_of_lt hi))
          omega
        · have hsub := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi)) j (by omega) hltj
          have hq := hle q (Nat.lt_succ_self q)
          omega
    have hlt := hlt_s d hpt i0 hi0 hst
    rw [natFinSum_add] at hlt
    have h2y : natFinSum (fun i => 2 * (digitAt b y i * (M - digitAt b y i))) d =
        2 * centeredParabola b M d y := by
      unfold centeredParabola
      have h2gen : ∀ k,
          natFinSum (fun i => 2 * (digitAt b y i * (M - digitAt b y i))) k =
          2 * natFinSum (fun i => digitAt b y i * (M - digitAt b y i)) k := by
        intro k
        induction k with
        | zero => simp [natFinSum]
        | succ q ih =>
          simp only [natFinSum]
          rw [ih]
          omega
      exact h2gen d
    rw [h2y] at hlt
    have e1 : centeredParabola b M d x = R := of_decide_eq_true hRx
    have e2 : centeredParabola b M d y = R := of_decide_eq_true hRy
    have e3 : centeredParabola b M d z = R := of_decide_eq_true hRz
    unfold centeredParabola at e1 e2 e3 hlt
    omega

/-- **MAIN M11 THEOREM 3 (EXACT CHEBYSHEV VARIANCE-CONCENTRATED CENTERED BEHREND BOUND)**:
    For EVERY `d >= 1, M >= 1, L >= 1` with `2 * d * coordV1 M (paraG M) <= (M + 1)^3 * L^2`:
    there EXISTS a 3-AP-free integer subset `A ⊆ {0 .. (2*M + 1)^d - 1}` obeying
      `(M + 1)^d <= 2 * (2 * L + 1) * |A|`. -/
theorem m11_elkin_chebyshev_centered_behrend_lb (d M L : Nat) (hd : 1 <= d) (hM : 1 <= M)
    (hL : 1 <= L)
    (hcheb : 2 * (d : Int) * coordV1 M (paraG M) <=
      (((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int)) :
    ∃ A : Nat → Bool,
      Is3APFreeInt ((2 * M + 1) ^ d) A ∧
      (M + 1) ^ d <= 2 * (2 * L + 1) * cardInt ((2 * M + 1) ^ d) A := by
  let b := 2 * M + 1
  let N := b ^ d
  let Nbox := (M + 1) ^ d
  have hS1_nn : 0 <= coordS1 M (paraG M) := by
    unfold coordS1
    have hnn : ∀ k, k <= M + 1 → 0 <= intFinSum (paraG M) k := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [intFinSum]
      | succ q ih =>
        intro hq
        simp only [intFinSum]
        have hprev := ih (by omega)
        have h1 : (0 : Int) <= paraG M q := by
          unfold paraG
          exact Int.mul_nonneg (by omega) (by omega)
        omega
    exact hnn (M + 1) (Nat.le_refl _)
  let c0 : Nat := (d * (coordS1 M (paraG M)).toNat) / (M + 1)
  let baseR : Nat := if L <= c0 then c0 - L else 0
  let winSize : Nat := 2 * L + 1
  let shellSet : Nat → Nat → Bool :=
    fun r x => inBox b M d x && decide (centeredParabola b M d x = baseR + r)
  let boxShellCnt : Nat → Nat := fun r =>
    natFinSum (fun u => if centeredParabola b M d (encodeBox b M d u) = baseR + r then 1 else 0)
      Nbox
  -- Step 1: By Chebyshev half-mass, `Nbox <= 2 * ∑_{r < 2*L + 1} boxShellCnt r`.
  have hcheb_win := box_chebyshev_half_mass_window M d L hd hL (paraG M) hcheb
  have hsum_ge :
      natFinSum (fun u => if decide (
            -((M + 1 : Nat) : Int) * (L : Int) <
              ((M + 1 : Nat) : Int) * boxSum M (paraG M) d u - (d : Int) * coordS1 M (paraG M) ∧
            ((M + 1 : Nat) : Int) * boxSum M (paraG M) d u - (d : Int) * coordS1 M (paraG M) <
              ((M + 1 : Nat) : Int) * (L : Int))
          then 1 else 0) Nbox <= natFinSum boxShellCnt winSize := by
    dsimp only [boxShellCnt]
    rw [natFinSum_swap]
    apply natFinSum_mono Nbox
    intro u _
    have hGe := centeredParabola_encodeBox_eq b M (by omega) d u
    let G := centeredParabola b M d (encodeBox b M d u)
    by_cases hcond :
        -((M + 1 : Nat) : Int) * (L : Int) <
          ((M + 1 : Nat) : Int) * boxSum M (paraG M) d u - (d : Int) * coordS1 M (paraG M) ∧
        ((M + 1 : Nat) : Int) * boxSum M (paraG M) d u - (d : Int) * coordS1 M (paraG M) <
          ((M + 1 : Nat) : Int) * (L : Int)
    · simp only [hcond, and_self, decide_true, ↓reduceIte]
      have hG_eq : boxSum M (paraG M) d u = (G : Int) := hGe.symm
      rw [hG_eq] at hcond
      have hS1_eq : ((coordS1 M (paraG M)).toNat : Int) = coordS1 M (paraG M) :=
        Int.toNat_of_nonneg hS1_nn
      have hdiv_mod := Nat.div_add_mod (d * (coordS1 M (paraG M)).toNat) (M + 1)
      have hmod_lt := Nat.mod_lt (d * (coordS1 M (paraG M)).toNat) (by omega : 0 < M + 1)
      have hrange : baseR <= G ∧ G < baseR + winSize := by
        have h1 : -((M + 1 : Nat) : Int) * (L : Int) <
            ((M + 1 : Nat) : Int) * (G : Int) -
              ((d * (coordS1 M (paraG M)).toNat : Nat) : Int) := by
          rw [Int.natCast_mul, hS1_eq]
          exact hcond.1
        have h2 : ((M + 1 : Nat) : Int) * (G : Int) -
              ((d * (coordS1 M (paraG M)).toNat : Nat) : Int) <
            ((M + 1 : Nat) : Int) * (L : Int) := by
          rw [Int.natCast_mul, hS1_eq]
          exact hcond.2
        have hlt_lo : c0 < G + L := by
          by_cases hc : c0 < G + L
          · exact hc
          · exfalso
            have hle : G + L <= c0 := by omega
            have hm := Nat.mul_le_mul_left (M + 1) hle
            have hnat : (M + 1) * G + (M + 1) * L <= d * (coordS1 M (paraG M)).toNat := by
              dsimp only [c0] at hm
              rw [Nat.mul_add] at hm
              omega
            have hint : (((M + 1) * G + (M + 1) * L : Nat) : Int) <=
                ((d * (coordS1 M (paraG M)).toNat : Nat) : Int) :=
              Int.ofNat_le.mpr hnat
            rw [Int.natCast_add, Int.natCast_mul (M + 1) G, Int.natCast_mul (M + 1) L] at hint
            rw [Int.neg_mul] at h1
            omega
        have hlt_hi : G <= c0 + L := by
          by_cases hc : G <= c0 + L
          · exact hc
          · exfalso
            have hge : c0 + L + 1 <= G := by omega
            have hm := Nat.mul_le_mul_left (M + 1) hge
            have hnat : d * (coordS1 M (paraG M)).toNat + (M + 1) * L < (M + 1) * G := by
              dsimp only [c0] at hm
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
              omega
            have hint : ((d * (coordS1 M (paraG M)).toNat + (M + 1) * L : Nat) : Int) <
                (((M + 1) * G : Nat) : Int) :=
              Int.ofNat_lt.mpr hnat
            rw [Int.natCast_add, Int.natCast_mul (M + 1) L, Int.natCast_mul (M + 1) G] at hint
            omega
        dsimp only [baseR, winSize]
        split <;> omega
      let r0 := G - baseR
      have hr0_lt : r0 < winSize := by omega
      have hcon : ∀ r, r < winSize →
          (if G = baseR + r then 1 else 0) = if r = r0 then 1 else 0 := by
        intro r _
        by_cases he : r = r0
        · subst he
          simp [r0, Nat.add_sub_of_le hrange.1]
        · have hne : G ≠ baseR + r := by omega
          simp [he, hne]
      rw [natFinSum_congr winSize hcon, natFinSum_indicator (fun _ => 1) r0 winSize hr0_lt]
      exact Nat.le_refl 1
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  -- Step 2: Pigeonhole over `r < winSize = 2*L + 1`.
  match nat_pigeonhole_max boxShellCnt winSize (by omega) with
  | ⟨r0, _, hle_r0⟩ =>
    -- Step 3: Injectivity of `encodeBox` proves `boxShellCnt r0 <= cardInt N (shellSet r0)`.
    have hinj_le : boxShellCnt r0 <= cardInt N (shellSet r0) := by
      dsimp only [boxShellCnt]
      unfold cardInt
      have h1 :
          natFinSum
            (fun u => if centeredParabola b M d (encodeBox b M d u) = baseR + r0 then 1 else 0)
            Nbox =
          natFinSum
            (fun u => natFinSum
              (fun x => if x = encodeBox b M d u then (if shellSet r0 x then 1 else 0) else 0) N)
            Nbox := by
        apply natFinSum_congr Nbox
        intro u hu
        rw [natFinSum_indicator (fun x => if shellSet r0 x then 1 else 0)
              (encodeBox b M d u) N (encodeBox_lt b M (by omega) d u hu)]
        dsimp only [shellSet]
        simp only [encodeBox_inBox b M (by omega) d u hu, Bool.true_and, decide_eq_true_eq]
      rw [h1, natFinSum_swap]
      apply natFinSum_mono N
      intro x _
      by_cases hex : ∃ u0, u0 < Nbox ∧ x = encodeBox b M d u0
      · match hex with
        | ⟨u0, hu0, heq0⟩ =>
          have hcon : ∀ u, u < Nbox →
              (if x = encodeBox b M d u then (if shellSet r0 x then 1 else 0) else 0) =
              if u = u0 then (if shellSet r0 x then 1 else 0) else 0 := by
            intro u hu
            by_cases he : u = u0
            · subst he
              simp [heq0]
            · have hne : x ≠ encodeBox b M d u := fun h =>
                he ((encodeBox_inj b M (by omega) d u0 u hu0 hu (by rw [← heq0, h])).symm)
              simp [he, hne]
          rw [natFinSum_congr Nbox hcon,
              natFinSum_indicator (fun _ => if shellSet r0 x then 1 else 0) u0 Nbox hu0]
          exact Nat.le_refl _
      · have hz : ∀ u, u < Nbox →
            (if x = encodeBox b M d u then (if shellSet r0 x then 1 else 0) else 0) = 0 := by
          intro u hu
          have hne : x ≠ encodeBox b M d u := fun h => hex ⟨u, hu, h⟩
          simp [hne]
        rw [natFinSum_congr Nbox hz, natFinSum_zero]
        exact Nat.zero_le _
    refine ⟨shellSet r0, shell_is_3ap_free M d (baseR + r0), ?_⟩
    have h1 := Nat.le_trans hcheb_win (Nat.mul_le_mul_left 2 hsum_ge)
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left 2 hle_r0)
    have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left winSize hinj_le))
    have he : 2 * (winSize * cardInt N (shellSet r0)) =
              2 * (2 * L + 1) * cardInt N (shellSet r0) := by
      dsimp only [winSize]
      rw [Nat.mul_assoc]
    rw [he] at h3
    exact h3

/-! ### Part 5: Exact Closed-Form Coordinate Variance & Nonvacuity of the Chebyshev Hypothesis -/

private theorem intFinSum_pow1 :
    ∀ k, 2 * intFinSum (fun a => (a : Int)) k = (k : Int) * ((k : Int) - 1)
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    have ih := intFinSum_pow1 k
    grind

private theorem intFinSum_pow2 :
    ∀ k, 6 * intFinSum (fun a => (a : Int) * (a : Int)) k =
         (k : Int) * ((k : Int) - 1) * (2 * (k : Int) - 1)
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    have ih := intFinSum_pow2 k
    grind

private theorem intFinSum_pow3 :
    ∀ k, 4 * intFinSum (fun a => (a : Int) * (a : Int) * (a : Int)) k =
         (k : Int) * (k : Int) * ((k : Int) - 1) * ((k : Int) - 1)
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    have ih := intFinSum_pow3 k
    grind

private theorem intFinSum_pow4 :
    ∀ k, 30 * intFinSum (fun a => (a : Int) * (a : Int) * (a : Int) * (a : Int)) k =
         (k : Int) * ((k : Int) - 1) * (2 * (k : Int) - 1) *
         (3 * (k : Int) * (k : Int) - 3 * (k : Int) - 1)
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    have ih := intFinSum_pow4 k
    grind

/-- Exact first-moment identity for `paraG M a = a * (M - a)` on `{0 .. M}`:
    `6 * coordS1 M (paraG M) = (M - 1) * M * (M + 1)`. -/
theorem coordS1_paraG_exact (M : Nat) :
    6 * coordS1 M (paraG M) = ((M : Int) - 1) * (M : Int) * ((M : Int) + 1) := by
  unfold coordS1
  have hcon : ∀ a, a < M + 1 →
      paraG M a = (M : Int) * (a : Int) + (-1 : Int) * ((a : Int) * (a : Int)) := by
    intro a _
    unfold paraG
    grind
  rw [intFinSum_congr (M + 1) hcon, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left]
  have h1 := intFinSum_pow1 (M + 1)
  have h2 := intFinSum_pow2 (M + 1)
  grind

/-- Exact second-central-moment identity for `paraG M a = a * (M - a)` on `{0 .. M}`:
    `180 * coordV1 M (paraG M) = (M + 1)^3 * (M - 1) * M * (M + 2) * (M + 3)`. -/
theorem coordV1_paraG_exact (M : Nat) :
    180 * coordV1 M (paraG M) =
    (((M + 1) ^ 3 : Nat) : Int) *
      (((M : Int) - 1) * (M : Int) * ((M : Int) + 2) * ((M : Int) + 3)) := by
  let S1 := coordS1 M (paraG M)
  have hsq_sum :
      60 * intFinSum (fun a => paraG M a * paraG M a) (M + 1) =
      2 * ((M : Int) - 1) * (M : Int) * ((M : Int) + 1) * ((M : Int) * (M : Int) + 1) := by
    have hcon : ∀ a, a < M + 1 →
        paraG M a * paraG M a =
        ((M : Int) * (M : Int)) * ((a : Int) * (a : Int)) +
        ((-2 * (M : Int)) * ((a : Int) * (a : Int) * (a : Int)) +
         (a : Int) * (a : Int) * (a : Int) * (a : Int)) := by
      intro a _
      unfold paraG
      grind
    rw [intFinSum_congr (M + 1) hcon, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left]
    have h2 := intFinSum_pow2 (M + 1)
    have h3 := intFinSum_pow3 (M + 1)
    have h4 := intFinSum_pow4 (M + 1)
    grind
  have hv_expand :
      coordV1 M (paraG M) =
      (((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
        intFinSum (fun a => paraG M a * paraG M a) (M + 1) -
      ((M + 1 : Nat) : Int) * (S1 * S1) := by
    unfold coordV1
    have hcon : ∀ a, a < M + 1 →
        (((M + 1 : Nat) : Int) * paraG M a - S1) *
        (((M + 1 : Nat) : Int) * paraG M a - S1) =
        (((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) * (paraG M a * paraG M a) +
        ((-2 * ((M + 1 : Nat) : Int) * S1) * paraG M a + (S1 * S1)) := by
      intro a _
      grind
    change intFinSum
        (fun a =>
          (((M + 1 : Nat) : Int) * paraG M a - S1) *
          (((M + 1 : Nat) : Int) * paraG M a - S1)) (M + 1) = _
    rw [intFinSum_congr (M + 1) hcon, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_const]
    have hS1_def : intFinSum (paraG M) (M + 1) = S1 := rfl
    rw [hS1_def]
    grind
  have hS1 := coordS1_paraG_exact M
  have hcube : (((M + 1) ^ 3 : Nat) : Int) =
      ((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int) := by
    have hnat : (M + 1) ^ 3 = (M + 1) * (M + 1) * (M + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    rw [hnat, Int.natCast_mul, Int.natCast_mul]
  rw [hv_expand, hcube]
  grind

/-- Explicit sufficient condition (and nonvacuity check) for the Chebyshev hypothesis of
    `m11_elkin_chebyshev_centered_behrend_lb`: whenever
    `d * (M - 1) * M * (M + 2) * (M + 3) <= 90 * L^2`, the integer variance inequality holds. -/
theorem nonvacuity_m11_elkin_chebyshev (d M L : Nat)
    (hL_bound : d * (M - 1) * M * (M + 2) * (M + 3) <= 90 * (L * L)) :
    2 * (d : Int) * coordV1 M (paraG M) <=
      (((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int) := by
  have hv := coordV1_paraG_exact M
  have hpoly_int :
      (d : Int) * (((M : Int) - 1) * (M : Int) * ((M : Int) + 2) * ((M : Int) + 3)) <=
      90 * ((L * L : Nat) : Int) := by
    cases M with
    | zero =>
      simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul]
      have hnn := Int.natCast_nonneg (L * L)
      omega
    | succ M' =>
      have hcast : ((d * (M' + 1 - 1) * (M' + 1) * (M' + 1 + 2) * (M' + 1 + 3) : Nat) : Int) <=
          ((90 * (L * L) : Nat) : Int) := Int.ofNat_le.mpr hL_bound
      simp only [Int.natCast_mul] at hcast
      have hsub : ((M' + 1 - 1 : Nat) : Int) = ((M' + 1 : Nat) : Int) - 1 := by omega
      rw [hsub] at hcast
      grind
  have hscaled := Int.mul_le_mul_of_nonneg_left hpoly_int (Int.natCast_nonneg ((M + 1) ^ 3))
  have hlhs : 90 * (2 * (d : Int) * coordV1 M (paraG M)) =
      (((M + 1) ^ 3 : Nat) : Int) *
        ((d : Int) * (((M : Int) - 1) * (M : Int) * ((M : Int) + 2) * ((M : Int) + 3))) := by
    calc 90 * (2 * (d : Int) * coordV1 M (paraG M))
        = (d : Int) * (180 * coordV1 M (paraG M)) := by grind
      _ = (d : Int) * ((((M + 1) ^ 3 : Nat) : Int) *
            (((M : Int) - 1) * (M : Int) * ((M : Int) + 2) * ((M : Int) + 3))) := by rw [hv]
      _ = _ := by grind
  have hrhs : (((M + 1) ^ 3 : Nat) : Int) * (90 * ((L * L : Nat) : Int)) =
      90 * ((((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int)) := by grind
  rw [← hlhs, hrhs] at hscaled
  omega

/-- Unconditional Chebyshev-concentrated Behrend lower bound with the coordinate variance
    eliminated explicitly: for all `d >= 1, M >= 1, L >= 1` with
    `d * (M - 1) * M * (M + 2) * (M + 3) <= 90 * L^2`, there exists a 3-AP-free subset
    `A ⊆ {0 .. (2*M + 1)^d - 1}` with `(M + 1)^d <= 2 * (2 * L + 1) * |A|`. -/
theorem m11_elkin_chebyshev_unconditional (d M L : Nat) (hd : 1 <= d) (hM : 1 <= M) (hL : 1 <= L)
    (hL_bound : d * (M - 1) * M * (M + 2) * (M + 3) <= 90 * (L * L)) :
    ∃ A : Nat → Bool,
      Is3APFreeInt ((2 * M + 1) ^ d) A ∧
      (M + 1) ^ d <= 2 * (2 * L + 1) * cardInt ((2 * M + 1) ^ d) A :=
  m11_elkin_chebyshev_centered_behrend_lb d M L hd hM hL
    (nonvacuity_m11_elkin_chebyshev d M L hL_bound)

/-- Joint satisfiability (`nonvacuity`) witness for every `d, M : Nat` and any scale `s >= 1`
    with `d <= 90 * s^2`, taking `L = s * (M + 1)^2` (explicitly exhibiting the `Θ(√d · M^2)`
    shell-window regime). -/
theorem nonvacuity_m11_elkin_chebyshev_exists (d M s : Nat) (hs : 1 <= s)
    (hd_s : d <= 90 * (s * s)) :
    let L := s * ((M + 1) * (M + 1))
    1 <= L ∧
    2 * (d : Int) * coordV1 M (paraG M) <=
      (((M + 1) ^ 3 : Nat) : Int) * ((L * L : Nat) : Int) := by
  intro L
  constructor
  · have hM1 : 0 < (M + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos M)
    have hpos : 0 < L := Nat.mul_pos (by omega) hM1
    omega
  · apply nonvacuity_m11_elkin_chebyshev
    have hfac1 : (M - 1) * (M + 3) <= (M + 1) * (M + 1) := by
      cases M with
      | zero => omega
      | succ M' =>
        have he1 : (M' + 1 - 1) * (M' + 1 + 3) = M' * M' + 4 * M' := by grind
        have he2 : (M' + 1 + 1) * (M' + 1 + 1) = M' * M' + 4 * M' + 4 := by grind
        omega
    have hfac2 : M * (M + 2) <= (M + 1) * (M + 1) := by
      have he1 : M * (M + 2) = M * M + 2 * M := by grind
      have he2 : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by grind
      omega
    have hprod1 : ((M - 1) * (M + 3)) * (M * (M + 2)) <=
        ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) :=
      Nat.mul_le_mul hfac1 hfac2
    have hprod2 : d * (((M - 1) * (M + 3)) * (M * (M + 2))) <=
        (90 * (s * s)) * (((M + 1) * (M + 1)) * ((M + 1) * (M + 1))) :=
      Nat.mul_le_mul hd_s hprod1
    have hLhs : d * (M - 1) * M * (M + 2) * (M + 3) =
        d * (((M - 1) * (M + 3)) * (M * (M + 2))) := by grind
    have hRhs : 90 * (L * L) =
        (90 * (s * s)) * (((M + 1) * (M + 1)) * ((M + 1) * (M + 1))) := by
      dsimp only [L]
      grind
    rw [hLhs, hRhs]
    exact hprod2

end Erdos142.M11BehrendChebyshevElkin
