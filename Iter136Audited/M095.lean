set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M095 — Exact Universal Strictly-Convex Minimum-Range No-Go and Optimal Triangular Behrend Bound

- **Original atlas filename:** `Erdos142_OptimalTriangularBehrend_NoGo.lean`
- **Namespace:** `Erdos142.OptimalTriangularBehrendNoGo`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/proof-script issues (`omega` failing to unify
`m - (r + 1 + 1)` with `m - (r + 2)` in `convex_left_growth`, inline semicolon
tactic-block parsing, missing `Int.ofNat_le.mpr` before `push_cast`, `subst`
eliminating `M` instead of `m`, `natFinSum_swap` / `natFinSum_base_split` zero-case
simp loops, and `Int.le_total 1` splitting `diff = 1` into `Or.inr` in the strict
half-curvature step). No mathematical defects were found in any of the 17 original
theorem statements. All 17 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, accompanied by four supplementary
tightness theorems (`triG_strict_convex`, `triG_mid_eq_zero`,
`triG_end_eq_optimal`, and `universal_strictly_convex_min_range_tight`) proving that
`triG M` attains exact equality in the universal minimum-range bound for every `M`.

**Exact formal boundary:** This module machine-checks (1) the exact discrete
strictly-convex minimum-range lower bound `((M / 2) * (M / 2 + 1) : Int) <= 2 * (maxVal - minVal)`
for every `f : Nat -> Int` satisfying `f (a + 2) + f a >= 2 * f (a + 1) + 1` on `{0 .. M}`,
together with exact tightness for all `M : Nat` via the centered triangular parabola
`triG M`; and (2) the exact integer Behrend-type lower bound
`(M + 1)^d <= (d * ((M / 2) * (M / 2 + 1) / 2) + 1) * |A|` for a 3-AP-free subset
`A` of `{0 .. (2 * M + 1)^d - 1}`, attaining the 8x fewer shells relative to uncentered
`a^2` (2x fewer than centered `(a - M / 2)^2`). This is an exact finite-parameter
combinatorial bound for separable 1D strictly-convex shell functions; it does not rule
out non-separable or non-convex 3-AP-free constructions, does not formalize real-analytic
parameter optimization yielding `N * exp(-c * sqrt(log N))` or Elkin/Green-Wolf
improvements, and does not resolve Erdős Problem #142.
-/

namespace Erdos142.OptimalTriangularBehrendNoGo

/-! ### Part 1: Universal Strictly-Convex Minimum-Range No-Go Theorem (`max f - min f >= ⌊M/2⌋(⌊M/2⌋+1)/2`) -/

/-- Right-slope induction: if `f(m+1) - f(m) >= s0` and `f(a+2) - 2*f(a+1) + f(a) >= 1`,
    then `f(m + t) - f(m) >= t * s0 + t * (t - 1) / 2` (expressed integer-cleanly by multiplying by 2). -/
theorem convex_right_growth (f : Nat → Int) (M m : Nat) (s0 : Int)
    (hconv : ∀ a, a + 2 <= M → f (a + 2) + f a >= 2 * f (a + 1) + 1)
    (hfirst : m + 1 <= M → f (m + 1) - f m >= s0) :
    ∀ t, m + t <= M → 2 * (f (m + t) - f m) >= 2 * (t : Int) * s0 + (t : Int) * ((t : Int) - 1) := by
  have hslope : ∀ j, m + j + 1 <= M → f (m + j + 1) - f (m + j) >= s0 + (j : Int) := by
    intro j
    induction j with
    | zero =>
      intro hm
      simp only [Nat.add_zero, Int.ofNat_zero, Int.add_zero]
      exact hfirst hm
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hconv (m + r) (by omega)
      have e1 : m + (r + 1) + 1 = m + r + 2 := by omega
      have e2 : m + (r + 1) = m + r + 1 := by omega
      rw [e1, e2]
      push_cast
      omega
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ q ih =>
    intro hq
    have ih' := ih (by omega)
    have hs := hslope q (by omega)
    have he : m + (q + 1) = m + q + 1 := by omega
    rw [he]
    push_cast
    grind

/-- Left-slope induction: if `f(m - 1) - f(m) >= s0` and `f(a+2) + f(a) >= 2*f(a+1) + 1`,
    then `2 * (f(m - t) - f(m)) >= 2 * t * s0 + t * (t - 1)`. -/
theorem convex_left_growth (f : Nat → Int) (M m : Nat) (s0 : Int) (hmM : m <= M)
    (hconv : ∀ a, a + 2 <= M → f (a + 2) + f a >= 2 * f (a + 1) + 1)
    (hfirst : 1 <= m → f (m - 1) - f m >= s0) :
    ∀ t, t <= m → 2 * (f (m - t) - f m) >= 2 * (t : Int) * s0 + (t : Int) * ((t : Int) - 1) := by
  have hslope : ∀ j, j + 1 <= m → f (m - (j + 1)) - f (m - j) >= s0 + (j : Int) := by
    intro j
    induction j with
    | zero =>
      intro hm
      simp only [Nat.sub_zero, Int.ofNat_zero, Int.add_zero]
      exact hfirst hm
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hconv (m - (r + 2)) (by omega)
      have e0 : m - (r + 1 + 1) = m - (r + 2) := by omega
      have e1 : m - (r + 2) + 2 = m - r := by omega
      have e2 : m - (r + 2) + 1 = m - (r + 1) := by omega
      rw [e1, e2] at h2
      rw [e0]
      push_cast
      omega
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ q ih =>
    intro hq
    have ih' := ih (by omega)
    have hs := hslope q (by omega)
    push_cast
    grind

/-- Existence of a minimizer `m <= M` of `f` on `{0 .. M}`. -/
theorem exists_min_on_interval (f : Nat → Int) :
    ∀ M, ∃ m, m <= M ∧ ∀ a, a <= M → f m <= f a
  | 0 =>
    ⟨0, Nat.le_refl 0, fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0
      exact Int.le_refl _⟩
  | M + 1 => by
    match exists_min_on_interval f M with
    | ⟨m0, hm0, hmin0⟩ =>
      by_cases hcmp : f (M + 1) <= f m0
      · refine ⟨M + 1, Nat.le_refl _, fun a ha => ?_⟩
        by_cases he : a = M + 1
        · subst he
          exact Int.le_refl _
        · exact Int.le_trans hcmp (hmin0 a (by omega))
      · refine ⟨m0, by omega, fun a ha => ?_⟩
        by_cases he : a = M + 1
        · subst he
          omega
        · exact hmin0 a (by omega)

/-- **THEOREM 1 (EXACT UNIVERSAL STRICTLY-CONVEX MINIMUM-RANGE NO-GO THEOREM)**:
    For EVERY `M >= 0` and EVERY strictly convex `f : Nat → Int` (`f(a+2) + f(a) >= 2*f(a+1) + 1` on `{0..M}`),
    if `minVal <= f a <= maxVal` for all `a <= M`, then:
      `2 * (maxVal - minVal) >= (M / 2) * (M / 2 + 1)`
    (i.e. `maxVal - minVal >= (M / 2) * (M / 2 + 1) / 2`, tight for EVERY single `M >= 0`). -/
theorem universal_strictly_convex_min_range_nogo (M : Nat) (f : Nat → Int) (minVal maxVal : Int)
    (hbounds : ∀ a, a <= M → minVal <= f a ∧ f a <= maxVal)
    (hconv : ∀ a, a + 2 <= M → f (a + 2) + f a >= 2 * f (a + 1) + 1) :
    (((M / 2) * (M / 2 + 1) : Nat) : Int) <= 2 * (maxVal - minVal) := by
  match exists_min_on_interval f M with
  | ⟨m, hmM, hmin⟩ =>
    have hf0_le : f 0 <= maxVal := (hbounds 0 (Nat.zero_le M)).2
    have hfM_le : f M <= maxVal := (hbounds M (Nat.le_refl M)).2
    have hfm_ge : minVal <= f m := (hbounds m hmM).1
    let k := M / 2
    by_cases hcaseR : m < M ∧ f (m + 1) - f m >= 1
    · have hR := convex_right_growth f M m 1 hconv (fun _ => hcaseR.2) (M - m) (by omega)
      have hL := convex_left_growth f M m 0 hmM hconv
        (fun hm1 => by
          have := hmin (m - 1) (by omega)
          omega) m (Nat.le_refl m)
      rw [Nat.add_sub_of_le hmM] at hR
      rw [Nat.sub_self] at hL
      by_cases hmk : m <= k
      · have hge : k <= M - m := by
          unfold k
          omega
        have hmono : (k : Int) * ((k : Int) + 1) <= ((M - m : Nat) : Int) * (((M - m : Nat) : Int) + 1) := by
          have h1 : k * (k + 1) <= (M - m) * (M - m + 1) := Nat.mul_le_mul hge (Nat.add_le_add_right hge 1)
          have h2 : ((k * (k + 1) : Nat) : Int) <= (((M - m) * (M - m + 1) : Nat) : Int) := Int.ofNat_le.mpr h1
          push_cast at h2
          exact h2
        push_cast
        grind
      · have hge : k + 1 <= m := by
          unfold k
          omega
        have hmono : (k : Int) * ((k : Int) + 1) <= (m : Int) * ((m : Int) - 1) := by
          have h1 : k * (k + 1) <= (m - 1) * m := Nat.mul_le_mul (by omega) (by omega)
          have hs := Int.ofNat_sub (by omega : 1 <= m)
          have h2 : ((k * (k + 1) : Nat) : Int) <= (((m - 1) * m : Nat) : Int) := Int.ofNat_le.mpr h1
          push_cast at h2
          rw [hs] at h2
          grind
        push_cast
        grind
    · have hR := convex_right_growth f M m 0 hconv
        (fun hm1 => by
          have := hmin (m + 1) hm1
          omega) (M - m) (by omega)
      rw [Nat.add_sub_of_le hmM] at hR
      by_cases hm0 : m = 0
      · subst hm0
        by_cases hM1 : M <= 1
        · have hk0 : M / 2 = 0 := by omega
          rw [hk0]
          simp only [Nat.zero_mul, Int.ofNat_zero]
          have := hbounds 0 (Nat.zero_le M)
          omega
        · have hge : k + 1 <= M := by
            unfold k
            omega
          have hmono : (k : Int) * ((k : Int) + 1) <= (M : Int) * ((M : Int) - 1) := by
            have h1 : k * (k + 1) <= (M - 1) * M := Nat.mul_le_mul (by omega) (by omega)
            have hs := Int.ofNat_sub (by omega : 1 <= M)
            have h2 : ((k * (k + 1) : Nat) : Int) <= (((M - 1) * M : Nat) : Int) := Int.ofNat_le.mpr h1
            push_cast at h2
            rw [hs] at h2
            grind
          simp only [Nat.sub_zero] at hR
          push_cast
          grind
      · by_cases hmM_eq : m = M
        · subst m
          have hL := convex_left_growth f M M 0 (Nat.le_refl M) hconv
            (fun _ => by
              have := hmin (M - 1) (by omega)
              omega) M (Nat.le_refl M)
          rw [Nat.sub_self] at hL
          by_cases hM1 : M <= 1
          · have hk0 : M / 2 = 0 := by omega
            rw [hk0]
            simp only [Nat.zero_mul, Int.ofNat_zero]
            have := hbounds 0 (Nat.zero_le M)
            omega
          · have hmono : (k : Int) * ((k : Int) + 1) <= (M : Int) * ((M : Int) - 1) := by
              have h1 : k * (k + 1) <= (M - 1) * M := Nat.mul_le_mul (by unfold k; omega) (by unfold k; omega)
              have hs := Int.ofNat_sub (by omega : 1 <= M)
              have h2 : ((k * (k + 1) : Nat) : Int) <= (((M - 1) * M : Nat) : Int) := Int.ofNat_le.mpr h1
              push_cast at h2
              rw [hs] at h2
              grind
            push_cast
            grind
        · have hfm1_eq : f (m + 1) = f m := by
            have := hmin (m + 1) (by omega)
            omega
          have hleft1 : f (m - 1) - f m >= 1 := by
            have hc := hconv (m - 1) (by omega)
            have e1 : m - 1 + 2 = m + 1 := by omega
            have e2 : m - 1 + 1 = m := by omega
            rw [e1, e2, hfm1_eq] at hc
            omega
          have hL := convex_left_growth f M m 1 hmM hconv (fun _ => hleft1) m (Nat.le_refl m)
          rw [Nat.sub_self] at hL
          by_cases hmk : k <= m
          · have hmono : (k : Int) * ((k : Int) + 1) <= (m : Int) * ((m : Int) + 1) := by
              have h1 : k * (k + 1) <= m * (m + 1) := Nat.mul_le_mul hmk (Nat.add_le_add_right hmk 1)
              have h2 : ((k * (k + 1) : Nat) : Int) <= ((m * (m + 1) : Nat) : Int) := Int.ofNat_le.mpr h1
              push_cast at h2
              exact h2
            push_cast
            grind
          · have hge : k + 1 <= M - m := by
              unfold k
              omega
            have hmono : (k : Int) * ((k : Int) + 1) <= ((M - m : Nat) : Int) * (((M - m : Nat) : Int) - 1) := by
              have h1 : k * (k + 1) <= (M - m - 1) * (M - m) := Nat.mul_le_mul (by omega) (by omega)
              have hs := Int.ofNat_sub (by omega : 1 <= M - m)
              have h2 : ((k * (k + 1) : Nat) : Int) <= (((M - m - 1) * (M - m) : Nat) : Int) := Int.ofNat_le.mpr h1
              push_cast at h2
              rw [hs] at h2
              grind
            push_cast
            grind

/-! ### Part 2: Exact 8x-Sharper Optimal Triangular Behrend Construction (`triG M a`) -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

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
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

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
    have hsplit : ∀ k, natFinSum f (b * m + k) = natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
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
    rw [← natFinSum_add (fun r => natFinSum (fun q => f (r + b * q)) m) (fun r => f (r + b * m)) b]
    apply natFinSum_congr b
    intro r _
    simp [natFinSum]

/-- Exact Optimal Centered Triangular Parabola `triG M a` on `{0 .. M}` (always `>= 0` in `Nat`):
    let `r = (M + 1) / 2`.
    * If `r <= a`: `(a - r) * (a - r + 1) / 2`,
    * If `a < r`:  `(r - a - 1) * (r - a) / 2`.
    Matches `((a - r) * (a - r + 1)) / 2` identically on `Int`. -/
def triG (M a : Nat) : Nat :=
  let r := (M + 1) / 2
  if r <= a then (a - r) * (a - r + 1) / 2 else (r - a - 1) * (r - a) / 2

theorem two_mul_triG_eq (M a : Nat) :
    2 * ((triG M a : Nat) : Int) = ((a : Int) - (((M + 1) / 2 : Nat) : Int)) * ((a : Int) - (((M + 1) / 2 : Nat) : Int) + 1) := by
  let r := (M + 1) / 2
  have heven : ∀ n, 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    intro n
    have hmod : (n * (n + 1)) % 2 = 0 := by
      by_cases h : n % 2 = 0
      · simp [Nat.mul_mod, h]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [Nat.mul_mod, h1]
    omega
  unfold triG
  change 2 * ((if r <= a then (a - r) * (a - r + 1) / 2 else (r - a - 1) * (r - a) / 2 : Nat) : Int) = _
  by_cases hra : r <= a
  · simp only [hra, ite_true]
    have h1 := heven (a - r)
    have hs := Int.ofNat_sub hra
    have hc : (2 : Int) * (((a - r) * (a - r + 1) / 2 : Nat) : Int) = (((a - r) * (a - r + 1) : Nat) : Int) := by
      omega
    rw [Int.natCast_mul, Int.natCast_add, hs] at hc
    exact hc
  · simp only [hra, ite_false]
    have h1 := heven (r - a - 1)
    have he : r - a - 1 + 1 = r - a := by omega
    rw [he] at h1
    have hc : (2 : Int) * (((r - a - 1) * (r - a) / 2 : Nat) : Int) = (((r - a - 1) * (r - a) : Nat) : Int) := by
      omega
    have hs2 := Int.ofNat_sub (by omega : a <= r)
    rw [Int.natCast_mul] at hc
    have hre : ((r - a - 1 : Nat) : Int) = (r : Int) - (a : Int) - 1 := by omega
    rw [hre, hs2] at hc
    grind

/-- **EXACT HALF-CURVATURE IDENTITY**: `triG M x + triG M z = 2 * triG M y + (x - y)^2` whenever `x + z = 2 * y`. -/
theorem triG_exact_half_curvature (M x y z : Nat) (hap : x + z = 2 * y) :
    ((triG M x : Nat) : Int) + ((triG M z : Nat) : Int) =
    2 * ((triG M y : Nat) : Int) + ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) := by
  have hx := two_mul_triG_eq M x
  have hy := two_mul_triG_eq M y
  have hz := two_mul_triG_eq M z
  have hapI : (x : Int) + (z : Int) = 2 * (y : Int) := by omega
  grind

/-- **EXACT GLOBAL RANGE OPTIMALITY**: `∀ a <= M, triG M a <= (M / 2) * (M / 2 + 1) / 2`. -/
theorem triG_le_optimal_bound (M a : Nat) (ha : a <= M) :
    triG M a <= (M / 2) * (M / 2 + 1) / 2 := by
  unfold triG
  dsimp only
  split
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Supplementary tightness helper: `triG M` has constant discrete second difference `1`. -/
theorem triG_strict_convex (M a : Nat) :
    ((triG M (a + 2) : Nat) : Int) + ((triG M a : Nat) : Int) =
    2 * ((triG M (a + 1) : Nat) : Int) + 1 := by
  have hc := triG_exact_half_curvature M a (a + 1) (a + 2) (by omega)
  push_cast at hc
  omega

/-- Supplementary tightness helper: `triG M` attains `0` at `a = M / 2 <= M`. -/
theorem triG_mid_eq_zero (M : Nat) : triG M (M / 2) = 0 := by
  unfold triG
  dsimp only
  split
  · have h0 : M / 2 - (M + 1) / 2 = 0 := by omega
    rw [h0]
  · have h0 : (M + 1) / 2 - M / 2 - 1 = 0 := by omega
    rw [h0]
    simp

/-- Supplementary tightness helper: `triG M` attains `(M / 2) * (M / 2 + 1) / 2` at `a = M`. -/
theorem triG_end_eq_optimal (M : Nat) : triG M M = (M / 2) * (M / 2 + 1) / 2 := by
  unfold triG
  have hle : (M + 1) / 2 <= M := by omega
  have hsub : M - (M + 1) / 2 = M / 2 := by omega
  simp only [hle, ite_true, hsub]

/-- **EXACT TIGHTNESS & NON-VACUITY OF THEOREM 1**: For EVERY `M : Nat`, the function
    `fun a => (triG M a : Int)` satisfies both hypotheses of `universal_strictly_convex_min_range_nogo`
    with `minVal = 0` and `maxVal = (M / 2) * (M / 2 + 1) / 2`, attaining exact equality
    `2 * (maxVal - minVal) = (M / 2) * (M / 2 + 1)`. -/
theorem universal_strictly_convex_min_range_tight (M : Nat) :
    ∃ f : Nat → Int,
      (∀ a, a <= M → (0 : Int) <= f a ∧ f a <= (((M / 2) * (M / 2 + 1) / 2 : Nat) : Int)) ∧
      (∀ a, a + 2 <= M → f (a + 2) + f a >= 2 * f (a + 1) + 1) ∧
      f (M / 2) = 0 ∧
      f M = (((M / 2) * (M / 2 + 1) / 2 : Nat) : Int) ∧
      2 * ((((M / 2) * (M / 2 + 1) / 2 : Nat) : Int) - 0) = (((M / 2) * (M / 2 + 1) : Nat) : Int) := by
  refine ⟨fun a => (triG M a : Int), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (triG_le_optimal_bound M a ha)⟩
  · intro a _
    dsimp only
    have hc := triG_strict_convex M a
    omega
  · simp [triG_mid_eq_zero M]
  · simp [triG_end_eq_optimal M]
  · have hmod : ((M / 2) * (M / 2 + 1)) % 2 = 0 := by
      by_cases h : (M / 2) % 2 = 0
      · simp [Nat.mul_mod, h]
      · have h1 : (M / 2 + 1) % 2 = 0 := by omega
        simp [Nat.mul_mod, h1]
    have heven : 2 * ((M / 2) * (M / 2 + 1) / 2) = (M / 2) * (M / 2 + 1) := by omega
    have hc : ((2 * ((M / 2) * (M / 2 + 1) / 2) : Nat) : Int) = (((M / 2) * (M / 2 + 1) : Nat) : Int) := by
      rw [heven]
    omega

def digitAt (b x i : Nat) : Nat := (x / b ^ i) % b

def inBox (b M : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % b <= M) && inBox b M d (x / b)

def triShell (b M d x : Nat) : Nat := natFinSum (fun i => triG M (digitAt b x i)) d

def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true → x + z = 2 * y → x = y

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

theorem nat_pigeonhole_max (f : Nat → Nat) :
    ∀ K, 0 < K → ∃ R, R < K ∧ natFinSum f K <= K * f R
  | 0, h => absurd h (Nat.not_lt_zero 0)
  | 1, _ => ⟨0, by omega, by simp [natFinSum]⟩
  | K + 2, _ => by
    match nat_pigeonhole_max f (K + 1) (by omega) with
    | ⟨R0, _, hle0⟩ =>
      by_cases hcmp : f R0 <= f (K + 1)
      · refine ⟨K + 1, by omega, ?_⟩
        change natFinSum f (K + 1) + f (K + 1) <= (K + 1 + 1) * f (K + 1)
        have hmul := Nat.mul_le_mul_left (K + 1) hcmp
        rw [Nat.succ_mul]
        omega
      · refine ⟨R0, by omega, ?_⟩
        change natFinSum f (K + 1) + f (K + 1) <= (K + 1 + 1) * f R0
        rw [Nat.succ_mul]
        omega

/-- **THEOREM 2 (EXACT 8x-SHARPER OPTIMAL TRIANGULAR BEHREND BOUND — ATTAINS THE UNIVERSAL CONVEX-SLAB NO-GO LIMIT)**:
    For EVERY `d, M : Nat`, there EXISTS a 3-AP-free subset `A ⊆ {0 .. (2*M + 1)^d - 1}` satisfying:
      `(d * ((M / 2) * (M / 2 + 1) / 2) + 1) * |A| >= (M + 1)^d`. -/
theorem triangular_behrend_exact_8x_optimal_lb (d M : Nat) :
    ∃ A : Nat → Bool,
      Is3APFreeInt ((2 * M + 1) ^ d) A ∧
      (M + 1) ^ d <= (d * ((M / 2) * (M / 2 + 1) / 2) + 1) * cardInt ((2 * M + 1) ^ d) A := by
  let b := 2 * M + 1
  let N := b ^ d
  let K1 := (M / 2) * (M / 2 + 1) / 2
  let K := d * K1 + 1
  have hb : 0 < b := by omega
  have hin_iff : ∀ k x, inBox b M k x = true ↔ x < b ^ k ∧ ∀ i, i < k → digitAt b x i <= M := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [inBox]
    | succ q ih =>
      intro x
      simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (x / b)]
      have hsh : ∀ r, digitAt b x (r + 1) = digitAt b (x / b) r := fun r => by
        unfold digitAt
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      constructor
      · intro ⟨h0, hdiv, hall⟩
        refine ⟨?_, ?_⟩
        · have hmod_lt := Nat.mod_lt x hb
          have hmul_le := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hdiv)
          rw [Nat.succ_mul] at hmul_le
          have hdiv_mod := Nat.div_add_mod x b
          rw [Nat.mul_comm b (x / b)] at hdiv_mod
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
        · have h0 := hall 0 (Nat.zero_lt_succ q)
          unfold digitAt at h0
          simp only [Nat.pow_zero, Nat.div_one] at h0
          exact h0
        · rw [Nat.pow_succ] at hx
          exact (Nat.div_lt_iff_lt_mul hb).mpr hx
        · intro r hr
          rw [← hsh r]
          exact hall (r + 1) (by omega)
  have hbox_card : ∀ k, natFinSum (fun x => if inBox b M k x then 1 else 0) (b ^ k) = (M + 1) ^ k := by
    intro k
    induction k with
    | zero => simp [inBox, natFinSum]
    | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_comm, natFinSum_base_split b hb]
      have h1 : ∀ r, r < b →
          natFinSum (fun t => if inBox b M (q + 1) (r + b * t) then 1 else 0) (b ^ q) =
          if r <= M then (M + 1) ^ q else 0 := by
        intro r hr
        have hc : ∀ t, t < b ^ q →
            (if inBox b M (q + 1) (r + b * t) then 1 else 0) =
            if r <= M then (if inBox b M q t then 1 else 0) else 0 := by
          intro t _
          change (if (decide ((r + b * t) % b <= M) && inBox b M q ((r + b * t) / b)) = true then 1 else 0) = _
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
              Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
          by_cases hle : r <= M <;> simp [hle]
        rw [natFinSum_congr (b ^ q) hc]
        by_cases hle : r <= M
        · simp [hle, ih]
        · simp [hle, natFinSum_zero]
      rw [natFinSum_congr b h1]
      have hsp : ∀ n,
          natFinSum (fun r => if r <= M then (M + 1) ^ q else 0) n =
          (if n <= M + 1 then n else M + 1) * (M + 1) ^ q := by
        intro n
        induction n with
        | zero => simp [natFinSum]
        | succ t iht =>
          simp only [natFinSum]
          rw [iht]
          by_cases ht : t <= M
          · have h1' : t <= M + 1 := by omega
            have h2' : t + 1 <= M + 1 := by omega
            simp [ht, h1', h2', Nat.add_mul, Nat.one_mul]
          · have h1' : ¬(t + 1 <= M + 1) := by omega
            by_cases he : t = M + 1
            · subst he
              simp [ht, h1']
            · have h2' : ¬(t <= M + 1) := by omega
              simp [ht, h1', h2']
      have hres := hsp b
      have hnot : ¬(b <= M + 1) ∨ b = M + 1 := by omega
      cases hnot with
      | inl h =>
        rw [hres]
        simp [h, Nat.pow_succ, Nat.mul_comm]
      | inr h =>
        rw [hres, h]
        simp [Nat.pow_succ, Nat.mul_comm]
  have hnc : ∀ k x y z, inBox b M k x = true → inBox b M k y = true → inBox b M k z = true →
      x + z = 2 * y → ∀ i, i < k → digitAt b x i + digitAt b z i = 2 * digitAt b y i := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ _ _ _ _ hi
      omega
    | succ q ih =>
      intro x y z hx hy hz hsum i hi
      have ⟨hx0, hx'⟩ := (Bool.and_eq_true _ _).mp hx
      have hxM : x % b <= M := of_decide_eq_true hx0
      have ⟨hy0, hy'⟩ := (Bool.and_eq_true _ _).mp hy
      have hyM : y % b <= M := of_decide_eq_true hy0
      have ⟨hz0, hz'⟩ := (Bool.and_eq_true _ _).mp hz
      have hzM : z % b <= M := of_decide_eq_true hz0
      have hmod : x % b + z % b = 2 * (y % b) := by
        have h1 : (x + z) % b = (2 * y) % b := by rw [hsum]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : x % b + z % b < b)] at h1
        by_cases h2 : 2 < b
        · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : 2 * (y % b) < b)] at h1
          exact h1
        · omega
      have hdiv : x / b + z / b = 2 * (y / b) := by
        have dx := Nat.div_add_mod x b
        have dy := Nat.div_add_mod y b
        have dz := Nat.div_add_mod z b
        exact Nat.eq_of_mul_eq_mul_left hb (by grind)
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
        exact ih (x / b) (y / b) (z / b) hx' hy' hz' hdiv r (by omega)
  have hdeq : ∀ k x y, x < b ^ k → y < b ^ k → (∀ i, i < k → digitAt b x i = digitAt b y i) → x = y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy _
      simp at hx hy
      omega
    | succ q ih =>
      intro x y hx hy hall
      have h0 := hall 0 (Nat.zero_lt_succ q)
      unfold digitAt at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have hsh : ∀ u r, digitAt b u (r + 1) = digitAt b (u / b) r := fun u r => by
        unfold digitAt
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [Nat.pow_succ] at hx hy
      have hd := ih (x / b) (y / b)
        ((Nat.div_lt_iff_lt_mul hb).mpr hx)
        ((Nat.div_lt_iff_lt_mul hb).mpr hy)
        (fun r hr => by
          rw [← hsh x r, ← hsh y r]
          exact hall (r + 1) (by omega))
      have dx := Nat.div_add_mod x b
      have dy := Nat.div_add_mod y b
      rw [hd, h0] at dx
      omega
  let shellSize : Nat → Nat := fun R => cardInt N (fun x => inBox b M d x && decide (triShell b M d x = R))
  have hsum_eq : natFinSum shellSize K = (M + 1) ^ d := by
    unfold shellSize cardInt
    rw [natFinSum_swap]
    have hx : ∀ x, x < N →
        natFinSum (fun R => if inBox b M d x && decide (triShell b M d x = R) then 1 else 0) K =
        if inBox b M d x then 1 else 0 := by
      intro x _
      cases hbx : inBox b M d x
      · simp only [Bool.false_and]
        exact natFinSum_zero K
      · have ⟨_, hall⟩ := (hin_iff d x).mp hbx
        have hlt : triShell b M d x < K := by
          unfold triShell K K1
          have hmono := natFinSum_mono d (fun i hi => triG_le_optimal_bound M (digitAt b x i) (hall i hi))
          rw [natFinSum_const] at hmono
          omega
        have hc : ∀ R, R < K →
            (if true && decide (triShell b M d x = R) then 1 else 0) =
            if R = triShell b M d x then 1 else 0 := by
          intro R _
          by_cases he : R = triShell b M d x <;> simp [he, eq_comm]
        rw [natFinSum_congr K hc, natFinSum_indicator (fun _ => 1) (triShell b M d x) K hlt]
        simp
    rw [natFinSum_congr N hx]
    exact hbox_card d
  match nat_pigeonhole_max shellSize K (by omega) with
  | ⟨R, _, hge⟩ =>
    rw [hsum_eq] at hge
    refine ⟨fun x => inBox b M d x && decide (triShell b M d x = R), ?_, hge⟩
    intro x y z _ _ _ hx hy hz hap
    have ⟨hbx, hRx⟩ := (Bool.and_eq_true _ _).mp hx
    have ⟨hby, hRy⟩ := (Bool.and_eq_true _ _).mp hy
    have ⟨hbz, hRz⟩ := (Bool.and_eq_true _ _).mp hz
    have ⟨hx_lt, _⟩ := (hin_iff d x).mp hbx
    have ⟨hy_lt, _⟩ := (hin_iff d y).mp hby
    have hdig_ap := hnc d x y z hbx hby hbz hap
    apply hdeq d x y hx_lt hy_lt
    intro i0 hi0
    by_cases he : digitAt b x i0 = digitAt b y i0
    · exact he
    · exfalso
      have hpt : ∀ i, i < d → 2 * triG M (digitAt b y i) <= triG M (digitAt b x i) + triG M (digitAt b z i) := by
        intro i hi
        have hc := triG_exact_half_curvature M (digitAt b x i) (digitAt b y i) (digitAt b z i) (hdig_ap i hi)
        have hnn : (0 : Int) <= ((digitAt b x i : Int) - (digitAt b y i : Int)) * ((digitAt b x i : Int) - (digitAt b y i : Int)) := by
          match Int.le_total 0 ((digitAt b x i : Int) - (digitAt b y i : Int)) with
          | Or.inl h => exact Int.mul_nonneg h h
          | Or.inr h =>
            have hn : 0 <= -((digitAt b x i : Int) - (digitAt b y i : Int)) := by omega
            have h1 := Int.mul_nonneg hn hn
            have h2 : (-((digitAt b x i : Int) - (digitAt b y i : Int))) * (-((digitAt b x i : Int) - (digitAt b y i : Int))) =
                ((digitAt b x i : Int) - (digitAt b y i : Int)) * ((digitAt b x i : Int) - (digitAt b y i : Int)) := by
              simp [Int.neg_mul, Int.mul_neg]
            omega
        omega
      have hst : 2 * triG M (digitAt b y i0) < triG M (digitAt b x i0) + triG M (digitAt b z i0) := by
        have hc := triG_exact_half_curvature M (digitAt b x i0) (digitAt b y i0) (digitAt b z i0) (hdig_ap i0 hi0)
        have hpos : (1 : Int) <= ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) * ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) := by
          match Int.le_total 0 ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) with
          | Or.inl h =>
            have h1p : 1 <= (digitAt b x i0 : Int) - (digitAt b y i0 : Int) := by omega
            have hmul := Int.mul_le_mul h1p h1p (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have h2 : (-((digitAt b x i0 : Int) - (digitAt b y i0 : Int))) * (-((digitAt b x i0 : Int) - (digitAt b y i0 : Int))) =
                ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) * ((digitAt b x i0 : Int) - (digitAt b y i0 : Int)) := by
              simp [Int.neg_mul, Int.mul_neg]
            omega
        omega
      have hlt_s : ∀ k, (∀ i, i < k → 2 * triG M (digitAt b y i) <= triG M (digitAt b x i) + triG M (digitAt b z i)) →
          ∀ j, j < k → 2 * triG M (digitAt b y j) < triG M (digitAt b x j) + triG M (digitAt b z j) →
          natFinSum (fun i => 2 * triG M (digitAt b y i)) k < natFinSum (fun i => triG M (digitAt b x i) + triG M (digitAt b z i)) k := by
        intro k
        induction k with
        | zero =>
          intro _ _ hj
          omega
        | succ q ih =>
          intro hle j hj hltj
          simp only [natFinSum]
          by_cases hje : j = q
          · subst j
            have := natFinSum_mono q (fun i hi => hle i (Nat.lt_succ_of_lt hi))
            omega
          · have := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi)) j (by omega) hltj
            have := hle q (Nat.lt_succ_self q)
            omega
      have hlt := hlt_s d hpt i0 hi0 hst
      rw [natFinSum_add] at hlt
      have h2_mul : ∀ k, natFinSum (fun i => 2 * triG M (digitAt b y i)) k =
          2 * natFinSum (fun i => triG M (digitAt b y i)) k := by
        intro k
        induction k with
        | zero => simp [natFinSum]
        | succ q ih =>
          simp only [natFinSum]
          rw [ih]
          omega
      have h2y : natFinSum (fun i => 2 * triG M (digitAt b y i)) d = 2 * triShell b M d y := h2_mul d
      rw [h2y] at hlt
      have e1 : triShell b M d x = R := of_decide_eq_true hRx
      have e2 : triShell b M d y = R := of_decide_eq_true hRy
      have e3 : triShell b M d z = R := of_decide_eq_true hRz
      unfold triShell at e1 e2 e3 hlt
      omega

end Erdos142.OptimalTriangularBehrendNoGo
