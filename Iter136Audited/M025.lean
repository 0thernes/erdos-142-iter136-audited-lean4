set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M025 — Universal Alon–Füredi / Chevalley–Warning Top-Degree Barrier on `F_p^m`

- **Original atlas filename:** `Universal_kAP_PolyDegreeBarrier.lean`
- **Namespace:** `Erdos142.PolyDegreeBarrier`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module establishes
an asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to two tactic/parser issues in the elementary finite-sum
preamble: (1) the `m = 0` branch of `finSum_swap` simplified both sides before
rewriting by the induction hypothesis, and (2) `finSum_indicator` placed `; simp [hne]`
on the same line as `have hne : i ≠ M := by omega`, causing `; simp [hne]` to parse
inside `by omega`. No mathematical defects were found in any of the 16 original
theorem statements. All 16 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, accompanied by 5 supplementary theorems
proving unconditional `(p - 1)^m` cancellation mod `p` for all `p >= 2`
(`cancel_pred_pow`) and explicit all-dimension non-vacuity witnesses
(`evalPolyM_deltaZeroCoeff`, `nonvacuity_universal_vanishing`, `f5_flt_spec`,
`nonvacuity_f5_4ap_universal_degree_8n`) via the reduced indicator polynomial
`∏_{i=0}^{m-1} (1 - x_i^{p-1})` over `F_p^m`.

**Exact formal boundary:** This module machine-checks the classical finite-field
top-monomial extraction identity on `F_p^m` (`sum_monomP_eq_top`,
`sum_evalPolyM_eq_top_coeff`), the resulting Alon–Füredi / Combinatorial
Nullstellensatz degree-`m * (p - 1)` non-vanishing barrier for reduced polynomials
vanishing on `F_p^m \ {0}` with `P(0) ≢ 0 (mod p)`
(`universal_vanishing_top_degree_nonzero`), and its concrete instantiation at
`p = 5, m = 2 * n` yielding exact top degree `8 * n`
(`f5_4ap_universal_degree_8n`). The linear-algebraic identification of the
codimension-`2n` transverse quotient of the 4-AP subspace in `(F_5^n)^4` with
`F_5^(2n)`, general primality proofs of the 1D power-sum property `hpow1d` for
arbitrary primes `p`, and slice-rank upper bounds are external to this Lean file.
-/

namespace Erdos142.PolyDegreeBarrier

/-! ### Part 1: Finite Sums mod `p` & Base-`p` Power-Sum Extraction -/

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => finSum f k + f k

theorem finSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → finSum f k = finSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [finSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_zero : ∀ k, finSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [finSum, finSum_zero k]

theorem finSum_add (f g : Nat → Nat) :
    ∀ k, finSum (fun i => f i + g i) k = finSum f k + finSum g k
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_add f g k]
    omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => c * f i) k = c * finSum f k
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_mul_left c f k, Nat.mul_add]

theorem finSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, finSum (fun i => f i * c) k = finSum f k * c
  | 0 => by simp [finSum]
  | k + 1 => by
    simp only [finSum]
    rw [finSum_mul_right c f k, Nat.add_mul]

theorem finSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, finSum (fun i => finSum (fun j => F i j) k) m =
           finSum (fun j => finSum (fun i => F i j) m) k
  | 0, k => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, k => by
    simp only [finSum]
    rw [finSum_swap F m k, finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) k]

theorem finSum_mod_congr (p : Nat) {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % p = g i % p) → finSum f k % p = finSum g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [finSum]
    rw [Nat.add_mod, finSum_mod_congr p k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

theorem finSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → finSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [finSum]
    by_cases heq : M = x0
    · subst heq
      have hz : finSum (fun i => if i = M then g i else 0) M = 0 := by
        calc finSum (fun i => if i = M then g i else 0) M
            = finSum (fun _ => 0) M := finSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := finSum_zero M
      simp [hz]
    · simp [heq, finSum_indicator g x0 M (by omega)]

theorem finSum_base_p_split (p : Nat) (g : Nat → Nat) :
    ∀ m, finSum g (p * m) = finSum (fun r => finSum (fun q => g (r + p * q)) m) p
  | 0 => by
    simp only [Nat.mul_zero, finSum]
    have hz : finSum (fun _ => 0) p = 0 := finSum_zero p
    exact hz.symm
  | m + 1 => by
    have hmul : p * (m + 1) = p * m + p := Nat.mul_succ p m
    rw [hmul]
    have hadd_sp : ∀ a b (f : Nat → Nat),
        finSum f (a + b) = finSum f a + finSum (fun r => f (a + r)) b := by
      intro a b f
      induction b with
      | zero => simp [finSum]
      | succ k ihk =>
        have he : a + (k + 1) = (a + k) + 1 := by omega
        rw [he]
        simp only [finSum]
        rw [ihk]
        omega
    rw [hadd_sp (p * m) p g, finSum_base_p_split p g m]
    have hc : finSum (fun r => g (p * m + r)) p = finSum (fun r => g (r + p * m)) p :=
      finSum_congr p (fun r _ => by rw [Nat.add_comm])
    rw [hc, ← finSum_add]
    apply finSum_congr p
    intro r _
    simp only [finSum]

/-! ### Part 2: Reduced Multivariate Polynomial Evaluation on `F_p^m` & Top-Monomial Sum Identity -/

/-- Monomial value `x^α mod p` where `α, x < p^m` are base-`p` vectors of length `m` (with `0^0 = 1`). -/
def monomP (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | m + 1, a, x => ((x % p) ^ (a % p) * monomP p m (a / p) (x / p)) % p

/-- Total degree of base-`p` exponent vector `α < p^m`. -/
def degP (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, a => a % p + degP p m (a / p)

/-- Reduced polynomial evaluation `P(x) = ∑_{α < p^m} coeffs α * monomP p m α x` over `F_p`. -/
def evalPolyM (p m : Nat) (coeffs : Nat → Nat) (x : Nat) : Nat :=
  finSum (fun a => coeffs a * monomP p m a x) (p ^ m)

private theorem pred_mul_split (p k : Nat) (hp : 1 <= p) (hk : 1 <= k) :
    p * k - 1 = (p - 1) + p * (k - 1) := by
  have h1 : p * (k - 1) + p = p * k := by
    calc p * (k - 1) + p
        = p * (k - 1) + p * 1 := by rw [Nat.mul_one]
      _ = p * (k - 1 + 1) := (Nat.mul_add p (k - 1) 1).symm
      _ = p * k := by rw [Nat.sub_add_cancel hk]
  omega

theorem degP_top (p : Nat) (hp : 1 <= p) : ∀ m, degP p m (p ^ m - 1) = m * (p - 1)
  | 0 => by simp [degP]
  | m + 1 => by
    simp only [degP]
    have hpos : 1 <= p ^ m := Nat.pow_pos (by omega)
    have hsplit : p ^ (m + 1) - 1 = (p - 1) + p * (p ^ m - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact pred_mul_split p (p ^ m) hp hpos
    rw [hsplit]
    have hm : ((p - 1) + p * (p ^ m - 1)) % p = p - 1 := by
      rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd : ((p - 1) + p * (p ^ m - 1)) / p = p ^ m - 1 := by
      rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hm, hd, degP_top p hp m]
    grind

/-- **EXACT MONOMIAL SUM IDENTITY ON `F_p^m`**:
    Given the 1D prime power-sum property `hpow1d : ∀ e < p, (∑_{r < p} r^e) % p = if e = p - 1 then p - 1 else 0`,
    for EVERY `m` and EVERY exponent `α < p^m`:
      `(∑_{x < p^m} monomP p m α x) % p = if α = p^m - 1 then (p - 1)^m % p else 0`. -/
theorem sum_monomP_eq_top (p : Nat) (hp : 2 <= p)
    (hpow1d : ∀ e, e < p → finSum (fun r => r ^ e) p % p = if e = p - 1 then p - 1 else 0) :
    ∀ m a, a < p ^ m →
      finSum (fun x => monomP p m a x) (p ^ m) % p =
        if a = p ^ m - 1 then ((p - 1) ^ m) % p else 0
  | 0, a, ha => by
    have ha0 : a = 0 := by
      simp at ha
      omega
    subst ha0
    simp [finSum, monomP]
  | m + 1, a, ha => by
    have hpm : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpm, finSum_base_p_split p]
    have ha_div : a / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at ha
      exact Nat.div_lt_of_lt_mul ha
    have hfac :
        finSum (fun r => finSum (fun q => monomP p (m + 1) a (r + p * q)) (p ^ m)) p % p =
        (finSum (fun r => r ^ (a % p)) p * finSum (fun q => monomP p m (a / p) q) (p ^ m)) % p := by
      rw [← finSum_mul_right]
      apply finSum_mod_congr p p
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_mod_congr p (p ^ m)
      intro q _
      simp only [monomP]
      have hm : (r + p * q) % p = r := by
        rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hd : (r + p * q) / p = q := by
        rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hm, hd, Nat.mod_mod]
    rw [hfac, Nat.mul_mod, hpow1d (a % p) (Nat.mod_lt a (by omega)), sum_monomP_eq_top p hp hpow1d m (a / p) ha_div]
    have htop_eq : p * p ^ m - 1 = (p - 1) + p * (p ^ m - 1) :=
      pred_mul_split p (p ^ m) (by omega) (Nat.pow_pos (by omega))
    by_cases hlow : a % p = p - 1
    · by_cases hhi : a / p = p ^ m - 1
      · have ha_top : a = p * p ^ m - 1 := by
          have hdm := Nat.div_add_mod a p
          rw [hhi, hlow] at hdm
          omega
        simp only [hlow, hhi, ite_true]
        rw [ha_top]
        simp only [ite_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]
      · have ha_ne : a ≠ p * p ^ m - 1 := by
          intro heq
          have hd_eq : a / p = (p * p ^ m - 1) / p := congrArg (· / p) heq
          rw [htop_eq, Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.zero_add] at hd_eq
          exact hhi hd_eq
        simp [hlow, hhi, ha_ne]
    · have ha_ne : a ≠ p * p ^ m - 1 := by
        intro heq
        have hm_eq : a % p = (p * p ^ m - 1) % p := congrArg (· % p) heq
        rw [htop_eq, Nat.mul_comm p, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hm_eq
        exact hlow hm_eq
      simp [hlow, ha_ne]

/-- **EXACT TOP-MONOMIAL SUM EXTRACTION ON `F_p^m`**:
    `(∑_{x < p^m} evalPolyM p m coeffs x) % p = ((p - 1)^m * coeffs (p^m - 1)) % p`. -/
theorem sum_evalPolyM_eq_top_coeff (p m : Nat) (coeffs : Nat → Nat) (hp : 2 <= p)
    (hpow1d : ∀ e, e < p → finSum (fun r => r ^ e) p % p = if e = p - 1 then p - 1 else 0) :
    finSum (fun x => evalPolyM p m coeffs x) (p ^ m) % p =
      ((p - 1) ^ m * coeffs (p ^ m - 1)) % p := by
  unfold evalPolyM
  rw [finSum_swap]
  have hterm : ∀ a, a < p ^ m →
      finSum (fun x => coeffs a * monomP p m a x) (p ^ m) % p =
      (if a = p ^ m - 1 then (p - 1) ^ m * coeffs a else 0) % p := by
    intro a ha
    rw [finSum_mul_left, Nat.mul_mod, sum_monomP_eq_top p hp hpow1d m a ha]
    by_cases htop : a = p ^ m - 1
    · simp only [htop, ite_true]
      rw [← Nat.mul_mod, Nat.mul_comm]
    · simp [htop]
  have hlt : p ^ m - 1 < p ^ m := by
    have hpos : 0 < p ^ m := Nat.pow_pos (by omega)
    omega
  rw [finSum_mod_congr p (p ^ m) hterm,
      finSum_indicator (fun a => (p - 1) ^ m * coeffs a) (p ^ m - 1) (p ^ m) hlt]

/-- **MAIN THEOREM (UNIVERSAL ALON–FÜREDI / CHEVALLEY–WARNING DEGREE BARRIER ON `F_p^m`)**:
    For ANY `p >= 2` satisfying `hpow1d` and `hcancel : ∀ c, ((p - 1)^m * c) % p = 0 → c % p = 0`,
    if a reduced polynomial `P` on `F_p^m` vanishes mod `p` at EVERY nonzero point `x ∈ {1, ..., p^m - 1}`
    and has `P(0) % p ≠ 0`, then its top-degree monomial coefficient at `α_top = (p-1, ..., p-1)`
    (of total degree `degP p m α_top = m * (p - 1)`) MUST be nonzero mod `p`:
      `coeffs (p ^ m - 1) % p ≠ 0`. -/
theorem universal_vanishing_top_degree_nonzero (p m : Nat) (coeffs : Nat → Nat) (hp : 2 <= p)
    (hpow1d : ∀ e, e < p → finSum (fun r => r ^ e) p % p = if e = p - 1 then p - 1 else 0)
    (hcancel : ∀ c, ((p - 1) ^ m * c) % p = 0 → c % p = 0)
    (hvanish : ∀ x, 0 < x → x < p ^ m → evalPolyM p m coeffs x % p = 0)
    (hnz0 : evalPolyM p m coeffs 0 % p ≠ 0) :
    coeffs (p ^ m - 1) % p ≠ 0 ∧ degP p m (p ^ m - 1) = m * (p - 1) := by
  let _ := hcancel
  refine ⟨?_, degP_top p (by omega) m⟩
  intro htop0
  have hsum_top := sum_evalPolyM_eq_top_coeff p m coeffs hp hpow1d
  have hrhs0 : ((p - 1) ^ m * coeffs (p ^ m - 1)) % p = 0 := by
    rw [Nat.mul_mod, htop0]
    simp
  rw [hrhs0] at hsum_top
  -- On the other hand, since `P(x) ≡ 0 (mod p)` for all `x > 0`, `∑_x P(x) ≡ P(0) (mod p)`.
  have hsum_0 : finSum (fun x => evalPolyM p m coeffs x) (p ^ m) % p = evalPolyM p m coeffs 0 % p := by
    have hc : ∀ x, x < p ^ m → evalPolyM p m coeffs x % p = (if x = 0 then evalPolyM p m coeffs x else 0) % p := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [hx0, hvanish x (by omega) hx]
    rw [finSum_mod_congr p (p ^ m) hc, finSum_indicator (evalPolyM p m coeffs) 0 (p ^ m) (Nat.pow_pos (by omega))]
  rw [hsum_0] at hsum_top
  exact hnz0 hsum_top

/-! ### Part 3: Concrete Instantiation — Exact `8n` Degree Barrier on `F_5^(2n)` -/

theorem f5_pow1d_spec : ∀ e, e < 5 → finSum (fun r => r ^ e) 5 % 5 = if e = 4 then 4 else 0 := by
  intro e he
  have hfin : ∀ ef : Fin 5, finSum (fun r => r ^ ef.val) 5 % 5 = if ef.val = 4 then 4 else 0 := by decide
  exact hfin ⟨e, he⟩

theorem f5_cancel_4pow : ∀ m c, (4 ^ m * c) % 5 = 0 → c % 5 = 0
  | 0, c, h => by
    simp at h
    exact h
  | m + 1, c, h => by
    have h4 : (4 ^ (m + 1) * c) % 5 = (4 * (4 ^ m * c)) % 5 := by
      rw [Nat.pow_succ]
      congr 1
      grind
    rw [h4, Nat.mul_mod] at h
    have h0 : (4 ^ m * c) % 5 = 0 := by omega
    exact f5_cancel_4pow m c h0

/-- **M03 INSTANTIATION (EXACT `8n` DEGREE BARRIER ON `F_5^(2n)`)**:
    On `F_5^(2n)` (the `2n`-dimensional transverse space to the 4-AP subspace in `(F_5^n)^4`),
    EVERY reduced polynomial vanishing at all nonzero points with `P(0) ≢ 0 (mod 5)`
    has a nonzero top-monomial coefficient of EXACT total degree `8 * n`. -/
theorem f5_4ap_universal_degree_8n (n : Nat) (coeffs : Nat → Nat)
    (hvanish : ∀ x, 0 < x → x < 5 ^ (2 * n) → evalPolyM 5 (2 * n) coeffs x % 5 = 0)
    (hnz0 : evalPolyM 5 (2 * n) coeffs 0 % 5 ≠ 0) :
    coeffs (5 ^ (2 * n) - 1) % 5 ≠ 0 ∧ degP 5 (2 * n) (5 ^ (2 * n) - 1) = 8 * n := by
  have h := universal_vanishing_top_degree_nonzero 5 (2 * n) coeffs (by omega) f5_pow1d_spec
              (f5_cancel_4pow (2 * n)) hvanish hnz0
  exact ⟨h.1, by omega⟩

/-! ### Part 4: Unconditional Cancellation & Constructive Non-Vacuity Witnesses -/

/-- The `hcancel` hypothesis in `universal_vanishing_top_degree_nonzero` holds unconditionally
    for EVERY modulus `p >= 2` (prime or composite) and EVERY `m : Nat`, since `gcd(p - 1, p) = 1`. -/
theorem cancel_pred_pow (p : Nat) (hp : 2 <= p) :
    ∀ m c, ((p - 1) ^ m * c) % p = 0 → c % p = 0
  | 0, c, h => by
    simp at h
    exact h
  | m + 1, c, h => by
    have hmul : (p - 1) ^ (m + 1) * c = (p - 1) * ((p - 1) ^ m * c) := by
      rw [Nat.pow_succ, Nat.mul_comm ((p - 1) ^ m), Nat.mul_assoc]
    rw [hmul] at h
    have hsum : (p - 1) * ((p - 1) ^ m * c) + ((p - 1) ^ m * c) = p * ((p - 1) ^ m * c) := by
      calc (p - 1) * ((p - 1) ^ m * c) + ((p - 1) ^ m * c)
          = (p - 1) * ((p - 1) ^ m * c) + 1 * ((p - 1) ^ m * c) := by rw [Nat.one_mul]
        _ = ((p - 1) + 1) * ((p - 1) ^ m * c) := (Nat.add_mul (p - 1) 1 _).symm
        _ = p * ((p - 1) ^ m * c) := by rw [Nat.sub_add_cancel (by omega)]
    have hmod : (((p - 1) * ((p - 1) ^ m * c)) % p + ((p - 1) ^ m * c) % p) % p = 0 := by
      rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
    rw [h, Nat.zero_add, Nat.mod_mod] at hmod
    exact cancel_pred_pow p hp m c hmod

/-- Coefficient map of the explicit indicator polynomial `∏_{i=0}^{m-1} (1 - x_i^{p-1})` mod `p`
    on `F_p^m` (representing `-1` as `p - 1` in `Nat`). -/
def deltaZeroCoeff (p : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | m + 1, a =>
    if a % p = 0 then deltaZeroCoeff p m (a / p)
    else if a % p = p - 1 then (p - 1) * deltaZeroCoeff p m (a / p)
    else 0

/-- Exact evaluation of `deltaZeroCoeff p m` over `F_p^m` for any `p >= 2` satisfying
    Fermat's Little Theorem `r^(p - 1) ≡ 1 (mod p)` for `0 < r < p`. -/
theorem evalPolyM_deltaZeroCoeff (p : Nat) (hp : 2 <= p)
    (hflt : ∀ r, 0 < r → r < p → r ^ (p - 1) % p = 1) :
    ∀ m x, x < p ^ m →
      evalPolyM p m (deltaZeroCoeff p m) x % p = if x = 0 then 1 else 0
  | 0, x, hx => by
    have hx0 : x = 0 := by
      simp at hx
      omega
    subst hx0
    simp [evalPolyM, finSum, deltaZeroCoeff, monomP, Nat.mod_eq_of_lt (by omega : 1 < p)]
  | m + 1, x, hx => by
    unfold evalPolyM
    have hpm : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpm, finSum_base_p_split p]
    have hx_div : x / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    let c1 : Nat → Nat := fun r => if r = 0 then 1 else if r = p - 1 then p - 1 else 0
    have hfac :
        finSum (fun r => finSum (fun q => deltaZeroCoeff p (m + 1) (r + p * q) * monomP p (m + 1) (r + p * q) x) (p ^ m)) p % p =
        (finSum (fun r => c1 r * (x % p) ^ r) p * evalPolyM p m (deltaZeroCoeff p m) (x / p)) % p := by
      unfold evalPolyM
      rw [← finSum_mul_right]
      apply finSum_mod_congr p p
      intro r hr
      rw [← finSum_mul_left]
      apply finSum_mod_congr p (p ^ m)
      intro q _
      have hm : (r + p * q) % p = r := by
        rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hd : (r + p * q) / p = q := by
        rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      have hcoeff : deltaZeroCoeff p (m + 1) (r + p * q) = c1 r * deltaZeroCoeff p m q := by
        simp only [deltaZeroCoeff, c1, hm, hd]
        split
        · simp
        · split
          · rfl
          · simp
      rw [hcoeff]
      simp only [monomP, hm, hd]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      grind
    rw [hfac, Nat.mul_mod, evalPolyM_deltaZeroCoeff p hp hflt m (x / p) hx_div]
    have h1d : finSum (fun r => c1 r * (x % p) ^ r) p = 1 + (p - 1) * (x % p) ^ (p - 1) := by
      have hsplit1 : ∀ r, r < p →
          c1 r * (x % p) ^ r =
          (if r = 0 then (x % p) ^ r else 0) + (if r = p - 1 then (p - 1) * (x % p) ^ r else 0) := by
        intro r _
        simp only [c1]
        by_cases h0 : r = 0
        · have hne : (0 : Nat) ≠ p - 1 := by omega
          simp [h0, hne]
        · by_cases htop : r = p - 1
          · have hne0 : p - 1 ≠ 0 := by omega
            simp [htop, hne0]
          · simp [h0, htop]
      rw [finSum_congr p hsplit1, finSum_add,
          finSum_indicator (fun r => (x % p) ^ r) 0 p (by omega),
          finSum_indicator (fun r => (p - 1) * (x % p) ^ r) (p - 1) p (by omega)]
      simp
    rw [h1d]
    by_cases hxrem : x % p = 0
    · have hpow0 : (x % p) ^ (p - 1) = 0 := by
        rw [hxrem]
        exact Nat.zero_pow (by omega)
      rw [hpow0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have hiff : x = 0 ↔ x / p = 0 := by
        have hdm := Nat.div_add_mod x p
        constructor
        · intro hx0
          subst hx0
          simp
        · intro hdiv0
          rw [hdiv0, hxrem] at hdm
          omega
      by_cases hdiv0 : x / p = 0
      · have hx0 : x = 0 := hiff.mpr hdiv0
        simp [hx0, Nat.mod_eq_of_lt (by omega : 1 < p)]
      · have hxne : x ≠ 0 := fun hx0 => hdiv0 (hiff.mp hx0)
        simp [hdiv0, hxne]
    · have hlt : x % p < p := Nat.mod_lt x (by omega)
      have hpos : 0 < x % p := by omega
      have hfltr : (x % p) ^ (p - 1) % p = 1 := hflt (x % p) hpos hlt
      have hsum0 : (1 + (p - 1) * (x % p) ^ (p - 1)) % p = 0 := by
        have hstep : ((p - 1) * (x % p) ^ (p - 1)) % p = (p - 1) % p := by
          rw [Nat.mul_mod, hfltr, Nat.mul_one, Nat.mod_mod]
        rw [Nat.add_mod, hstep, ← Nat.add_mod]
        have h1p : 1 + (p - 1) = p := by omega
        rw [h1p, Nat.mod_self]
      have hxne : x ≠ 0 := by
        intro hx0
        subst hx0
        simp at hxrem
      rw [hsum0]
      simp [hxne]

/-- **NON-VACUITY OF `universal_vanishing_top_degree_nonzero`**:
    For every `p >= 2` satisfying `hpow1d` and Fermat's Little Theorem `hflt`, and every dimension `m`,
    `deltaZeroCoeff p m` satisfies all hypotheses (and hence the top-degree conclusion). -/
theorem nonvacuity_universal_vanishing (p m : Nat) (hp : 2 <= p)
    (hpow1d : ∀ e, e < p → finSum (fun r => r ^ e) p % p = if e = p - 1 then p - 1 else 0)
    (hflt : ∀ r, 0 < r → r < p → r ^ (p - 1) % p = 1) :
    ∃ coeffs : Nat → Nat,
      (∀ x, 0 < x → x < p ^ m → evalPolyM p m coeffs x % p = 0) ∧
      evalPolyM p m coeffs 0 % p ≠ 0 ∧
      coeffs (p ^ m - 1) % p ≠ 0 ∧
      degP p m (p ^ m - 1) = m * (p - 1) := by
  refine ⟨deltaZeroCoeff p m, ?_, ?_, ?_⟩
  · intro x hxpos hxlt
    have hev := evalPolyM_deltaZeroCoeff p hp hflt m x hxlt
    have hne : x ≠ 0 := by omega
    simp [hne] at hev
    exact hev
  · have hev := evalPolyM_deltaZeroCoeff p hp hflt m 0 (Nat.pow_pos (by omega))
    simp at hev
    omega
  · exact universal_vanishing_top_degree_nonzero p m (deltaZeroCoeff p m) hp hpow1d
      (cancel_pred_pow p hp m)
      (fun x hxpos hxlt => by
        have hev := evalPolyM_deltaZeroCoeff p hp hflt m x hxlt
        have hne : x ≠ 0 := by omega
        simp [hne] at hev
        exact hev)
      (by
        have hev := evalPolyM_deltaZeroCoeff p hp hflt m 0 (Nat.pow_pos (by omega))
        simp at hev
        omega)

theorem f5_flt_spec : ∀ r, 0 < r → r < 5 → r ^ 4 % 5 = 1 := by
  intro r hpos hlt
  have hfin : ∀ rf : Fin 5, 0 < rf.val → rf.val ^ 4 % 5 = 1 := by decide
  exact hfin ⟨r, hlt⟩ hpos

/-- **NON-VACUITY OF `f5_4ap_universal_degree_8n`**:
    For every `n : Nat`, the hypotheses of `f5_4ap_universal_degree_8n` are jointly satisfiable
    by the explicit reduced polynomial `deltaZeroCoeff 5 (2 * n)`. -/
theorem nonvacuity_f5_4ap_universal_degree_8n (n : Nat) :
    ∃ coeffs : Nat → Nat,
      (∀ x, 0 < x → x < 5 ^ (2 * n) → evalPolyM 5 (2 * n) coeffs x % 5 = 0) ∧
      evalPolyM 5 (2 * n) coeffs 0 % 5 ≠ 0 := by
  have h := nonvacuity_universal_vanishing 5 (2 * n) (by omega) f5_pow1d_spec f5_flt_spec
  rcases h with ⟨coeffs, hvan, hnz, _, _⟩
  exact ⟨coeffs, hvan, hnz⟩

end Erdos142.PolyDegreeBarrier
