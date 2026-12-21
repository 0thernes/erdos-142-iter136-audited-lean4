set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M080 — Universal All-`n` Proper-4-AP Coset-Involution Bound on `(Z/4Z)^n`

- **Original atlas filename:** `M18_Z4n_Universal_CosetCollapse.lean`
- **Namespace:** `Erdos142.M18Z4nUniversalCoset`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4 tactic/syntax issues: `natFinSum_swap` inner-lambda
simplification before `rw [ihr]`, single-line `;` tactic chaining parsed inside `by omega`
and metavariable inference in `natFinSum_indicator`, `omega` without `if`-splitting and
unsimplified `par2`/`liftPar` redexes in `z4Dbl_sub_eq_par` and `z4Add_coset_dbl_eq_xor`,
`Decidable`-instance motive mismatch under `rw` in `xor2_invol` and
`z4Add_coset_dbl_eq_xor`, looping `simp` in `natFinSum_xor_eq`, over-rewriting `n` on both
sides of `2 ^ n = 2 * 2 ^ (n - 1)` in `xor_pair_pigeonhole` and
`z4n_proper_4ap_universal_ub`, unsimplified `if c = c` before `omega`, and single-line
bullet syntax in `z4n_proper_4ap_universal_ub`. No mathematical defects were found in any
of the 25 original theorem statements. All 25 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core.

**Exact formal boundary:** This module machine-checks (1) exact base-4 coordinatewise
arithmetic on `(Z/4Z)^n`, mod-2 parity projection `par2`, canonical coset parametrization
`cosetElem`, and the exact XOR action of `2 * (w - u)` on each mod-2 coset; (2) the
universal all-`n` (`n >= 1`) coset-involution pigeonhole theorem
`z4n_two_heavy_cosets_force_proper_4ap` (at most one mod-2 coset of a proper-4-AP-free
subset `A ⊆ (Z/4Z)^n` can have size strictly exceeding `2^(n-1)`) and the resulting exact
upper bound `|A| <= 2^(n-1) * (2^n + 1)` (`z4n_proper_4ap_universal_ub`); and
(3) supplementary verification theorems confirming that `z4Dbl n d ≠ 0` is equivalent to
pairwise distinctness of the four terms `(x, x+d, x+2d, x+3d)`
(`z4Dbl_ne_zero_iff_four_distinct`), general all-`n` non-vacuity via the single-coset
witness of size `2^n` (`nonvacuity_single_coset`) and full-domain
pigeonhole (`nonvacuity_xor_pair_pigeonhole`), and exact sharpness at `n = 1`
(`r_4^{proper}(Z/4Z) = 3`) and `n = 2` (`r_4^{proper}((Z/4Z)^2) = 10`). For `n >= 3`,
this elementary `(1/2 + 2^{-(n+1)}) * 4^n` upper bound is not claimed to be tight, and no
asymptotic `o(4^n)` or integer `r_k(N)` bound is proved here.
-/

namespace Erdos142.M18Z4nUniversalCoset

/-! ### Part 1: Finite Sums & Exact `(Z/4Z)^n` Arithmetic + Mod-2 Coset Projection -/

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

def z4Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 4 + y % 4) % 4 + 4 * z4Add n (x / 4) (y / 4)

def z4Sub : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 4 + 4 - y % 4) % 4 + 4 * z4Sub n (x / 4) (y / 4)

def z4Dbl (n x : Nat) : Nat := z4Add n x x

/-- Mod-2 parity projection `par2 n : (Z/4Z)^n → {0 .. 2^n - 1}`. -/
def par2 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 2) + 2 * par2 n (x / 4)

/-- Standard embedding of `c ∈ {0 .. 2^n - 1}` into `(Z/4Z)^n` (`{0, 1}^n` coordinates)
    whose double `2 * c` lies in `{0, 2}^n`. -/
def liftPar : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => (c % 2) + 4 * liftPar n (c / 2)

/-- Coset element `cosetElem n c v`: the unique element of mod-2 coset `c < 2^n` with
    upper bits `v < 2^n` (`c_i + 2 * v_i` in each coordinate). -/
def cosetElem : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, v => (c % 2 + 2 * (v % 2)) + 4 * cosetElem n (c / 2) (v / 2)

theorem z4Add_lt : ∀ n x y, z4Add n x y < 4 ^ n
  | 0, _, _ => by simp [z4Add]
  | n + 1, x, y => by
    simp only [z4Add, Nat.pow_succ]
    have hlt := z4Add_lt n (x / 4) (y / 4)
    omega

theorem z4Sub_lt : ∀ n x y, z4Sub n x y < 4 ^ n
  | 0, _, _ => by simp [z4Sub]
  | n + 1, x, y => by
    simp only [z4Sub, Nat.pow_succ]
    have hlt := z4Sub_lt n (x / 4) (y / 4)
    omega

theorem par2_lt : ∀ n x, par2 n x < 2 ^ n
  | 0, _ => by simp [par2]
  | n + 1, x => by
    simp only [par2, Nat.pow_succ]
    have hlt := par2_lt n (x / 4)
    omega

theorem cosetElem_lt : ∀ n c v, cosetElem n c v < 4 ^ n
  | 0, _, _ => by simp [cosetElem]
  | n + 1, c, v => by
    simp only [cosetElem, Nat.pow_succ]
    have hlt := cosetElem_lt n (c / 2) (v / 2)
    omega

theorem par2_cosetElem : ∀ n c v, c < 2 ^ n → par2 n (cosetElem n c v) = c
  | 0, c, _, hc => by
    simp at hc
    simp [par2, hc]
  | n + 1, c, v, hc => by
    simp only [cosetElem, par2]
    have hm : (c % 2 + 2 * (v % 2) + 4 * cosetElem n (c / 2) (v / 2)) % 2 = c % 2 := by omega
    have hd : (c % 2 + 2 * (v % 2) + 4 * cosetElem n (c / 2) (v / 2)) / 4 = cosetElem n (c / 2) (v / 2) := by omega
    rw [hm, hd, par2_cosetElem n (c / 2) (v / 2) (by rw [Nat.pow_succ] at hc; omega)]
    omega

theorem z4Add_sub_cancel : ∀ n u w, w < 4 ^ n → z4Add n u (z4Sub n w u) = w
  | 0, _, w, hw => by
    simp at hw
    simp [z4Add, hw]
  | n + 1, u, w, hw => by
    simp only [z4Sub, z4Add]
    have hm1 : ((w % 4 + 4 - u % 4) % 4 + 4 * z4Sub n (w / 4) (u / 4)) % 4 = (w % 4 + 4 - u % 4) % 4 := by omega
    have hd1 : ((w % 4 + 4 - u % 4) % 4 + 4 * z4Sub n (w / 4) (u / 4)) / 4 = z4Sub n (w / 4) (u / 4) := by omega
    rw [hm1, hd1, z4Add_sub_cancel n (u / 4) (w / 4) (by rw [Nat.pow_succ] at hw; omega)]
    have hc : (u % 4 + (w % 4 + 4 - u % 4) % 4) % 4 = w % 4 := by omega
    rw [hc]
    omega

/-- Key Algebraic Identity: `2 * (w - u)` in `(Z/4Z)^n` depends ONLY on `par2 n w` and
    `par2 n u`, and equals `2 * (liftPar n (par2 n w) - liftPar n (par2 n u))`. -/
theorem z4Dbl_sub_eq_par :
    ∀ n u w, z4Dbl n (z4Sub n w u) = z4Dbl n (z4Sub n (liftPar n (par2 n w)) (liftPar n (par2 n u)))
  | 0, _, _ => rfl
  | n + 1, u, w => by
    unfold z4Dbl
    simp only [z4Sub, z4Add, par2, liftPar]
    have hpm : ∀ x, (x % 2 + 2 * par2 n (x / 4)) % 2 = x % 2 := fun x => by omega
    have hpd : ∀ x, (x % 2 + 2 * par2 n (x / 4)) / 2 = par2 n (x / 4) := fun x => by omega
    rw [hpm w, hpd w, hpm u, hpd u]
    have hmod_step : ∀ a b,
        (((a % 4 + 4 - b % 4) % 4 + 4 * z4Sub n (a / 4) (b / 4)) % 4 +
         ((a % 4 + 4 - b % 4) % 4 + 4 * z4Sub n (a / 4) (b / 4)) % 4) % 4 =
        if a % 2 = b % 2 then 0 else 2 := by
      intro a b
      split <;> omega
    have hdiv_step : ∀ a b,
        ((a % 4 + 4 - b % 4) % 4 + 4 * z4Sub n (a / 4) (b / 4)) / 4 = z4Sub n (a / 4) (b / 4) :=
      fun a b => by omega
    have hl_mod : ∀ x, (x % 2 + 4 * liftPar n (par2 n (x / 4))) % 4 = x % 2 := fun x => by omega
    have hl_div : ∀ x, (x % 2 + 4 * liftPar n (par2 n (x / 4))) / 4 = liftPar n (par2 n (x / 4)) := fun x => by omega
    rw [hmod_step w u, hdiv_step w u]
    have hm_r :
        (((w % 2 + 4 * liftPar n (par2 n (w / 4))) % 4 + 4 - (u % 2 + 4 * liftPar n (par2 n (u / 4))) % 4) % 4 +
         4 * z4Sub n ((w % 2 + 4 * liftPar n (par2 n (w / 4))) / 4) ((u % 2 + 4 * liftPar n (par2 n (u / 4))) / 4)) % 4 =
        (w % 2 + 4 - u % 2) % 4 := by
      rw [hl_mod w, hl_mod u]
      omega
    have hd_r :
        (((w % 2 + 4 * liftPar n (par2 n (w / 4))) % 4 + 4 - (u % 2 + 4 * liftPar n (par2 n (u / 4))) % 4) % 4 +
         4 * z4Sub n ((w % 2 + 4 * liftPar n (par2 n (w / 4))) / 4) ((u % 2 + 4 * liftPar n (par2 n (u / 4))) / 4)) / 4 =
        z4Sub n (liftPar n (par2 n (w / 4))) (liftPar n (par2 n (u / 4))) := by
      rw [hl_mod w, hl_mod u, hl_div w, hl_div u]
      omega
    rw [hm_r, hd_r]
    have hmod_r2 :
        ((w % 2 + 4 - u % 2) % 4 + (w % 2 + 4 - u % 2) % 4) % 4 =
        if w % 2 = u % 2 then 0 else 2 := by
      split <;> omega
    rw [hmod_r2]
    have ih := z4Dbl_sub_eq_par n (u / 4) (w / 4)
    unfold z4Dbl at ih
    rw [ih]

theorem z4Dbl_sub_ne_zero_of_par_ne :
    ∀ n c1 c2, c1 < 2 ^ n → c2 < 2 ^ n → c1 ≠ c2 → z4Dbl n (z4Sub n (liftPar n c2) (liftPar n c1)) ≠ 0
  | 0, c1, c2, h1, h2, hne => by
    simp at h1 h2
    omega
  | n + 1, c1, c2, h1, h2, hne => by
    unfold z4Dbl
    simp only [liftPar, z4Sub, z4Add]
    have hl_mod : ∀ c, (c % 2 + 4 * liftPar n (c / 2)) % 4 = c % 2 := fun c => by omega
    have hl_div : ∀ c, (c % 2 + 4 * liftPar n (c / 2)) / 4 = liftPar n (c / 2) := fun c => by omega
    have hm :
        (((c2 % 2 + 4 * liftPar n (c2 / 2)) % 4 + 4 - (c1 % 2 + 4 * liftPar n (c1 / 2)) % 4) % 4 +
         4 * z4Sub n ((c2 % 2 + 4 * liftPar n (c2 / 2)) / 4) ((c1 % 2 + 4 * liftPar n (c1 / 2)) / 4)) % 4 =
        (c2 % 2 + 4 - c1 % 2) % 4 := by
      rw [hl_mod c1, hl_mod c2]
      omega
    have hd :
        (((c2 % 2 + 4 * liftPar n (c2 / 2)) % 4 + 4 - (c1 % 2 + 4 * liftPar n (c1 / 2)) % 4) % 4 +
         4 * z4Sub n ((c2 % 2 + 4 * liftPar n (c2 / 2)) / 4) ((c1 % 2 + 4 * liftPar n (c1 / 2)) / 4)) / 4 =
        z4Sub n (liftPar n (c2 / 2)) (liftPar n (c1 / 2)) := by
      rw [hl_mod c1, hl_mod c2, hl_div c1, hl_div c2]
      omega
    rw [hm, hd]
    by_cases hp : c1 % 2 = c2 % 2
    · have hdne : c1 / 2 ≠ c2 / 2 := by omega
      have ih := z4Dbl_sub_ne_zero_of_par_ne n (c1 / 2) (c2 / 2)
        (by rw [Nat.pow_succ] at h1; omega)
        (by rw [Nat.pow_succ] at h2; omega) hdne
      unfold z4Dbl at ih
      omega
    · omega

theorem z4Add_assoc : ∀ n x y z, z4Add n (z4Add n x y) z = z4Add n x (z4Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [z4Add]
    have m1 : ((x % 4 + y % 4) % 4 + 4 * z4Add n (x / 4) (y / 4)) % 4 = (x % 4 + y % 4) % 4 := by omega
    have d1 : ((x % 4 + y % 4) % 4 + 4 * z4Add n (x / 4) (y / 4)) / 4 = z4Add n (x / 4) (y / 4) := by omega
    have m2 : ((y % 4 + z % 4) % 4 + 4 * z4Add n (y / 4) (z / 4)) % 4 = (y % 4 + z % 4) % 4 := by omega
    have d2 : ((y % 4 + z % 4) % 4 + 4 * z4Add n (y / 4) (z / 4)) / 4 = z4Add n (y / 4) (z / 4) := by omega
    rw [m1, d1, m2, d2, z4Add_assoc n (x / 4) (y / 4) (z / 4)]
    omega

/-- Bitwise XOR on `{0 .. 2^n - 1}` governing the exact action of `2 * (liftPar c2 - liftPar c1)`
    on `cosetElem n c v`. -/
def xor2 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 2 = b % 2 then 0 else 1) + 2 * xor2 n (a / 2) (b / 2)

theorem xor2_lt : ∀ n a b, xor2 n a b < 2 ^ n
  | 0, _, _ => by simp [xor2]
  | n + 1, a, b => by
    simp only [xor2, Nat.pow_succ]
    have hlt := xor2_lt n (a / 2) (b / 2)
    split <;> omega

theorem xor2_invol : ∀ n a b, a < 2 ^ n → xor2 n (xor2 n a b) b = a
  | 0, a, _, ha => by
    simp at ha
    simp [xor2, ha]
  | n + 1, a, b, ha => by
    have hd : xor2 (n + 1) a b / 2 = xor2 n (a / 2) (b / 2) := by
      simp only [xor2]
      split <;> omega
    have hm : xor2 (n + 1) a b % 2 = if a % 2 = b % 2 then 0 else 1 := by
      simp only [xor2]
      split <;> omega
    have hstep : xor2 (n + 1) (xor2 (n + 1) a b) b =
        (if xor2 (n + 1) a b % 2 = b % 2 then 0 else 1) + 2 * xor2 n (xor2 (n + 1) a b / 2) (b / 2) := rfl
    rw [hstep, hd, xor2_invol n (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega)]
    simp only [hm]
    by_cases h : a % 2 = b % 2
    · simp only [h, ↓reduceIte]
      split <;> omega
    · simp only [h, ↓reduceIte]
      split <;> omega

theorem z4Add_coset_dbl_eq_xor :
    ∀ n c v c1 c2,
      z4Add n (cosetElem n c v) (z4Dbl n (z4Sub n (liftPar n c2) (liftPar n c1))) =
      cosetElem n c (xor2 n v (xor2 n c1 c2))
  | 0, _, _, _, _ => rfl
  | n + 1, c, v, c1, c2 => by
    have hcm : cosetElem (n + 1) c v % 4 = c % 2 + 2 * (v % 2) := by
      simp only [cosetElem]
      omega
    have hcd : cosetElem (n + 1) c v / 4 = cosetElem n (c / 2) (v / 2) := by
      simp only [cosetElem]
      omega
    have hl_mod : ∀ a, liftPar (n + 1) a % 4 = a % 2 := fun a => by
      simp only [liftPar]
      omega
    have hl_div : ∀ a, liftPar (n + 1) a / 4 = liftPar n (a / 2) := fun a => by
      simp only [liftPar]
      omega
    have hsm : z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) % 4 =
        (c2 % 2 + 4 - c1 % 2) % 4 := by
      simp only [z4Sub, hl_mod]
      omega
    have hsd : z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) / 4 =
        z4Sub n (liftPar n (c2 / 2)) (liftPar n (c1 / 2)) := by
      simp only [z4Sub, hl_mod, hl_div]
      omega
    have hdm : z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) % 4 =
        if c1 % 2 = c2 % 2 then 0 else 2 := by
      have hstep : z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) =
          (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) % 4 +
           z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) % 4) % 4 +
          4 * z4Add n (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) / 4)
                      (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) / 4) := rfl
      rw [hstep, hsm]
      split <;> omega
    have hdd : z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) / 4 =
        z4Dbl n (z4Sub n (liftPar n (c2 / 2)) (liftPar n (c1 / 2))) := by
      have hstep : z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) =
          (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) % 4 +
           z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) % 4) % 4 +
          4 * z4Add n (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) / 4)
                      (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1) / 4) := rfl
      rw [hstep, hsm, hsd]
      unfold z4Dbl
      omega
    have hxm1 : xor2 (n + 1) c1 c2 % 2 = if c1 % 2 = c2 % 2 then 0 else 1 := by
      simp only [xor2]
      split <;> omega
    have hxd1 : xor2 (n + 1) c1 c2 / 2 = xor2 n (c1 / 2) (c2 / 2) := by
      simp only [xor2]
      split <;> omega
    have hxm2 : xor2 (n + 1) v (xor2 (n + 1) c1 c2) % 2 =
        if v % 2 = (if c1 % 2 = c2 % 2 then 0 else 1) then 0 else 1 := by
      have hstep : xor2 (n + 1) v (xor2 (n + 1) c1 c2) =
          (if v % 2 = xor2 (n + 1) c1 c2 % 2 then 0 else 1) +
          2 * xor2 n (v / 2) (xor2 (n + 1) c1 c2 / 2) := rfl
      rw [hstep]
      simp only [hxm1]
      split <;> split <;> omega
    have hxd2 : xor2 (n + 1) v (xor2 (n + 1) c1 c2) / 2 =
        xor2 n (v / 2) (xor2 n (c1 / 2) (c2 / 2)) := by
      have hstep : xor2 (n + 1) v (xor2 (n + 1) c1 c2) =
          (if v % 2 = xor2 (n + 1) c1 c2 % 2 then 0 else 1) +
          2 * xor2 n (v / 2) (xor2 (n + 1) c1 c2 / 2) := rfl
      rw [hstep, hxd1]
      split <;> omega
    have hlhs : z4Add (n + 1) (cosetElem (n + 1) c v)
        (z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1))) =
        (cosetElem (n + 1) c v % 4 +
         z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) % 4) % 4 +
        4 * z4Add n (cosetElem (n + 1) c v / 4)
                    (z4Dbl (n + 1) (z4Sub (n + 1) (liftPar (n + 1) c2) (liftPar (n + 1) c1)) / 4) := rfl
    have hrhs : cosetElem (n + 1) c (xor2 (n + 1) v (xor2 (n + 1) c1 c2)) =
        (c % 2 + 2 * (xor2 (n + 1) v (xor2 (n + 1) c1 c2) % 2)) +
        4 * cosetElem n (c / 2) (xor2 (n + 1) v (xor2 (n + 1) c1 c2) / 2) := rfl
    rw [hlhs, hrhs, hcm, hcd, hdm, hdd, hxm2, hxd2,
        z4Add_coset_dbl_eq_xor n (c / 2) (v / 2) (c1 / 2) (c2 / 2)]
    by_cases h1 : c1 % 2 = c2 % 2
    · simp only [h1, ↓reduceIte]
      split <;> omega
    · simp only [h1, ↓reduceIte]
      split <;> omega

/-! ### Part 2: Universal 4-Line Coset-Involution Pigeonhole & Exact `|A| <= 2^{n-1}*(2^n + 1)` Theorem -/

def IsProper4APFreeZ4 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, x < 4 ^ n → d < 4 ^ n → z4Dbl n d ≠ 0 →
    A x = true → A (z4Add n x d) = true →
    A (z4Add n (z4Add n x d) d) = true →
    A (z4Add n (z4Add n (z4Add n x d) d) d) = true → False

def cosetCard (n : Nat) (A : Nat → Bool) (c : Nat) : Nat :=
  natFinSum (fun v => if A (cosetElem n c v) then 1 else 0) (2 ^ n)

def cardZ4 (n : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then 1 else 0) (4 ^ n)

theorem cosetCard_le_pow2 (n : Nat) (A : Nat → Bool) (c : Nat) : cosetCard n A c <= 2 ^ n := by
  unfold cosetCard
  have hs := natFinSum_mono (2 ^ n)
    (fun v _ => by cases A (cosetElem n c v) <;> simp :
      ∀ v, v < 2 ^ n → (if A (cosetElem n c v) then 1 else 0) <= 1)
  rw [natFinSum_const, Nat.mul_one] at hs
  exact hs

theorem natFinSum_xor_eq (n : Nat) (s : Nat) (f : Nat → Nat) :
    natFinSum (fun v => f (xor2 n v s)) (2 ^ n) = natFinSum f (2 ^ n) := by
  have h1 : natFinSum (fun v => f (xor2 n v s)) (2 ^ n) =
            natFinSum (fun v => natFinSum (fun w => if w = xor2 n v s then f w else 0) (2 ^ n)) (2 ^ n) := by
    apply natFinSum_congr (2 ^ n)
    intro v _
    exact (natFinSum_indicator f (xor2 n v s) (2 ^ n) (xor2_lt n v s)).symm
  rw [h1, natFinSum_swap]
  apply natFinSum_congr (2 ^ n)
  intro w hw
  have hbij : ∀ v, v < 2 ^ n → (w = xor2 n v s ↔ v = xor2 n w s) := fun v hv =>
    ⟨fun h => by rw [h, xor2_invol n v s hv], fun h => by rw [h, xor2_invol n w s hw]⟩
  have hinner :
      natFinSum (fun v => if w = xor2 n v s then f w else 0) (2 ^ n) =
      natFinSum (fun v => if v = xor2 n w s then f w else 0) (2 ^ n) := by
    apply natFinSum_congr (2 ^ n)
    intro v hv
    by_cases h : w = xor2 n v s
    · have hv_eq : v = xor2 n w s := (hbij v hv).mp h
      calc (if w = xor2 n v s then f w else 0) = f w := by split <;> first | rfl | contradiction
        _ = (if v = xor2 n w s then f w else 0) := by split <;> first | rfl | contradiction
    · have hv_ne : v ≠ xor2 n w s := fun h2 => h ((hbij v hv).mpr h2)
      calc (if w = xor2 n v s then f w else 0) = 0 := by split <;> first | contradiction | rfl
        _ = (if v = xor2 n w s then f w else 0) := by split <;> first | contradiction | rfl
  rw [hinner]
  exact natFinSum_indicator (fun _ => f w) (xor2 n w s) (2 ^ n) (xor2_lt n w s)

/-- Involution Pigeonhole: if `|B| > 2^(n-1)` on `{0 .. 2^n - 1}`, then for EVERY `s`,
    there exists `v < 2^n` with `B v = true` and `B (xor2 n v s) = true`. -/
theorem xor_pair_pigeonhole (n : Nat) (hn : 1 <= n) (B : Nat → Bool) (s : Nat)
    (hgt : 2 ^ (n - 1) < natFinSum (fun v => if B v then 1 else 0) (2 ^ n)) :
    ∃ v, v < 2 ^ n ∧ B v = true ∧ B (xor2 n v s) = true := by
  by_cases hex : ∃ v, v < 2 ^ n ∧ B v = true ∧ B (xor2 n v s) = true
  · exact hex
  · exfalso
    have hpt : ∀ v, v < 2 ^ n → (if B v then 1 else 0) + (if B (xor2 n v s) then 1 else 0) <= 1 := by
      intro v hv
      cases h1 : B v <;> cases h2 : B (xor2 n v s)
      · simp
      · simp
      · simp
      · exact absurd ⟨v, hv, h1, h2⟩ hex
    have hsum := natFinSum_mono (2 ^ n) hpt
    rw [natFinSum_add, natFinSum_const, Nat.mul_one,
        natFinSum_xor_eq n s (fun v => if B v then 1 else 0)] at hsum
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) hn1
        _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
        _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
    omega

/-- **MAIN M18 THEOREM 1 (Universal 4-Line Coset-Involution Proper-4-AP Forcing on `(Z/4Z)^n`)**:
    If `A ⊆ (Z/4Z)^n` (`n >= 1`) is proper-4-AP-free, then AT MOST ONE mod-2 coset `c < 2^n`
    can satisfy `cosetCard n A c > 2^(n-1)`. -/
theorem z4n_two_heavy_cosets_force_proper_4ap (n : Nat) (hn : 1 <= n) (A : Nat → Bool)
    (hfree : IsProper4APFreeZ4 n A) (c1 c2 : Nat) (hc1 : c1 < 2 ^ n) (hc2 : c2 < 2 ^ n) (hne : c1 ≠ c2)
    (h1 : 2 ^ (n - 1) < cosetCard n A c1) (h2 : 2 ^ (n - 1) < cosetCard n A c2) : False := by
  let s := xor2 n c1 c2
  match xor_pair_pigeonhole n hn (fun v => A (cosetElem n c1 v)) s h1 with
  | ⟨v1, _hv1, hA1a, hA1b⟩ =>
    match xor_pair_pigeonhole n hn (fun v => A (cosetElem n c2 v)) s h2 with
    | ⟨v2, _hv2, hA2a, hA2b⟩ =>
      let u := cosetElem n c1 v1
      let w := cosetElem n c2 v2
      let d := z4Sub n w u
      have hu_lt : u < 4 ^ n := cosetElem_lt n c1 v1
      have hw_lt : w < 4 ^ n := cosetElem_lt n c2 v2
      have hd_lt : d < 4 ^ n := z4Sub_lt n w u
      have hpar_u : par2 n u = c1 := par2_cosetElem n c1 v1 hc1
      have hpar_w : par2 n w = c2 := par2_cosetElem n c2 v2 hc2
      have hd2_eq : z4Dbl n d = z4Dbl n (z4Sub n (liftPar n c2) (liftPar n c1)) := by
        unfold d
        rw [z4Dbl_sub_eq_par n u w, hpar_u, hpar_w]
      have hd2_nz : z4Dbl n d ≠ 0 := by
        rw [hd2_eq]
        exact z4Dbl_sub_ne_zero_of_par_ne n c1 c2 hc1 hc2 hne
      have hp1 : z4Add n u d = w := z4Add_sub_cancel n u w hw_lt
      have hp2 : z4Add n (z4Add n u d) d = cosetElem n c1 (xor2 n v1 s) := by
        rw [z4Add_assoc]
        change z4Add n u (z4Dbl n d) = _
        rw [hd2_eq]
        exact z4Add_coset_dbl_eq_xor n c1 v1 c1 c2
      have hp3 : z4Add n (z4Add n (z4Add n u d) d) d = cosetElem n c2 (xor2 n v2 s) := by
        rw [hp1, z4Add_assoc]
        change z4Add n w (z4Dbl n d) = _
        rw [hd2_eq]
        exact z4Add_coset_dbl_eq_xor n c2 v2 c1 c2
      exact hfree u d hu_lt hd_lt hd2_nz hA1a (by rw [hp1]; exact hA2a) (by rw [hp2]; exact hA1b) (by rw [hp3]; exact hA2b)

/-- Exact Coset Decomposition Identity `cardZ4 n A = ∑_{c < 2^n} cosetCard n A c`. -/
theorem cardZ4_eq_sum_cosetCard (A : Nat → Bool) :
    ∀ n, cardZ4 n A = natFinSum (fun c => cosetCard n A c) (2 ^ n) := by
  intro n
  unfold cardZ4 cosetCard
  -- Bijection `(c, v) ↔ cosetElem n c v` between `{0..2^n-1} × {0..2^n-1}` and `{0..4^n-1}`
  have hinv : ∀ m x, x < 4 ^ m → ∃ c v, c < 2 ^ m ∧ v < 2 ^ m ∧ cosetElem m c v = x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simp at hx
      exact ⟨0, 0, by simp, by simp, by simp [cosetElem, hx]⟩
    | succ q ih =>
      intro x hx
      rw [Nat.pow_succ] at hx
      match ih (x / 4) (by omega) with
      | ⟨c', v', hc', hv', heq⟩ =>
        refine ⟨(x % 4) % 2 + 2 * c', (x % 4) / 2 + 2 * v',
                by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, ?_⟩
        simp only [cosetElem]
        have m1 : ((x % 4) % 2 + 2 * c') % 2 = (x % 4) % 2 := by omega
        have d1 : ((x % 4) % 2 + 2 * c') / 2 = c' := by omega
        have m2 : ((x % 4) / 2 + 2 * v') % 2 = (x % 4) / 2 := by omega
        have d2 : ((x % 4) / 2 + 2 * v') / 2 = v' := by omega
        rw [m1, d1, m2, d2, heq]
        omega
  have hinj : ∀ m c1 v1 c2 v2, c1 < 2 ^ m → v1 < 2 ^ m → c2 < 2 ^ m → v2 < 2 ^ m →
      cosetElem m c1 v1 = cosetElem m c2 v2 → c1 = c2 ∧ v1 = v2 := by
    intro m
    induction m with
    | zero =>
      intro c1 v1 c2 v2 h1 h2 h3 h4 _
      simp at h1 h2 h3 h4
      omega
    | succ q ih =>
      intro c1 v1 c2 v2 h1 h2 h3 h4 heq
      simp only [cosetElem] at heq
      have hm : c1 % 2 + 2 * (v1 % 2) = c2 % 2 + 2 * (v2 % 2) := by omega
      have hd : cosetElem q (c1 / 2) (v1 / 2) = cosetElem q (c2 / 2) (v2 / 2) := by omega
      have ⟨ec, ev⟩ := ih (c1 / 2) (v1 / 2) (c2 / 2) (v2 / 2)
        (by rw [Nat.pow_succ] at h1; omega)
        (by rw [Nat.pow_succ] at h2; omega)
        (by rw [Nat.pow_succ] at h3; omega)
        (by rw [Nat.pow_succ] at h4; omega) hd
      exact ⟨by omega, by omega⟩
  have h1 :
      natFinSum (fun c => natFinSum (fun v => if A (cosetElem n c v) then 1 else 0) (2 ^ n)) (2 ^ n) =
      natFinSum (fun c => natFinSum (fun v => natFinSum (fun x => if x = cosetElem n c v then (if A x then 1 else 0) else 0) (4 ^ n)) (2 ^ n)) (2 ^ n) := by
    apply natFinSum_congr (2 ^ n)
    intro c _
    apply natFinSum_congr (2 ^ n)
    intro v _
    exact (natFinSum_indicator (fun x => if A x then 1 else 0) (cosetElem n c v) (4 ^ n) (cosetElem_lt n c v)).symm
  rw [h1]
  rw [natFinSum_congr (2 ^ n) (fun c _ => natFinSum_swap _ (2 ^ n) (4 ^ n)), natFinSum_swap]
  symm
  apply natFinSum_congr (4 ^ n)
  intro x hx
  match hinv n x hx with
  | ⟨c0, v0, hc0, hv0, heq0⟩ =>
    have hc_eq : ∀ c, c < 2 ^ n →
        natFinSum (fun v => if x = cosetElem n c v then (if A x then 1 else 0) else 0) (2 ^ n) =
        if c = c0 then (if A x then 1 else 0) else 0 := by
      intro c hc
      by_cases he : c = c0
      · subst he
        have hv_eq : ∀ v, v < 2 ^ n →
            (if x = cosetElem n c v then (if A x then 1 else 0) else 0) =
            if v = v0 then (if A x then 1 else 0) else 0 := by
          intro v hv
          by_cases hv_e : v = v0
          · subst hv_e
            simp [heq0]
          · have hne : x ≠ cosetElem n c v :=
              fun h => hv_e ((hinj n c v0 c v hc0 hv0 hc hv (by rw [heq0, h])).2.symm)
            simp [hv_e, hne]
        rw [natFinSum_congr (2 ^ n) hv_eq,
            natFinSum_indicator (fun _ => if A x then 1 else 0) v0 (2 ^ n) hv0]
        simp
      · have hv_z : ∀ v, v < 2 ^ n →
            (if x = cosetElem n c v then (if A x then 1 else 0) else 0) = 0 := by
          intro v hv
          have hne : x ≠ cosetElem n c v :=
            fun h => he ((hinj n c0 v0 c v hc0 hv0 hc hv (by rw [heq0, h])).1.symm)
          simp [hne]
        rw [natFinSum_congr (2 ^ n) hv_z, natFinSum_zero]
        simp [he]
    rw [natFinSum_congr (2 ^ n) hc_eq,
        natFinSum_indicator (fun _ => if A x then 1 else 0) c0 (2 ^ n) hc0]

/-- **MAIN M18 THEOREM 2 (Universal All-`n` Proper-4-AP Upper Bound on `(Z/4Z)^n`)**:
    `cardZ4 n A <= 2 ^ (n - 1) * (2 ^ n + 1)`.
    Tight at `n = 1` (`|A| <= 3`) and exact at `n = 2` (`|A| <= 10`), both verified
    in Part 3 below. -/
theorem z4n_proper_4ap_universal_ub (n : Nat) (hn : 1 <= n) (A : Nat → Bool)
    (hfree : IsProper4APFreeZ4 n A) :
    cardZ4 n A <= 2 ^ (n - 1) * (2 ^ n + 1) := by
  rw [cardZ4_eq_sum_cosetCard A n]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) hn1
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  by_cases hex : ∃ c0, c0 < 2 ^ n ∧ 2 ^ (n - 1) < cosetCard n A c0
  · match hex with
    | ⟨c0, hc0, hgt0⟩ =>
      have hpt : ∀ c, c < 2 ^ n →
          cosetCard n A c <= 2 ^ (n - 1) + if c = c0 then 2 ^ (n - 1) else 0 := by
        intro c hc
        by_cases he : c = c0
        · subst he
          simp only [↓reduceIte]
          have hle := cosetCard_le_pow2 n A c
          omega
        · simp only [he, ite_false, Nat.add_zero]
          by_cases hgt : 2 ^ (n - 1) < cosetCard n A c
          · exact absurd (z4n_two_heavy_cosets_force_proper_4ap n hn A hfree c0 c hc0 hc (Ne.symm he) hgt0 hgt) id
          · omega
      have hsum := natFinSum_mono (2 ^ n) hpt
      rw [natFinSum_add, natFinSum_const,
          natFinSum_indicator (fun _ => 2 ^ (n - 1)) c0 (2 ^ n) hc0] at hsum
      grind
  · have hpt : ∀ c, c < 2 ^ n → cosetCard n A c <= 2 ^ (n - 1) := by
      intro c hc
      by_cases hgt : 2 ^ (n - 1) < cosetCard n A c
      · exact absurd ⟨c, hc, hgt⟩ hex
      · omega
    have hsum := natFinSum_mono (2 ^ n) hpt
    rw [natFinSum_const] at hsum
    grind

/-! ### Part 3: Semantic Equivalence, All-`n` Non-Vacuity, and Exact Tightness at `n = 1, 2` -/

theorem z4Add_zero_right : ∀ n x, x < 4 ^ n → z4Add n x 0 = x
  | 0, x, hx => by
    simp at hx
    simp [z4Add, hx]
  | n + 1, x, hx => by
    simp only [z4Add]
    have h0m : (0 : Nat) % 4 = 0 := rfl
    have h0d : (0 : Nat) / 4 = 0 := rfl
    rw [h0m, h0d, z4Add_zero_right n (x / 4) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem z4Sub_add_cancel : ∀ n x d, d < 4 ^ n → z4Sub n (z4Add n x d) x = d
  | 0, _, d, hd => by
    simp at hd
    simp [z4Sub, hd]
  | n + 1, x, d, hd => by
    simp only [z4Add, z4Sub]
    have hm : ((x % 4 + d % 4) % 4 + 4 * z4Add n (x / 4) (d / 4)) % 4 = (x % 4 + d % 4) % 4 := by omega
    have hdiv : ((x % 4 + d % 4) % 4 + 4 * z4Add n (x / 4) (d / 4)) / 4 = z4Add n (x / 4) (d / 4) := by omega
    rw [hm, hdiv, z4Sub_add_cancel n (x / 4) (d / 4) (by rw [Nat.pow_succ] at hd; omega)]
    have hc : ((x % 4 + d % 4) % 4 + 4 - x % 4) % 4 = d % 4 := by omega
    rw [hc]
    omega

/-- Exact semantic equivalence: for `x, d < 4 ^ n`, the step condition `z4Dbl n d ≠ 0`
    in `IsProper4APFreeZ4` holds if and only if all four terms `x, x + d, x + 2d, x + 3d`
    of the 4-term progression in `(Z/4Z)^n` are pairwise distinct. -/
theorem z4Dbl_ne_zero_iff_four_distinct :
    ∀ n x d, x < 4 ^ n → d < 4 ^ n →
      (z4Dbl n d ≠ 0 ↔
        let p0 := x
        let p1 := z4Add n x d
        let p2 := z4Add n p1 d
        let p3 := z4Add n p2 d
        p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) := by
  intro n
  induction n with
  | zero =>
    intro x d hx hd
    simp only [Nat.pow_zero] at hx hd
    constructor
    · intro h
      exact absurd rfl h
    · intro ⟨h01, _⟩
      simp [z4Add] at h01
      omega
  | succ m ih =>
    intro x d hx hd
    constructor
    · intro hnz
      have hx' : x / 4 < 4 ^ m := by rw [Nat.pow_succ] at hx; omega
      have hd' : d / 4 < 4 ^ m := by rw [Nat.pow_succ] at hd; omega
      have hp1m : z4Add (m + 1) x d % 4 = (x % 4 + d % 4) % 4 := by
        simp only [z4Add]; omega
      have hp1d : z4Add (m + 1) x d / 4 = z4Add m (x / 4) (d / 4) := by
        simp only [z4Add]; omega
      have hp2m : z4Add (m + 1) (z4Add (m + 1) x d) d % 4 = ((x % 4 + d % 4) % 4 + d % 4) % 4 := by
        have hstep : z4Add (m + 1) (z4Add (m + 1) x d) d =
            (z4Add (m + 1) x d % 4 + d % 4) % 4 + 4 * z4Add m (z4Add (m + 1) x d / 4) (d / 4) := rfl
        rw [hstep, hp1m]; omega
      have hp2d : z4Add (m + 1) (z4Add (m + 1) x d) d / 4 = z4Add m (z4Add m (x / 4) (d / 4)) (d / 4) := by
        have hstep : z4Add (m + 1) (z4Add (m + 1) x d) d =
            (z4Add (m + 1) x d % 4 + d % 4) % 4 + 4 * z4Add m (z4Add (m + 1) x d / 4) (d / 4) := rfl
        rw [hstep, hp1m, hp1d]; omega
      have hp3m : z4Add (m + 1) (z4Add (m + 1) (z4Add (m + 1) x d) d) d % 4 =
          (((x % 4 + d % 4) % 4 + d % 4) % 4 + d % 4) % 4 := by
        have hstep : z4Add (m + 1) (z4Add (m + 1) (z4Add (m + 1) x d) d) d =
            (z4Add (m + 1) (z4Add (m + 1) x d) d % 4 + d % 4) % 4 +
            4 * z4Add m (z4Add (m + 1) (z4Add (m + 1) x d) d / 4) (d / 4) := rfl
        rw [hstep, hp2m]; omega
      have hp3d : z4Add (m + 1) (z4Add (m + 1) (z4Add (m + 1) x d) d) d / 4 =
          z4Add m (z4Add m (z4Add m (x / 4) (d / 4)) (d / 4)) (d / 4) := by
        have hstep : z4Add (m + 1) (z4Add (m + 1) (z4Add (m + 1) x d) d) d =
            (z4Add (m + 1) (z4Add (m + 1) x d) d % 4 + d % 4) % 4 +
            4 * z4Add m (z4Add (m + 1) (z4Add (m + 1) x d) d / 4) (d / 4) := rfl
        rw [hstep, hp2m, hp2d]; omega
      by_cases hodd : d % 2 = 1
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
        · have := congrArg (· % 4) heq; rw [hp1m] at this; omega
        · have := congrArg (· % 4) heq; rw [hp2m] at this; omega
        · have := congrArg (· % 4) heq; rw [hp3m] at this; omega
        · have := congrArg (· % 4) heq; rw [hp1m, hp2m] at this; omega
        · have := congrArg (· % 4) heq; rw [hp1m, hp3m] at this; omega
        · have := congrArg (· % 4) heq; rw [hp2m, hp3m] at this; omega
      · have hnz_hi : z4Dbl m (d / 4) ≠ 0 := by
          unfold z4Dbl at hnz ⊢
          simp only [z4Add] at hnz
          omega
        have ⟨q01, q02, q03, q12, q13, q23⟩ := (ih (x / 4) (d / 4) hx' hd').mp hnz_hi
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
        · have := congrArg (· / 4) heq; rw [hp1d] at this; exact q01 this
        · have := congrArg (· / 4) heq; rw [hp2d] at this; exact q02 this
        · have := congrArg (· / 4) heq; rw [hp3d] at this; exact q03 this
        · have := congrArg (· / 4) heq; rw [hp1d, hp2d] at this; exact q12 this
        · have := congrArg (· / 4) heq; rw [hp1d, hp3d] at this; exact q13 this
        · have := congrArg (· / 4) heq; rw [hp2d, hp3d] at this; exact q23 this
    · intro ⟨_, h02, _⟩ hzero
      have h2 : z4Add (m + 1) (z4Add (m + 1) x d) d = x := by
        rw [z4Add_assoc]
        change z4Add (m + 1) x (z4Dbl (m + 1) d) = x
        rw [hzero]
        exact z4Add_zero_right (m + 1) x hx
      exact h02 h2.symm

/-- Single mod-2 coset `c = 0` (`{0, 2}^n ⊆ (Z/4Z)^n`), witnessing non-vacuity of
    `IsProper4APFreeZ4 n` with cardinality `2 ^ n` for every `n`. -/
def singleCoset0 (n : Nat) (x : Nat) : Bool := decide (par2 n x = 0)

theorem nonvacuity_single_coset (n : Nat) :
    IsProper4APFreeZ4 n (singleCoset0 n) ∧ cardZ4 n (singleCoset0 n) = 2 ^ n := by
  constructor
  · intro x d _hx hd hnz hAx hAxd _ _
    unfold singleCoset0 at hAx hAxd
    have hp0 : par2 n x = 0 := of_decide_eq_true hAx
    have hp1 : par2 n (z4Add n x d) = 0 := of_decide_eq_true hAxd
    have hsub : z4Sub n (z4Add n x d) x = d := z4Sub_add_cancel n x d hd
    have hdbl : z4Dbl n d = 0 := by
      rw [← hsub, z4Dbl_sub_eq_par n x (z4Add n x d), hp0, hp1]
      have h0 : ∀ m, z4Dbl m (z4Sub m (liftPar m 0) (liftPar m 0)) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ q ihq =>
          unfold z4Dbl at ihq ⊢
          simp only [liftPar, z4Sub, z4Add]
          have h0m : (0 : Nat) % 2 = 0 := rfl
          have h0d : (0 : Nat) / 2 = 0 := rfl
          rw [h0m, h0d]
          have h4m : (0 + 4 * liftPar q 0) % 4 = 0 := by omega
          have h4d : (0 + 4 * liftPar q 0) / 4 = liftPar q 0 := by omega
          rw [h4m, h4d]
          have hsm : ((0 + 4 - 0) % 4 + 4 * z4Sub q (liftPar q 0) (liftPar q 0)) % 4 = 0 := by omega
          have hsd : ((0 + 4 - 0) % 4 + 4 * z4Sub q (liftPar q 0) (liftPar q 0)) / 4 =
              z4Sub q (liftPar q 0) (liftPar q 0) := by omega
          rw [hsm, hsd, ihq]
      exact h0 n
    exact hnz hdbl
  · rw [cardZ4_eq_sum_cosetCard (singleCoset0 n) n]
    have hc : ∀ c, c < 2 ^ n → cosetCard n (singleCoset0 n) c = if c = 0 then 2 ^ n else 0 := by
      intro c hc_lt
      unfold cosetCard singleCoset0
      by_cases hc0 : c = 0
      · subst hc0
        have h1 : ∀ v, v < 2 ^ n → (if decide (par2 n (cosetElem n 0 v) = 0) = true then 1 else 0) = 1 := by
          intro v _
          rw [par2_cosetElem n 0 v hc_lt]
          simp
        rw [natFinSum_congr (2 ^ n) h1, natFinSum_const, Nat.mul_one]
        simp
      · have h0 : ∀ v, v < 2 ^ n → (if decide (par2 n (cosetElem n c v) = 0) = true then 1 else 0) = 0 := by
          intro v _
          rw [par2_cosetElem n c v hc_lt]
          simp [hc0]
        rw [natFinSum_congr (2 ^ n) h0, natFinSum_zero]
        simp [hc0]
    rw [natFinSum_congr (2 ^ n) hc]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
    exact natFinSum_indicator (fun _ => 2 ^ n) 0 (2 ^ n) hpos

/-- Non-vacuity of `xor_pair_pigeonhole` for every `n >= 1`: the full indicator
    `B := fun _ => true` strictly exceeds `2 ^ (n - 1)`. -/
theorem nonvacuity_xor_pair_pigeonhole (n : Nat) (hn : 1 <= n) :
    2 ^ (n - 1) < natFinSum (fun _ => if (true : Bool) then 1 else 0) (2 ^ n) := by
  simp only [↓reduceIte, natFinSum_const, Nat.mul_one]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) hn1
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega : 0 < 2)
  omega

/-- Bounded universal boolean verifier for finite-rank witness checking (kernel reduction only). -/
def allBelow (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allBelow P k && P k

theorem allBelow_true {P : Nat → Bool} :
    ∀ k, allBelow P k = true → ∀ i, i < k → P i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases he : i = k
    · subst he; exact h.2
    · exact allBelow_true k h.1 i (by omega)

def checkProper4APFreeZ4 (n : Nat) (A : Nat → Bool) : Bool :=
  allBelow (fun x =>
    allBelow (fun d =>
      !(decide (z4Dbl n d ≠ 0) &&
        A x &&
        A (z4Add n x d) &&
        A (z4Add n (z4Add n x d) d) &&
        A (z4Add n (z4Add n (z4Add n x d) d) d))) (4 ^ n)) (4 ^ n)

theorem isProper4APFreeZ4_of_check (n : Nat) (A : Nat → Bool)
    (hcheck : checkProper4APFreeZ4 n A = true) : IsProper4APFreeZ4 n A := by
  intro x d hx hd hnz h0 h1 h2 h3
  have hx_ok := allBelow_true (4 ^ n) hcheck x hx
  have hd_ok := allBelow_true (4 ^ n) hx_ok d hd
  have hnz_b : decide (z4Dbl n d ≠ 0) = true := decide_eq_true hnz
  simp only [hnz_b, h0, h1, h2, h3, Bool.and_true, Bool.not_true] at hd_ok
  exact Bool.noConfusion hd_ok

/-- Tight 3-point witness `{0, 1, 2} ⊆ Z/4Z` matching `2^(1-1) * (2^1 + 1) = 3`. -/
def witness1_3 (x : Nat) : Bool := decide (x < 3)

theorem z4_1_witness3_is_proper_4ap_free :
    IsProper4APFreeZ4 1 witness1_3 ∧ cardZ4 1 witness1_3 = 3 := by
  exact ⟨isProper4APFreeZ4_of_check 1 witness1_3 rfl, rfl⟩

/-- Exact extremal value `r_4^{proper}(Z/4Z) = 3` (upper bound from
    `z4n_proper_4ap_universal_ub`, lower bound from `witness1_3`). -/
theorem z4_1_r4_proper_eq_3 :
    (∀ A, IsProper4APFreeZ4 1 A → cardZ4 1 A <= 3) ∧
    (∃ A, IsProper4APFreeZ4 1 A ∧ cardZ4 1 A = 3) := by
  constructor
  · intro A hA
    have hub := z4n_proper_4ap_universal_ub 1 (Nat.le_refl 1) A hA
    exact hub
  · exact ⟨witness1_3, z4_1_witness3_is_proper_4ap_free⟩

/-- Tight 10-point witness `{0, 1, 2, 4, 5, 7, 8, 9, 10, 14} ⊆ (Z/4Z)^2` with coset
    profile `(4, 2, 2, 2)` matching `2^(2-1) * (2^2 + 1) = 10`. -/
def witness2_10 (x : Nat) : Bool :=
  x == 0 || x == 1 || x == 2 || x == 4 || x == 5 ||
  x == 7 || x == 8 || x == 9 || x == 10 || x == 14

theorem z4_2_witness10_is_proper_4ap_free :
    IsProper4APFreeZ4 2 witness2_10 ∧ cardZ4 2 witness2_10 = 10 := by
  exact ⟨isProper4APFreeZ4_of_check 2 witness2_10 rfl, rfl⟩

/-- Exact extremal value `r_4^{proper}((Z/4Z)^2) = 10` (upper bound from
    `z4n_proper_4ap_universal_ub`, lower bound from `witness2_10`). -/
theorem z4_2_r4_proper_eq_10 :
    (∀ A, IsProper4APFreeZ4 2 A → cardZ4 2 A <= 10) ∧
    (∃ A, IsProper4APFreeZ4 2 A ∧ cardZ4 2 A = 10) := by
  constructor
  · intro A hA
    have hub := z4n_proper_4ap_universal_ub 2 (by omega) A hA
    exact hub
  · exact ⟨witness2_10, z4_2_witness10_is_proper_4ap_free⟩

end Erdos142.M18Z4nUniversalCoset
