set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M103 — Anisotropic Quadratic 5-AP Annihilation, `F_5^3` Isotropic Refutation, & Convexity / Rankin 2-Shell Audit

- **Original atlas filename:** `M04_GoogleAudit_AnisotropicRuzsa_ConvexCeiling.lean`
- **Namespace:** `Erdos142.M04GoogleAuditAnisotropicConvex`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `D_Refutation`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to three proof-script issues: (1) an uninstantiated `rw` on a
universally quantified hypothesis in `anisotropic_fiveAP_annihilation_all_primes`,
(2) a single-line `by ...; ...` tactic-block scoping error in the same proof, and
(3) default `maxRecDepth` exhaustion when evaluating `natFinSum ... 125` directly via
`by decide` in `google_search_isotropic_popular_diff_refutation`. No mathematical
defects were found in any of the 9 original theorem statements. All 9 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core (using clean 5-chunk `natFinSum_add_split` evaluation with default recursion
limits and zero warnings), accompanied by supplementary non-vacuity, modular `F_p^n`,
weighted-quadratic, isotropic-line, and all-dimension Rankin multi-shell theorems.

**Exact formal boundary:** This module machine-checks:
1. Exact `Nat` quadratic shift and second finite-difference identities for `Q(x) = Σ x_i^2`,
   universal prime `p >= 5` anisotropic-step 5-AP annihilation for two-residue sets
   `{y : Q(y) % p ∈ {s1, s2}}` (both in `Nat` and reduced mod `p` on `F_p^n`, plus the
   diagonal weighted generalization `Q_w(x) = Σ w_i x_i^2`), and prime/anisotropic
   non-vacuity witnesses (`p = 5`, `p = 7`, all `n >= 1`).
2. Formal refutation of the `F_5^3` isotropic popular-difference claim: for
   `A = {x ∈ F_5^3 : (a^2 + b^2 + c^2) % 5 ∈ {0, 1}}`, `|A| = 55`, while the nonzero
   isotropic difference `d = (1, 2, 0)` (index `11`) has `15` five-APs, beating `α^5 * 125`
   (`55^5 < 15 * 125^4`), backed by the general orthogonal-isotropic line law; contrasted
   with the genuinely anisotropic witness `Q(a, b) = a^2 + 2 b^2` on `F_5^2` (`|A| = 7`,
   `Q(d) ≠ 0` for all `d ≠ 0`, and `0` nontrivial 5-APs across all `d ≠ 0`).
3. Strictly-convex grid single-level-set 3-AP-freeness (with all-dimension non-vacuity via
   the squared Euclidean norm on `Z^d`), the 1D Rankin 2-shell witness admitting the 3-AP
   `(0, 1, 2)` while forbidding 5-APs in `Fin 5`, and the sharp all-dimension Rankin
   2-shell / 3-shell 5-AP-freeness theorem (with 3-AP/4-AP witnesses in every `n >= 1`
   and a 4-shell 5-AP sharpness witness).

This module does not prove Chevalley-Warning in general dimension, does not formalize
asymptotic Bergelson-Host-Kra or Gowers `U^4` inverse theory, and does not prove
asymptotic bounds on `r_k(N)`.
-/

namespace Erdos142.M04GoogleAuditAnisotropicConvex

/-! ### Part 1: Zero-Mathlib Quadratic Form `Q` & Universal Prime `p >= 5` Anisotropic 5-AP Annihilation -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_add_split (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by simp [natFinSum]
  | b + 1 => by
    rw [Nat.add_succ]
    simp only [natFinSum]
    rw [natFinSum_add_split f a b]
    omega

def quadSum (n : Nat) (x : Nat → Nat) : Nat := natFinSum (fun i => x i * x i) n

def bilinSum (n : Nat) (x d : Nat → Nat) : Nat := natFinSum (fun i => x i * d i) n

theorem quadSum_shift (n : Nat) (x d : Nat → Nat) (j : Nat) :
    quadSum n (fun i => x i + j * d i) = quadSum n x + 2 * j * bilinSum n x d + j * j * quadSum n d := by
  unfold quadSum bilinSum
  induction n with
  | zero => simp [natFinSum]
  | succ q ih =>
    simp only [natFinSum]
    rw [ih]
    grind

/-- **THEOREM 1A (ZERO-SORRY EXACT SECOND FINITE DIFFERENCE OF `Q` ON `F_p^n`)**:
    `Q(x + 2d) + Q(x) = 2 * Q(x + d) + 2 * Q(d)` (exact in `Nat`, hence mod every `p`!) -/
theorem quadForm_second_diff_exact (n : Nat) (x d : Nat → Nat) :
    quadSum n (fun i => x i + 2 * d i) + quadSum n x =
    2 * quadSum n (fun i => x i + d i) + 2 * quadSum n d := by
  have h1 := quadSum_shift n x d 1
  simp only [Nat.one_mul] at h1
  have h2 := quadSum_shift n x d 2
  rw [h1, h2]
  grind

def IsPrimeNat (p : Nat) : Prop :=
  2 <= p ∧ ∀ a b : Nat, p ∣ (a * b) → p ∣ a ∨ p ∣ b

theorem prime_cancel_small (p k c : Nat) (hp : IsPrimeNat p) (hk_pos : 0 < k) (hk_lt : k < p)
    (hdiv : p ∣ (k * c)) : p ∣ c := by
  cases hp.2 k c hdiv with
  | inl hpk =>
    match hpk with
    | ⟨q, hq⟩ =>
      cases q with
      | zero =>
        simp at hq
        omega
      | succ r =>
        rw [Nat.mul_succ] at hq
        omega
  | inr hpc => exact hpc

/-- Helper: Over ANY prime `p >= 5`, if `a + j*b + j^2*c` hits the SAME residue mod `p` at three distinct indices
    `i < j < k < 5`, then `p ∣ c`! -/
theorem quad_three_hits_forces_zero (p a b c i j k : Nat) (hp : IsPrimeNat p) (hp5 : 5 <= p)
    (hij : i < j) (hjk : j < k) (hk5 : k < 5)
    (heq1 : (a + i * b + i * i * c) % p = (a + j * b + j * j * c) % p)
    (heq2 : (a + i * b + i * i * c) % p = (a + k * b + k * k * c) % p) :
    p ∣ c := by
  have hdvd_diff : ∀ u v, u <= v → u % p = v % p → p ∣ (v - u) := by
    intro u v huv hmod
    have h1 := Nat.div_add_mod u p
    have h2 := Nat.div_add_mod v p
    refine ⟨v / p - u / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have h1 : p ∣ ((j - i) * (b + (j + i) * c)) := by
    have hle : a + i * b + i * i * c <= a + j * b + j * j * c := by
      have hm1 : i * b <= j * b := Nat.mul_le_mul_right b (by omega)
      have hm2 : i * i * c <= j * j * c :=
        Nat.mul_le_mul_right c (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hd := hdvd_diff _ _ hle heq1
    have he : (a + j * b + j * j * c) - (a + i * b + i * i * c) = (j - i) * (b + (j + i) * c) := by
      have hi1 : i <= j := by omega
      have hI : (((a + j * b + j * j * c) - (a + i * b + i * i * c) : Nat) : Int) =
                (((j - i) * (b + (j + i) * c) : Nat) : Int) := by
        rw [Int.ofNat_sub hle]
        push_cast
        rw [Int.ofNat_sub hi1]
        grind
      omega
    rw [he] at hd
    exact hd
  have h2 : p ∣ ((k - i) * (b + (k + i) * c)) := by
    have hle : a + i * b + i * i * c <= a + k * b + k * k * c := by
      have hm1 : i * b <= k * b := Nat.mul_le_mul_right b (by omega)
      have hm2 : i * i * c <= k * k * c :=
        Nat.mul_le_mul_right c (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hd := hdvd_diff _ _ hle heq2
    have he : (a + k * b + k * k * c) - (a + i * b + i * i * c) = (k - i) * (b + (k + i) * c) := by
      have hi1 : i <= k := by omega
      have hI : (((a + k * b + k * k * c) - (a + i * b + i * i * c) : Nat) : Int) =
                (((k - i) * (b + (k + i) * c) : Nat) : Int) := by
        rw [Int.ofNat_sub hle]
        push_cast
        rw [Int.ofNat_sub hi1]
        grind
      omega
    rw [he] at hd
    exact hd
  have hb1 : p ∣ (b + (j + i) * c) := prime_cancel_small p (j - i) _ hp (by omega) (by omega) h1
  have hb2 : p ∣ (b + (k + i) * c) := prime_cancel_small p (k - i) _ hp (by omega) (by omega) h2
  have hsub : p ∣ ((b + (k + i) * c) - (b + (j + i) * c)) := by
    match hb1, hb2 with
    | ⟨q1, hq1⟩, ⟨q2, hq2⟩ =>
      refine ⟨q2 - q1, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
  have hre : (b + (k + i) * c) - (b + (j + i) * c) = (k - j) * c := by
    have hkj : j <= k := by omega
    have hle : b + (j + i) * c <= b + (k + i) * c :=
      Nat.add_le_add_left (Nat.mul_le_mul_right c (by omega)) b
    have hI : (((b + (k + i) * c) - (b + (j + i) * c) : Nat) : Int) = (((k - j) * c : Nat) : Int) := by
      rw [Int.ofNat_sub hle]
      push_cast
      rw [Int.ofNat_sub hkj]
      grind
    omega
  rw [hre] at hsub
  exact prime_cancel_small p (k - j) c hp (by omega) (by omega) hsub

/-- Helper: pigeonhole on 5 evaluations of `a + j*b + j^2*c` landing in `{s1, s2}` mod prime `p >= 5` forces `p ∣ c`. -/
theorem quad_five_in_two_forces_zero (p a b c s1 s2 : Nat) (hp : IsPrimeNat p) (hp5 : 5 <= p)
    (hval : ∀ j, j < 5 → (a + j * b + j * j * c) % p = s1 ∨ (a + j * b + j * j * c) % p = s2) :
    p ∣ c := by
  have m0 := hval 0 (by omega)
  have m1 := hval 1 (by omega)
  have m2 := hval 2 (by omega)
  have m3 := hval 3 (by omega)
  have m4 := hval 4 (by omega)
  cases m0 with
  | inl e0 =>
    cases m1 with
    | inl e1 =>
      cases m2 with
      | inl e2 => exact quad_three_hits_forces_zero p a b c 0 1 2 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e2.symm)
      | inr e2 =>
        cases m3 with
        | inl e3 => exact quad_three_hits_forces_zero p a b c 0 1 3 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e3.symm)
        | inr e3 =>
          cases m4 with
          | inl e4 => exact quad_three_hits_forces_zero p a b c 0 1 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e4.symm)
          | inr e4 => exact quad_three_hits_forces_zero p a b c 2 3 4 hp hp5 (by omega) (by omega) (by omega) (e2.trans e3.symm) (e2.trans e4.symm)
    | inr e1 =>
      cases m2 with
      | inl e2 =>
        cases m3 with
        | inl e3 => exact quad_three_hits_forces_zero p a b c 0 2 3 hp hp5 (by omega) (by omega) (by omega) (e0.trans e2.symm) (e0.trans e3.symm)
        | inr e3 =>
          cases m4 with
          | inl e4 => exact quad_three_hits_forces_zero p a b c 0 2 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e2.symm) (e0.trans e4.symm)
          | inr e4 => exact quad_three_hits_forces_zero p a b c 1 3 4 hp hp5 (by omega) (by omega) (by omega) (e1.trans e3.symm) (e1.trans e4.symm)
      | inr e2 =>
        cases m3 with
        | inl e3 =>
          cases m4 with
          | inl e4 => exact quad_three_hits_forces_zero p a b c 0 3 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e3.symm) (e0.trans e4.symm)
          | inr e4 => exact quad_three_hits_forces_zero p a b c 1 2 4 hp hp5 (by omega) (by omega) (by omega) (e1.trans e2.symm) (e1.trans e4.symm)
        | inr e3 => exact quad_three_hits_forces_zero p a b c 1 2 3 hp hp5 (by omega) (by omega) (by omega) (e1.trans e2.symm) (e1.trans e3.symm)
  | inr e0 =>
    cases m1 with
    | inr e1 =>
      cases m2 with
      | inr e2 => exact quad_three_hits_forces_zero p a b c 0 1 2 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e2.symm)
      | inl e2 =>
        cases m3 with
        | inr e3 => exact quad_three_hits_forces_zero p a b c 0 1 3 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e3.symm)
        | inl e3 =>
          cases m4 with
          | inr e4 => exact quad_three_hits_forces_zero p a b c 0 1 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e1.symm) (e0.trans e4.symm)
          | inl e4 => exact quad_three_hits_forces_zero p a b c 2 3 4 hp hp5 (by omega) (by omega) (by omega) (e2.trans e3.symm) (e2.trans e4.symm)
    | inl e1 =>
      cases m2 with
      | inr e2 =>
        cases m3 with
        | inr e3 => exact quad_three_hits_forces_zero p a b c 0 2 3 hp hp5 (by omega) (by omega) (by omega) (e0.trans e2.symm) (e0.trans e3.symm)
        | inl e3 =>
          cases m4 with
          | inr e4 => exact quad_three_hits_forces_zero p a b c 0 2 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e2.symm) (e0.trans e4.symm)
          | inl e4 => exact quad_three_hits_forces_zero p a b c 1 3 4 hp hp5 (by omega) (by omega) (by omega) (e1.trans e3.symm) (e1.trans e4.symm)
      | inl e2 =>
        cases m3 with
        | inr e3 =>
          cases m4 with
          | inr e4 => exact quad_three_hits_forces_zero p a b c 0 3 4 hp hp5 (by omega) (by omega) (by omega) (e0.trans e3.symm) (e0.trans e4.symm)
          | inl e4 => exact quad_three_hits_forces_zero p a b c 1 2 4 hp hp5 (by omega) (by omega) (by omega) (e1.trans e2.symm) (e1.trans e4.symm)
        | inl e3 => exact quad_three_hits_forces_zero p a b c 1 2 3 hp hp5 (by omega) (by omega) (by omega) (e1.trans e2.symm) (e1.trans e3.symm)

/-- **THEOREM 1B (UNIVERSAL PRIME `p >= 5` ANISOTROPIC 5-AP ANNIHILATION — ZERO MATHLIB, ZERO SORRY!)**:
    For EVERY prime `p >= 5`, EVERY dimension `n`, ANY two target residues `s1, s2`, and ANY `x, d` with
    `quadSum n d % p ≠ 0`: `A = {y : quadSum n y % p ∈ {s1, s2}}` contains **NO** 5-AP `(x, x+d, x+2d, x+3d, x+4d)`! -/
theorem anisotropic_fiveAP_annihilation_all_primes (n p s1 s2 : Nat) (hp : IsPrimeNat p) (hp5 : 5 <= p)
    (x d : Nat → Nat) (haniso : quadSum n d % p ≠ 0)
    (h5ap : ∀ j, j < 5 → quadSum n (fun i => x i + j * d i) % p = s1 ∨ quadSum n (fun i => x i + j * d i) % p = s2) :
    False := by
  let a := quadSum n x
  let b := 2 * bilinSum n x d
  let c := quadSum n d
  have hval : ∀ j, j < 5 → (a + j * b + j * j * c) % p = s1 ∨ (a + j * b + j * j * c) % p = s2 := by
    intro j hj
    have hsh := quadSum_shift n x d j
    have he : quadSum n x + 2 * j * bilinSum n x d + j * j * quadSum n d = a + j * b + j * j * c := by
      unfold a b c
      grind
    have hj5 := h5ap j hj
    rw [hsh, he] at hj5
    exact hj5
  have hdvd : p ∣ c := quad_five_in_two_forces_zero p a b c s1 s2 hp hp5 hval
  match hdvd with
  | ⟨q, hq⟩ =>
    have hmod : c % p = 0 := by
      rw [hq, Nat.mul_mod_right]
    exact haniso hmod

/-! ### Part 1 Supplementary: Non-Vacuity, Modular `F_p^n` Lift, & Weighted Diagonal Quadratic Forms -/

theorem isPrimeNat_5 : IsPrimeNat 5 := by
  refine ⟨by omega, ?_⟩
  intro a b hdiv
  match hdiv with
  | ⟨q, hq⟩ =>
    have hmod : ((a % 5) * (b % 5)) % 5 = 0 := by
      have h1 : (a * b) % 5 = 0 := by
        rw [hq, Nat.mul_mod_right]
      rw [Nat.mul_mod] at h1
      exact h1
    have hfin : ∀ r s : Fin 5, (r.val * s.val) % 5 = 0 → r.val = 0 ∨ s.val = 0 := by decide
    have hor := hfin ⟨a % 5, Nat.mod_lt a (by omega)⟩ ⟨b % 5, Nat.mod_lt b (by omega)⟩ hmod
    dsimp only at hor
    cases hor with
    | inl ha =>
      left
      refine ⟨a / 5, ?_⟩
      have := Nat.div_add_mod a 5
      omega
    | inr hb =>
      right
      refine ⟨b / 5, ?_⟩
      have := Nat.div_add_mod b 5
      omega

theorem isPrimeNat_7 : IsPrimeNat 7 := by
  refine ⟨by omega, ?_⟩
  intro a b hdiv
  match hdiv with
  | ⟨q, hq⟩ =>
    have hmod : ((a % 7) * (b % 7)) % 7 = 0 := by
      have h1 : (a * b) % 7 = 0 := by
        rw [hq, Nat.mul_mod_right]
      rw [Nat.mul_mod] at h1
      exact h1
    have hfin : ∀ r s : Fin 7, (r.val * s.val) % 7 = 0 → r.val = 0 ∨ s.val = 0 := by decide
    have hor := hfin ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨b % 7, Nat.mod_lt b (by omega)⟩ hmod
    dsimp only at hor
    cases hor with
    | inl ha =>
      left
      refine ⟨a / 7, ?_⟩
      have := Nat.div_add_mod a 7
      omega
    | inr hb =>
      right
      refine ⟨b / 7, ?_⟩
      have := Nat.div_add_mod b 7
      omega

/-- Non-vacuity of the anisotropic-step precondition in Theorem 1B: for every `n >= 1` and `p >= 2`,
    the first basis vector `e_0` satisfies `quadSum n e_0 % p = 1 ≠ 0`. -/
theorem nonvacuity_anisotropic_step (n p : Nat) (hn : 1 <= n) (hp : 2 <= p) :
    quadSum n (fun i => if i = 0 then 1 else 0) % p ≠ 0 := by
  have hq : ∀ m, 1 <= m → quadSum m (fun i => if i = 0 then 1 else 0) = 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [quadSum, natFinSum]
      | succ r =>
        have hih := ih (by omega)
        change quadSum (r + 1) (fun i => if i = 0 then 1 else 0) +
          (if r + 1 = 0 then 1 else 0) * (if r + 1 = 0 then 1 else 0) = 1
        rw [hih]
        simp
  rw [hq n hn, Nat.mod_eq_of_lt (by omega)]
  omega

theorem quadSum_mod_eq (n p : Nat) (x : Nat → Nat) :
    quadSum n (fun i => x i % p) % p = quadSum n x % p := by
  unfold quadSum
  induction n with
  | zero => simp [natFinSum]
  | succ k ih =>
    simp only [natFinSum]
    rw [Nat.add_mod, ih]
    have hsq : ((x k % p) * (x k % p)) % p = (x k * x k) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hsq, ← Nat.add_mod]

/-- Modular `F_p^n` lift of Theorem 1B: reducing coordinates `(x i + j * d i) % p` preserves the
    universal prime `p >= 5` anisotropic 5-AP annihilation bound. -/
theorem anisotropic_fiveAP_annihilation_Fp (n p s1 s2 : Nat) (hp : IsPrimeNat p) (hp5 : 5 <= p)
    (x d : Nat → Nat) (haniso : quadSum n d % p ≠ 0)
    (h5ap : ∀ j, j < 5 →
      quadSum n (fun i => (x i + j * d i) % p) % p = s1 ∨
      quadSum n (fun i => (x i + j * d i) % p) % p = s2) :
    False := by
  apply anisotropic_fiveAP_annihilation_all_primes n p s1 s2 hp hp5 x d haniso
  intro j hj
  have hmod := quadSum_mod_eq n p (fun i => x i + j * d i)
  rw [← hmod]
  exact h5ap j hj

def weightedQuadSum (n : Nat) (w x : Nat → Nat) : Nat :=
  natFinSum (fun i => w i * (x i * x i)) n

def weightedBilinSum (n : Nat) (w x d : Nat → Nat) : Nat :=
  natFinSum (fun i => w i * (x i * d i)) n

theorem weightedQuadSum_shift (n : Nat) (w x d : Nat → Nat) (j : Nat) :
    weightedQuadSum n w (fun i => x i + j * d i) =
    weightedQuadSum n w x + 2 * j * weightedBilinSum n w x d + j * j * weightedQuadSum n w d := by
  unfold weightedQuadSum weightedBilinSum
  induction n with
  | zero => simp [natFinSum]
  | succ q ih =>
    simp only [natFinSum]
    rw [ih]
    grind

/-- Weighted diagonal quadratic generalization of Theorem 1B (directly covering forms such as
    `Q(a, b) = a^2 + 2*b^2` in Part 2 across all primes `p >= 5` and all dimensions `n`). -/
theorem weighted_anisotropic_fiveAP_annihilation_all_primes (n p s1 s2 : Nat)
    (hp : IsPrimeNat p) (hp5 : 5 <= p) (w x d : Nat → Nat)
    (haniso : weightedQuadSum n w d % p ≠ 0)
    (h5ap : ∀ j, j < 5 →
      weightedQuadSum n w (fun i => x i + j * d i) % p = s1 ∨
      weightedQuadSum n w (fun i => x i + j * d i) % p = s2) :
    False := by
  let a := weightedQuadSum n w x
  let b := 2 * weightedBilinSum n w x d
  let c := weightedQuadSum n w d
  have hval : ∀ j, j < 5 → (a + j * b + j * j * c) % p = s1 ∨ (a + j * b + j * j * c) % p = s2 := by
    intro j hj
    have hsh := weightedQuadSum_shift n w x d j
    have he : weightedQuadSum n w x + 2 * j * weightedBilinSum n w x d + j * j * weightedQuadSum n w d =
              a + j * b + j * j * c := by
      unfold a b c
      grind
    have hj5 := h5ap j hj
    rw [hsh, he] at hj5
    exact hj5
  have hdvd : p ∣ c := quad_five_in_two_forces_zero p a b c s1 s2 hp hp5 hval
  match hdvd with
  | ⟨q, hq⟩ =>
    have hmod : c % p = 0 := by
      rw [hq, Nat.mul_mod_right]
    exact haniso hmod

/-- Complementary isotropic-line law: whenever `d` is isotropic (`p ∣ Q(d)`) and orthogonal to `x`
    (`p ∣ 2*B(x, d)`), `Q(x + j*d) % p = Q(x) % p` is constant for EVERY `j : Nat`. -/
theorem isotropic_orthogonal_line_constant (n p : Nat) (x d : Nat → Nat)
    (hiso : p ∣ quadSum n d) (hortho : p ∣ (2 * bilinSum n x d)) (j : Nat) :
    quadSum n (fun i => x i + j * d i) % p = quadSum n x % p := by
  rw [quadSum_shift n x d j]
  match hiso, hortho with
  | ⟨qc, hqc⟩, ⟨qb, hqb⟩ =>
    have he : quadSum n x + 2 * j * bilinSum n x d + j * j * quadSum n d =
              quadSum n x + p * (j * qb + j * j * qc) := by
      have h2 : 2 * j * bilinSum n x d = j * (2 * bilinSum n x d) := by grind
      rw [h2, hqb, hqc]
      grind
    rw [he, Nat.add_mul_mod_self_left]

/-! ### Part 2: FORMAL REFUTATION OF GOOGLE AI SEARCH'S `F_5^3` OVERCLAIM & FIXED ANISOTROPIC `F_5^2` WITNESS! -/

def inQuad01_F5_3 (x : Nat) : Bool :=
  let a := x % 5; let b := (x / 5) % 5; let c := (x / 25) % 5
  let q := (a * a + b * b + c * c) % 5
  q == 0 || q == 1

def f5Add3 (x y : Nat) : Nat :=
  let a := (x % 5 + y % 5) % 5
  let b := ((x / 5) % 5 + (y / 5) % 5) % 5
  let c := ((x / 25) % 5 + (y / 25) % 5) % 5
  a + 5 * b + 25 * c

def count5AP_F5_3 (d : Nat) : Nat :=
  natFinSum (fun x =>
    let x1 := f5Add3 x d; let x2 := f5Add3 x1 d; let x3 := f5Add3 x2 d; let x4 := f5Add3 x3 d
    if inQuad01_F5_3 x && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 125

private theorem natFinSum_125_chunks (f : Nat → Nat) :
    natFinSum f 125 =
      natFinSum f 25 +
      natFinSum (fun i => f (25 + i)) 25 +
      natFinSum (fun i => f (50 + i)) 25 +
      natFinSum (fun i => f (75 + i)) 25 +
      natFinSum (fun i => f (100 + i)) 25 := by
  calc natFinSum f 125
      = natFinSum f (100 + 25) := rfl
    _ = natFinSum f 100 + natFinSum (fun i => f (100 + i)) 25 := natFinSum_add_split f 100 25
    _ = natFinSum f (75 + 25) + natFinSum (fun i => f (100 + i)) 25 := rfl
    _ = natFinSum f 75 + natFinSum (fun i => f (75 + i)) 25 + natFinSum (fun i => f (100 + i)) 25 := by
          rw [natFinSum_add_split f 75 25]
    _ = natFinSum f (50 + 25) + natFinSum (fun i => f (75 + i)) 25 + natFinSum (fun i => f (100 + i)) 25 := rfl
    _ = natFinSum f 50 + natFinSum (fun i => f (50 + i)) 25 + natFinSum (fun i => f (75 + i)) 25 +
          natFinSum (fun i => f (100 + i)) 25 := by
          rw [natFinSum_add_split f 50 25]
    _ = natFinSum f (25 + 25) + natFinSum (fun i => f (50 + i)) 25 + natFinSum (fun i => f (75 + i)) 25 +
          natFinSum (fun i => f (100 + i)) 25 := rfl
    _ = natFinSum f 25 + natFinSum (fun i => f (25 + i)) 25 + natFinSum (fun i => f (50 + i)) 25 +
          natFinSum (fun i => f (75 + i)) 25 + natFinSum (fun i => f (100 + i)) 25 := by
          rw [natFinSum_add_split f 25 25]

/-- **THEOREM 2 (FORMAL REFUTATION OF GOOGLE AI SEARCH'S POPULAR-DIFFERENCE CLAIM ON `F_5^3`, Zero-native_decide!)**:
    In `F_5^3` (`N = 125`), `A = {x : Q(x) ∈ {0, 1}}` has size `55`, yet the nonzero isotropic step
    `d = (1, 2, 0)` (index `1 + 5*2 = 11`) has `15` five-APs, beating `α^5 * 125` by `7.28x` (`15 * 125^4 > 55^5`)! -/
theorem google_search_isotropic_popular_diff_refutation :
    natFinSum (fun x => if inQuad01_F5_3 x then 1 else 0) 125 = 55 ∧
    count5AP_F5_3 11 = 15 ∧
    55 ^ 5 < 15 * 125 ^ 4 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [natFinSum_125_chunks]
    have c0 : natFinSum (fun x => if inQuad01_F5_3 x then 1 else 0) 25 = 13 := by decide
    have c1 : natFinSum (fun i => if inQuad01_F5_3 (25 + i) then 1 else 0) 25 = 13 := by decide
    have c2 : natFinSum (fun i => if inQuad01_F5_3 (50 + i) then 1 else 0) 25 = 8 := by decide
    have c3 : natFinSum (fun i => if inQuad01_F5_3 (75 + i) then 1 else 0) 25 = 8 := by decide
    have c4 : natFinSum (fun i => if inQuad01_F5_3 (100 + i) then 1 else 0) 25 = 13 := by decide
    rw [c0, c1, c2, c3, c4]
  · unfold count5AP_F5_3
    rw [natFinSum_125_chunks]
    have c0 : natFinSum (fun x =>
      let x1 := f5Add3 x 11; let x2 := f5Add3 x1 11; let x3 := f5Add3 x2 11; let x4 := f5Add3 x3 11
      if inQuad01_F5_3 x && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 25 = 5 := by decide
    have c1 : natFinSum (fun i =>
      let x1 := f5Add3 (25 + i) 11; let x2 := f5Add3 x1 11; let x3 := f5Add3 x2 11; let x4 := f5Add3 x3 11
      if inQuad01_F5_3 (25 + i) && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 25 = 5 := by decide
    have c2 : natFinSum (fun i =>
      let x1 := f5Add3 (50 + i) 11; let x2 := f5Add3 x1 11; let x3 := f5Add3 x2 11; let x4 := f5Add3 x3 11
      if inQuad01_F5_3 (50 + i) && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 25 = 0 := by decide
    have c3 : natFinSum (fun i =>
      let x1 := f5Add3 (75 + i) 11; let x2 := f5Add3 x1 11; let x3 := f5Add3 x2 11; let x4 := f5Add3 x3 11
      if inQuad01_F5_3 (75 + i) && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 25 = 0 := by decide
    have c4 : natFinSum (fun i =>
      let x1 := f5Add3 (100 + i) 11; let x2 := f5Add3 x1 11; let x3 := f5Add3 x2 11; let x4 := f5Add3 x3 11
      if inQuad01_F5_3 (100 + i) && inQuad01_F5_3 x1 && inQuad01_F5_3 x2 && inQuad01_F5_3 x3 && inQuad01_F5_3 x4 then 1 else 0) 25 = 5 := by decide
    rw [c0, c1, c2, c3, c4]

/-- Explicit certification that `d = 11` in `F_5^3` is the nonzero isotropic vector `(1, 2, 0)`
    with `Q(1, 2, 0) = 5 ≡ 0 (mod 5)`, explaining why Theorem 1B does not block `d = 11`. -/
theorem f5_3_step11_is_nonzero_isotropic :
    11 % 5 = 1 ∧ (11 / 5) % 5 = 2 ∧ (11 / 25) % 5 = 0 ∧
    quadSum 3 (fun i => if i = 0 then 1 else if i = 1 then 2 else 0) % 5 = 0 := by decide

def quadAniso2 (x : Nat) : Nat :=
  let a := x % 5; let b := (x / 5) % 5
  (a * a + 2 * b * b) % 5

def inAniso01_F5_2 (x : Nat) : Bool := quadAniso2 x == 0 || quadAniso2 x == 1

def f5Add2 (x y : Nat) : Nat := ((x % 5 + y % 5) % 5) + 5 * (((x / 5) % 5 + (y / 5) % 5) % 5)

/-- **THEOREM 3 (FIXED TRULY ANISOTROPIC WITNESS ON `F_5^2`: `Q(x, y) = x^2 + 2*y^2`, ZERO NONTRIVIAL 5-APs FOR ALL `d ≠ 0`!)**: -/
theorem fixed_anisotropic_f5_2_zero_5ap :
    (∀ d : Fin 25, 0 < d.val → quadAniso2 d.val ≠ 0) ∧
    natFinSum (fun x => if inAniso01_F5_2 x then 1 else 0) 25 = 7 ∧
    (∀ x d : Fin 25, 0 < d.val →
      let x1 := f5Add2 x.val d.val; let x2 := f5Add2 x1 d.val
      let x3 := f5Add2 x2 d.val; let x4 := f5Add2 x3 d.val
      (inAniso01_F5_2 x.val && inAniso01_F5_2 x1 && inAniso01_F5_2 x2 && inAniso01_F5_2 x3 && inAniso01_F5_2 x4) = false) := by decide

def count5AP_Aniso_F5_2 (d : Nat) : Nat :=
  natFinSum (fun x =>
    let x1 := f5Add2 x d; let x2 := f5Add2 x1 d; let x3 := f5Add2 x2 d; let x4 := f5Add2 x3 d
    if inAniso01_F5_2 x && inAniso01_F5_2 x1 && inAniso01_F5_2 x2 && inAniso01_F5_2 x3 && inAniso01_F5_2 x4 then 1 else 0) 25

/-- Quantitative popular-difference refutation on `F_5^2`: the anisotropic witness `inAniso01_F5_2`
    has density `α = 7/25` (`7^5 > 0`), yet `count5AP_Aniso_F5_2 d = 0 < α^5 * 25` for EVERY nonzero `d ∈ F_5^2`. -/
theorem fixed_anisotropic_f5_2_popular_diff_refutation :
    ∀ d : Fin 25, 0 < d.val →
      count5AP_Aniso_F5_2 d.val = 0 ∧ count5AP_Aniso_F5_2 d.val * 25 ^ 4 < 7 ^ 5 := by decide

/-! ### Part 3: Snippet 2 Zero-Mathlib Convexity Ceiling & Formal Correction of Rankin's 2-Shell Union! -/

def StrictlyConvexGrid (d : Nat) (f : (Fin d → Int) → Int) : Prop :=
  ∀ x y : Fin d → Int, x ≠ y → (∀ i, (x i + y i) % 2 = 0) → f x + f y > 2 * f (fun i => (x i + y i) / 2)

/-- **THEOREM 4A (ZERO-MATHLIB STRICTLY-CONVEX SINGLE-LEVEL-SET 3-AP-FREE CEILING)**: -/
theorem strictly_convex_level_set_is_3AP_free (d : Nat) (f : (Fin d → Int) → Int)
    (hf : StrictlyConvexGrid d f) (R : Int) (x y z : Fin d → Int)
    (h_ap : ∀ i, x i + z i = 2 * y i) (h_ne : x ≠ z)
    (hx : f x = R) (hy : f y = R) (hz : f z = R) : False := by
  have heven : ∀ i, (x i + z i) % 2 = 0 := fun i => by
    rw [h_ap i]
    omega
  have hmid : (fun i => (x i + z i) / 2) = y := by
    funext i
    rw [h_ap i]
    omega
  have hstrict := hf x z h_ne heven
  rw [hmid, hx, hy, hz] at hstrict
  omega

def triG4 (a : Nat) : Nat :=
  if 2 <= a then (a - 2) * (a - 1) / 2 else (1 - a) * (2 - a) / 2

def rankin2Shell (a : Nat) : Bool := triG4 a == 0 || triG4 a == 1

/-- **THEOREM 4B (FORMAL CORRECTION OF GOOGLE AI SEARCH'S RANKIN PROSE)**:
    Unlike a single sphere, Rankin's 2-shell union `{a ∈ {0..4} : triG 4 a ∈ {0, 1}} = {0, 1, 2, 3}`
    **EXPLICITLY ADMITS NONTRIVIAL 3-APs** (`(0, 1, 2)`) while forbidding EVERY nontrivial 5-AP! -/
theorem rankin_two_shell_admits_3ap_but_5ap_free :
    (rankin2Shell 0 = true ∧ rankin2Shell 1 = true ∧ rankin2Shell 2 = true) ∧
    (∀ x d : Fin 5, 0 < d.val → x.val + 4 * d.val < 5 →
      (rankin2Shell x.val && rankin2Shell (x.val + d.val) && rankin2Shell (x.val + 2 * d.val) &&
       rankin2Shell (x.val + 3 * d.val) && rankin2Shell (x.val + 4 * d.val)) = false) := by decide

/-! ### Part 3 Supplementary: Non-Vacuity of `StrictlyConvexGrid` & Sharp All-Dimension Rankin Multi-Shell Theorems -/

def finIntSum : (d : Nat) → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, g => finIntSum d (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨d, Nat.lt_succ_self d⟩

theorem finIntSum_add :
    ∀ d (f g : Fin d → Int), finIntSum d (fun i => f i + g i) = finIntSum d f + finIntSum d g
  | 0, _, _ => rfl
  | d + 1, f, g => by
    simp only [finIntSum]
    rw [finIntSum_add d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem finIntSum_mul_left (c : Int) :
    ∀ d (f : Fin d → Int), finIntSum d (fun i => c * f i) = c * finIntSum d f
  | 0, _ => by simp [finIntSum]
  | d + 1, f => by
    simp only [finIntSum]
    rw [finIntSum_mul_left c d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

theorem finIntSum_nonneg :
    ∀ d (f : Fin d → Int), (∀ i, 0 ≤ f i) → 0 ≤ finIntSum d f
  | 0, _, _ => Int.le_refl 0
  | d + 1, f, hf => by
    simp only [finIntSum]
    have h1 := finIntSum_nonneg d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h2 := hf ⟨d, Nat.lt_succ_self d⟩
    omega

theorem finIntSum_pos_of_exists :
    ∀ d (f : Fin d → Int), (∀ i, 0 ≤ f i) → (∃ i : Fin d, 0 < f i) → 0 < finIntSum d f
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | d + 1, f, hf, ⟨i, hi⟩ => by
    simp only [finIntSum]
    by_cases heq : i.val = d
    · have h1 := finIntSum_nonneg d (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hf _)
      have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext heq
      rw [hi_eq] at hi
      omega
    · have hlt : i.val < d := by omega
      have h1 := finIntSum_pos_of_exists d (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => hf _) ⟨⟨i.val, hlt⟩, hi⟩
      have h2 := hf ⟨d, Nat.lt_succ_self d⟩
      omega

private theorem exists_ne_of_fin_fun_ne :
    ∀ d (x y : Fin d → Int), x ≠ y → ∃ i : Fin d, x i ≠ y i
  | 0, x, y, hne => by
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | d + 1, x, y, hne => by
    by_cases hlast : x ⟨d, Nat.lt_succ_self d⟩ = y ⟨d, Nat.lt_succ_self d⟩
    · have hpre_ne : (fun i : Fin d => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≠
                     (fun i : Fin d => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro heq
        apply hne
        funext i
        by_cases hi : i.val = d
        · have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi
          rw [hi_eq]
          exact hlast
        · have hlt : i.val < d := by omega
          have hstep := congrFun heq ⟨i.val, hlt⟩
          exact hstep
      match exists_ne_of_fin_fun_ne d _ _ hpre_ne with
      | ⟨j, hj⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
    · exact ⟨⟨d, Nat.lt_succ_self d⟩, hlast⟩

private theorem int_sq_nonneg_aux (a : Int) : 0 ≤ a * a := by
  match Int.le_total 0 a with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 ≤ -a := by omega
    have h1 : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have h2 : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  match Int.le_total 0 a with
  | Or.inl h =>
    have hp : 0 < a := by omega
    exact Int.mul_pos hp hp
  | Or.inr h =>
    have hp : 0 < -a := by omega
    have h1 : 0 < (-a) * (-a) := Int.mul_pos hp hp
    have h2 : (-a) * (-a) = a * a := by grind
    omega

def intGridSqNorm (d : Nat) (x : Fin d → Int) : Int :=
  finIntSum d (fun i => x i * x i)

/-- Unconditional non-vacuity of `StrictlyConvexGrid`: the squared Euclidean norm on `Z^d` is
    strictly convex on integer midpoints in EVERY dimension `d : Nat`. -/
theorem nonvacuity_strictly_convex_grid (d : Nat) : StrictlyConvexGrid d (intGridSqNorm d) := by
  intro x y hne heven
  let m : Fin d → Int := fun i => (x i + y i) / 2
  let δ : Fin d → Int := fun i => x i - m i
  have hpoint : ∀ i : Fin d, x i * x i + y i * y i = 2 * (m i * m i) + 2 * (δ i * δ i) := by
    intro i
    have hm : x i + y i = 2 * m i := by
      have hi := heven i
      dsimp only [m]
      omega
    have hδ : δ i = x i - m i := rfl
    grind
  have hsum : intGridSqNorm d x + intGridSqNorm d y =
      2 * intGridSqNorm d m + 2 * intGridSqNorm d δ := by
    unfold intGridSqNorm
    rw [← finIntSum_add, ← finIntSum_mul_left, ← finIntSum_mul_left, ← finIntSum_add]
    have hfun : (fun i => x i * x i + y i * y i) =
                (fun i => 2 * (m i * m i) + 2 * (δ i * δ i)) := funext hpoint
    rw [hfun]
  have hpos : 0 < intGridSqNorm d δ := by
    match exists_ne_of_fin_fun_ne d x y hne with
    | ⟨i0, hi0⟩ =>
      have hδne : δ i0 ≠ 0 := by
        have hm0 : x i0 + y i0 = 2 * m i0 := by
          have hi := heven i0
          dsimp only [m]
          omega
        dsimp only [δ]
        omega
      exact finIntSum_pos_of_exists d (fun i => δ i * δ i)
        (fun i => int_sq_nonneg_aux (δ i)) ⟨i0, int_sq_pos_of_ne_zero (δ i0) hδne⟩
  change intGridSqNorm d x + intGridSqNorm d y > 2 * intGridSqNorm d m
  omega

def triG4Int (a : Int) : Int := (a - 1) * (a - 2) / 2

theorem two_mul_triG4Int (a : Int) : 2 * triG4Int a = (a - 1) * (a - 2) := by
  unfold triG4Int
  have hmod : ((a - 1) * (a - 2)) % 2 = 0 := by
    have ha : a = 2 * (a / 2) + a % 2 := by omega
    have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
    cases hr with
    | inl h0 =>
      have he : (a - 1) * (a - 2) = 2 * ((2 * (a / 2) - 1) * (a / 2 - 1)) := by grind
      rw [he]
      omega
    | inr h1 =>
      have he : (a - 1) * (a - 2) = 2 * ((a / 2) * (2 * (a / 2) - 1)) := by grind
      rw [he]
      omega
  omega

/-- Exact agreement between `triG4` on `Nat` and the integer quadratic `triG4Int` on `Int`. -/
theorem triG4Int_eq_nat (a : Nat) : triG4Int (a : Int) = (triG4 a : Int) := by
  cases a with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 := two_mul_triG4Int (((m + 1 + 1 : Nat) : Int))
      have htri : triG4 (m + 1 + 1) = m * (m + 1) / 2 := by
        unfold triG4
        simp
      have heven : (m * (m + 1)) % 2 = 0 := by
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        cases hm with
        | inl h0 =>
          have hq : m = 2 * (m / 2) := by omega
          have he : m * (m + 1) = 2 * ((m / 2) * (m + 1)) := by grind
          rw [he]
          omega
        | inr h1' =>
          have hq : m + 1 = 2 * ((m + 1) / 2) := by omega
          have he : m * (m + 1) = 2 * (m * ((m + 1) / 2)) := by grind
          rw [he]
          omega
      rw [htri]
      have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by omega
      have h2I : (2 : Int) * ((m * (m + 1) / 2 : Nat) : Int) = ((m * (m + 1) : Nat) : Int) := by
        exact_mod_cast h2
      have h3 : (((m + 1 + 1 : Nat) : Int) - 1) * (((m + 1 + 1 : Nat) : Int) - 2) = ((m * (m + 1) : Nat) : Int) := by
        push_cast
        grind
      omega

def rankinTriSum (n : Nat) (x : Fin n → Int) : Int :=
  finIntSum n (fun i => triG4Int (x i))

theorem rankinTriSum_second_diff_step1 (n : Nat) (x d : Fin n → Int) :
    rankinTriSum n (fun i => x i + 2 * d i) + rankinTriSum n x =
    2 * rankinTriSum n (fun i => x i + d i) + intGridSqNorm n d := by
  unfold rankinTriSum intGridSqNorm
  rw [← finIntSum_add, ← finIntSum_mul_left, ← finIntSum_add]
  have hpt : ∀ i : Fin n,
      triG4Int (x i + 2 * d i) + triG4Int (x i) =
      2 * triG4Int (x i + d i) + d i * d i := by
    intro i
    have h0 := two_mul_triG4Int (x i)
    have h1 := two_mul_triG4Int (x i + d i)
    have h2 := two_mul_triG4Int (x i + 2 * d i)
    have hid : 2 * (triG4Int (x i + 2 * d i) + triG4Int (x i)) =
               2 * (2 * triG4Int (x i + d i) + d i * d i) := by grind
    omega
  rw [funext hpt]

theorem rankinTriSum_second_diff_step2 (n : Nat) (x d : Fin n → Int) :
    rankinTriSum n (fun i => x i + 4 * d i) + rankinTriSum n x =
    2 * rankinTriSum n (fun i => x i + 2 * d i) + 4 * intGridSqNorm n d := by
  unfold rankinTriSum intGridSqNorm
  rw [← finIntSum_add, ← finIntSum_mul_left, ← finIntSum_mul_left, ← finIntSum_add]
  have hpt : ∀ i : Fin n,
      triG4Int (x i + 4 * d i) + triG4Int (x i) =
      2 * triG4Int (x i + 2 * d i) + 4 * (d i * d i) := by
    intro i
    have h0 := two_mul_triG4Int (x i)
    have h2 := two_mul_triG4Int (x i + 2 * d i)
    have h4 := two_mul_triG4Int (x i + 4 * d i)
    have hid : 2 * (triG4Int (x i + 4 * d i) + triG4Int (x i)) =
               2 * (2 * triG4Int (x i + 2 * d i) + 4 * (d i * d i)) := by grind
    omega
  rw [funext hpt]

/-- Sharp all-dimension generalization of Theorem 4B: in EVERY dimension `n`, ANY 3-consecutive-shell
    union `{y ∈ Z^n : R <= rankinTriSum n y <= R + 2}` (and hence in particular the 2-shell union
    `{R, R + 1}`) contains NO nontrivial 5-AP! -/
theorem rankin_three_shell_all_dim_5ap_free (n : Nat) (R : Int) (x d : Fin n → Int)
    (hnz : ∃ i : Fin n, d i ≠ 0)
    (h5ap : ∀ j : Nat, j < 5 →
      R ≤ rankinTriSum n (fun i => x i + (j : Int) * d i) ∧
      rankinTriSum n (fun i => x i + (j : Int) * d i) ≤ R + 2) :
    False := by
  have hDpos : 0 < intGridSqNorm n d := by
    match hnz with
    | ⟨i0, hi0⟩ =>
      exact finIntSum_pos_of_exists n (fun i => d i * d i)
        (fun i => int_sq_nonneg_aux (d i)) ⟨i0, int_sq_pos_of_ne_zero (d i0) hi0⟩
  have h0 := h5ap 0 (by omega)
  have h1 := h5ap 1 (by omega)
  have h2 := h5ap 2 (by omega)
  have h4 := h5ap 4 (by omega)
  have h0_eq : (fun i => x i + ((0 : Nat) : Int) * d i) = x := by
    funext i
    simp
  have h1_eq : (fun i => x i + ((1 : Nat) : Int) * d i) = (fun i => x i + d i) := by
    funext i
    simp
  have h2_eq : (fun i => x i + ((2 : Nat) : Int) * d i) = (fun i => x i + 2 * d i) := by
    funext i
    rfl
  have h4_eq : (fun i => x i + ((4 : Nat) : Int) * d i) = (fun i => x i + 4 * d i) := by
    funext i
    rfl
  rw [h0_eq] at h0
  rw [h1_eq] at h1
  rw [h2_eq] at h2
  rw [h4_eq] at h4
  have hstep2 := rankinTriSum_second_diff_step2 n x d
  have hstep1 := rankinTriSum_second_diff_step1 n x d
  -- From hstep2: q0 + q4 = 2*q2 + 4*D with q0, q4 <= R+2, q2 >= R, D >= 1 forces D = 1, q0 = q4 = R+2, q2 = R;
  -- then hstep1 gives (R+2) + R = 2*q1 + 1, impossible mod 2!
  omega

/-- All-dimension 2-shell corollary directly generalizing Theorem 4B to every `n : Nat` and `R : Int`. -/
theorem rankin_two_shell_all_dim_5ap_free (n : Nat) (R : Int) (x d : Fin n → Int)
    (hnz : ∃ i : Fin n, d i ≠ 0)
    (h5ap : ∀ j : Nat, j < 5 →
      rankinTriSum n (fun i => x i + (j : Int) * d i) = R ∨
      rankinTriSum n (fun i => x i + (j : Int) * d i) = R + 1) :
    False := by
  apply rankin_three_shell_all_dim_5ap_free n R x d hnz
  intro j hj
  cases h5ap j hj with
  | inl h => omega
  | inr h => omega

/-- All-dimension 3-AP / 4-AP witness in the 2-shell union `{0, 1}` AND 4-shell 5-AP sharpness witness
    for EVERY `n >= 1` (`x_j = (j, 1, ..., 1)` has `rankinTriSum = 1, 0, 0, 1, 3` for `j = 0..4`). -/
theorem rankin_all_dim_admits_3ap_4ap_and_4shell_sharp (n : Nat) (hn : 1 <= n) :
    let base : Fin n → Int := fun i => if i.val = 0 then 0 else 1
    let step : Fin n → Int := fun i => if i.val = 0 then 1 else 0
    (∃ i : Fin n, step i ≠ 0) ∧
    rankinTriSum n (fun i => base i + 0 * step i) = 1 ∧
    rankinTriSum n (fun i => base i + 1 * step i) = 0 ∧
    rankinTriSum n (fun i => base i + 2 * step i) = 0 ∧
    rankinTriSum n (fun i => base i + 3 * step i) = 1 ∧
    rankinTriSum n (fun i => base i + 4 * step i) = 3 := by
  have heval : ∀ (m : Nat) (hm : 1 <= m) (c : Int),
      rankinTriSum m (fun i => if i.val = 0 then c else 1) = triG4Int c := by
    intro m hm c
    unfold rankinTriSum
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [finIntSum]
      | succ r =>
        have hih := ih (by omega)
        change finIntSum (r + 1) (fun i => triG4Int (if i.val = 0 then c else 1)) +
               triG4Int (if r + 1 = 0 then c else 1) = triG4Int c
        have hlast : (if r + 1 = 0 then c else (1 : Int)) = 1 := by simp
        rw [hih, hlast]
        have ht1 : triG4Int 1 = 0 := by decide
        omega
  refine ⟨⟨⟨0, hn⟩, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : (fun i : Fin n => (if i.val = 0 then (0 : Int) else 1) + 0 * (if i.val = 0 then 1 else 0)) =
              (fun i : Fin n => if i.val = 0 then (0 : Int) else 1) := by
      funext i; by_cases h : i.val = 0 <;> simp [h]
    rw [hf, heval n hn 0]; decide
  · have hf : (fun i : Fin n => (if i.val = 0 then (0 : Int) else 1) + 1 * (if i.val = 0 then 1 else 0)) =
              (fun i : Fin n => if i.val = 0 then (1 : Int) else 1) := by
      funext i; by_cases h : i.val = 0 <;> simp [h]
    rw [hf, heval n hn 1]; decide
  · have hf : (fun i : Fin n => (if i.val = 0 then (0 : Int) else 1) + 2 * (if i.val = 0 then 1 else 0)) =
              (fun i : Fin n => if i.val = 0 then (2 : Int) else 1) := by
      funext i; by_cases h : i.val = 0 <;> simp [h]
    rw [hf, heval n hn 2]; decide
  · have hf : (fun i : Fin n => (if i.val = 0 then (0 : Int) else 1) + 3 * (if i.val = 0 then 1 else 0)) =
              (fun i : Fin n => if i.val = 0 then (3 : Int) else 1) := by
      funext i; by_cases h : i.val = 0 <;> simp [h]
    rw [hf, heval n hn 3]; decide
  · have hf : (fun i : Fin n => (if i.val = 0 then (0 : Int) else 1) + 4 * (if i.val = 0 then 1 else 0)) =
              (fun i : Fin n => if i.val = 0 then (4 : Int) else 1) := by
      funext i; by_cases h : i.val = 0 <;> simp [h]
    rw [hf, heval n hn 4]; decide

end Erdos142.M04GoogleAuditAnisotropicConvex
