set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M107 — Single-Quadratic Barrier and Collective Quadratic-Subspace Parseval Identity on `F_5^n`

- **Original atlas filename:** `M03_SingleQuadBarrier_CollectiveSpectrumCore.lean`
- **Namespace:** `Erdos142.M03SingleQuadBarrierCollective`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to syntax and tactic/elaboration errors (`natFinSum_swap` and
`intFinSum_swap` zero-case rewrites, semicolon scoping inside `by omega` in
`natFinSum_base5_split` and `intFinSum_indicator`, unfolded-match mismatch in
`f5Add_assoc`, `f5Add_neg_self`, `natFinSum_f5_translate`, and `f5_ker_product_le_sub`,
missing `generalizing g` on the negation-involution induction, `ite` motive rewriting
in `f5_ker_product_le_sub`, semicolon-separated fields in `structure Cyc5`, and
Mathlib-only `push_cast` calls). No mathematical defects were found in any of the
68 original theorem statements. All 68 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by three
supplementary theorems: the end-to-end single-quadratic superposition barrier
combining Theorems 1–4 (`m03_single_quad_barrier_superposition_end_to_end`), the
nonzero-frequency split of the collective Parseval identity
(`m03_collective_quad_subspace_parseval_nonzero`), and a concrete `F_5^2`
(`k = 2, m = 1`) joint non-vacuity witness (`nonvacuity_m03_single_quad_barrier`)
certifying all hypotheses of Theorems 2–4 and the end-to-end barrier.

**Exact formal boundary:** This module machine-checks (1) base-5 arithmetic and
translation invariance on `F_5^n`, together with the exact subgroup kernel-product
inequality `|ker A| * |ker B| <= 5^n * |ker(A - B)|` for arbitrary `F_5^n`-additive
maps `A, B`; (2) exact `Z[ζ_5]` cyclotomic trace/Galois-norm arithmetic, linear
character orthogonality, and the Weyl-differencing quadratic Gauss-sum bound
`gnorm(∑_x ζ_5^{Q(x)}) <= 4 * 5^n * |ker M|`; (3) the all-`k` (`k >= 2`), all-`m`
at-most-one-block kernel separation lemma, the `k`-block superposition ceiling
`gnorm(∑_{j < k} S_j) <= 8 * N^2 + 8 * k^2 * D`, and their end-to-end instantiation
for block quadratic phases on `F_5^{k*m}`; and (4) the exact collective
quadratic-subspace Parseval identity (and its `c ≠ 0` split) over `F_5^{d2}`.
It does not formalize Gowers `U^3` inverse theory, high-rank polynomial-factor
equidistribution, or density-increment arguments for 4-AP-free subsets.
-/

namespace Erdos142.M03SingleQuadBarrierCollective

/-! ### Part 1: Finite Sums over `Nat`/`Int` & `F_5^n` Group / Dot-Product Arithmetic -/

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

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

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

theorem natFinSum_base5_split (f : Nat → Nat) :
    ∀ m, natFinSum f (5 * m) = natFinSum (fun r => natFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [natFinSum]
  | m + 1 => by
    have hs : ∀ k, natFinSum f (5 * m + k) =
        natFinSum f (5 * m) + natFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [natFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, natFinSum_base5_split f m, ← natFinSum_add]
    apply natFinSum_congr 5
    intro r _
    simp [natFinSum]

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
    simp only [intFinSum, intFinSum_const c k, Int.natCast_add, Int.natCast_one]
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

theorem intFinSum_ofNat (f : Nat → Nat) :
    ∀ k, intFinSum (fun i => (f i : Int)) k = (natFinSum f k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [intFinSum, natFinSum, Int.natCast_add]
    rw [intFinSum_ofNat f k]

private theorem intFinSum_succ_shift (g : Nat → Int) :
    ∀ m, intFinSum g (m + 1) = g 0 + intFinSum (fun i => g (i + 1)) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have ih := intFinSum_succ_shift g m
    change intFinSum g (m + 1) + g (m + 1) = g 0 + (intFinSum (fun i => g (i + 1)) m + g (m + 1))
    omega

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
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

private theorem f5Add_succ_eq (n x y : Nat) :
    f5Add (n + 1) x y = (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) := rfl

private theorem f5Neg_succ_eq (n x : Nat) :
    f5Neg (n + 1) x = (5 - x % 5) % 5 + 5 * f5Neg n (x / 5) := rfl

private theorem f5Dot_succ_eq (n x y : Nat) :
    f5Dot (n + 1) x y = ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5 := rfl

private theorem f5Add_mod5 (n x y : Nat) :
    f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
  rw [f5Add_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem f5Add_div5 (n x y : Nat) :
    f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
  rw [f5Add_succ_eq, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]

private theorem f5Neg_mod5 (n x : Nat) :
    f5Neg (n + 1) x % 5 = (5 - x % 5) % 5 := by
  rw [f5Neg_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem f5Neg_div5 (n x : Nat) :
    f5Neg (n + 1) x / 5 = f5Neg n (x / 5) := by
  rw [f5Neg_succ_eq, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]

private theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    rw [f5Neg_succ_eq, Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hm := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    omega

private theorem f5Dot_lt (n x y : Nat) : f5Dot n x y < 5 := by
  cases n with
  | zero => simp [f5Dot]
  | succ q => rw [f5Dot_succ_eq]; exact Nat.mod_lt _ (by omega)

private theorem f5Dot_zero_left : ∀ n y, f5Dot n 0 y = 0
  | 0, _ => rfl
  | n + 1, y => by
    rw [f5Dot_succ_eq]
    simp [f5Dot_zero_left n (y / 5)]

private theorem f5Dot_symm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [f5Dot_succ_eq, f5Dot_succ_eq, Nat.mul_comm (x % 5) (y % 5), f5Dot_symm n (x / 5) (y / 5)]

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    rw [f5Add_succ_eq, Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hm := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    rw [f5Add_succ_eq]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [f5Add_succ_eq, f5Add_succ_eq, Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    rw [f5Add_succ_eq, f5Add_succ_eq n x (f5Add (n + 1) y z),
        f5Add_mod5, f5Add_div5, f5Add_mod5, f5Add_div5,
        f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    rw [f5Add_succ_eq, f5Neg_mod5, f5Neg_div5, f5Add_neg_self n (x / 5)]
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

private theorem f5Neg_neg (n a : Nat) (ha : a < 5 ^ n) : f5Neg n (f5Neg n a) = a := by
  have h1 : f5Add n a (f5Neg n a) = 0 := f5Add_neg_self n a
  have h2 : f5Add n (f5Add n a (f5Neg n a)) (f5Neg n (f5Neg n a)) = f5Neg n (f5Neg n a) := by
    rw [h1, f5Add_comm, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n a ha] at h2
  exact h2.symm

private theorem f5Neg_add (n a b : Nat) :
    f5Neg n (f5Add n a b) = f5Add n (f5Neg n a) (f5Neg n b) := by
  have h1 : f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b)) = 0 := by
    rw [f5Add_assoc, ← f5Add_assoc n b (f5Neg n a), f5Add_comm n b (f5Neg n a),
        f5Add_assoc n (f5Neg n a) b (f5Neg n b), f5Add_neg_self,
        f5Add_zero_right n _ (f5Neg_lt n _), f5Add_neg_self]
  have h2 : f5Add n (f5Neg n (f5Add n a b))
      (f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b))) = f5Neg n (f5Add n a b) := by
    rw [h1, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n _), f5Add_neg_self, f5Add_comm,
      f5Add_zero_right n _ (f5Add_lt n _ _)] at h2
  exact h2.symm

private theorem f5Dot_sub :
    ∀ n x y z, (f5Dot n z x + (5 - f5Dot n z y % 5)) % 5 = f5Dot n (f5Sub n x y) z
  | 0, _, _, _ => by simp [f5Dot]
  | n + 1, x, y, z => by
    unfold f5Sub
    rw [f5Dot_succ_eq, f5Dot_succ_eq, f5Dot_succ_eq,
        f5Add_mod5, f5Add_div5, f5Neg_mod5, f5Neg_div5]
    have hih := f5Dot_sub n (x / 5) (y / 5) (z / 5)
    unfold f5Sub at hih
    rw [← hih]
    have h1 : f5Dot n (z / 5) (x / 5) < 5 := f5Dot_lt n (z / 5) (x / 5)
    have h2 : f5Dot n (z / 5) (y / 5) < 5 := f5Dot_lt n (z / 5) (y / 5)
    have hz := Nat.mod_lt z (by omega : 0 < 5)
    have hx := Nat.mod_lt x (by omega : 0 < 5)
    have hy := Nat.mod_lt y (by omega : 0 < 5)
    have hmod5 : ∀ a0 b0 c0 d0 e0 : Nat, a0 < 5 → b0 < 5 → c0 < 5 → d0 < 5 → e0 < 5 →
        ((c0 * a0 + d0) % 5 + (5 - (c0 * b0 + e0) % 5 % 5)) % 5 =
        ((a0 + (5 - b0) % 5) % 5 * c0 + (d0 + (5 - e0 % 5)) % 5) % 5 := by
      intro a0 b0 c0 d0 e0 _ hb0 _ _ he0
      have hA : (a0 + (5 - b0) % 5) % 5 * c0 % 5 = (c0 * a0 + c0 * (5 - b0)) % 5 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm _ c0, Nat.mul_add]
        by_cases hb : b0 = 0
        · subst hb
          simp only [Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
          rw [Nat.mul_comm c0 5, Nat.add_mul_mod_self_left]
        · have hlt : (5 - b0) % 5 = 5 - b0 := Nat.mod_eq_of_lt (by omega)
          rw [hlt]
      have hL : ((c0 * a0 + d0) % 5 + (5 - (c0 * b0 + e0) % 5 % 5) + (c0 * b0 + e0)) % 5 =
          (c0 * a0 + d0) % 5 := by
        have hgen : ∀ A B : Nat, (A % 5 + (5 - B % 5 % 5) + B) % 5 = A % 5 := by
          intro A B; omega
        exact hgen (c0 * a0 + d0) (c0 * b0 + e0)
      have hR : (((a0 + (5 - b0) % 5) % 5 * c0 + (d0 + (5 - e0 % 5)) % 5) + (c0 * b0 + e0)) % 5 =
          (c0 * a0 + d0) % 5 := by
        rw [Nat.add_mod (_ + _), Nat.add_mod ((a0 + (5 - b0) % 5) % 5 * c0), hA,
            Nat.mod_mod (d0 + _), ← Nat.add_mod (c0 * a0 + c0 * (5 - b0)), ← Nat.add_mod]
        have hre : c0 * a0 + c0 * (5 - b0) + (d0 + (5 - e0 % 5)) + (c0 * b0 + e0) =
            (c0 * a0 + d0) + 5 * c0 + 5 := by
          rw [Nat.mod_eq_of_lt he0]
          have hsub : c0 * (5 - b0) + c0 * b0 = c0 * 5 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rw [hre, Nat.add_mod_right, Nat.add_mul_mod_self_left]
      have hcan : ∀ u v w : Nat, (u + w) % 5 = (v + w) % 5 → u % 5 = v % 5 := by
        intro u v w heq; omega
      exact hcan _ _ (c0 * b0 + e0) (by rw [hL, hR])
    exact hmod5 (x % 5) (y % 5) (z % 5) (f5Dot n (z / 5) (x / 5)) (f5Dot n (z / 5) (y / 5))
      hx hy hz h1 h2

theorem natFinSum_f5_translate (f : Nat → Nat) :
    ∀ n a, natFinSum (fun x => f (f5Add n x a)) (5 ^ n) = natFinSum f (5 ^ n)
  | 0, _ => by simp [natFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, natFinSum_base5_split, natFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        natFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        natFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        rw [f5Add_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [natFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact natFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [natFinSum_congr 5 hstep]
    let g : Nat → Nat := fun r => natFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, natFinSum (fun r => g ((r + c.val) % 5)) 5 = natFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [natFinSum]
      | ⟨1, _⟩ => simp [natFinSum]; omega
      | ⟨2, _⟩ => simp [natFinSum]; omega
      | ⟨3, _⟩ => simp [natFinSum]; omega
      | ⟨4, _⟩ => simp [natFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

private theorem natFinSum_f5_neg :
    ∀ n (g : Nat → Nat), natFinSum (fun z => g (f5Neg n z)) (5 ^ n) = natFinSum g (5 ^ n)
  | 0, _ => by simp [natFinSum, f5Neg]
  | q + 1, g => by
    rw [Nat.pow_succ 5 q, Nat.mul_comm, natFinSum_base5_split, natFinSum_base5_split]
    have hst : ∀ r, r < 5 →
        natFinSum (fun t => g (f5Neg (q + 1) (r + 5 * t))) (5 ^ q) =
        natFinSum (fun t => g ((5 - r) % 5 + 5 * t)) (5 ^ q) := by
      intro r hr
      have hre : ∀ t, t < 5 ^ q → f5Neg (q + 1) (r + 5 * t) = (5 - r) % 5 + 5 * f5Neg q t := by
        intro t _
        rw [f5Neg_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [natFinSum_congr (5 ^ q) (fun t ht => by rw [hre t ht])]
      exact natFinSum_f5_neg q (fun u => g ((5 - r) % 5 + 5 * u))
    rw [natFinSum_congr 5 hst]
    simp [natFinSum]
    omega

/-! ### Part 2: THEOREM 1 — EXACT SUBGROUP KERNEL-PRODUCT INEQUALITY (`|ker A| * |ker B| <= 5^n * |ker(A - B)|`) -/

def IsF5Additive (n : Nat) (A : Nat → Nat) : Prop :=
  (∀ x, x < 5 ^ n → A x < 5 ^ n) ∧ A 0 = 0 ∧
  ∀ x y, x < 5 ^ n → y < 5 ^ n → A (f5Add n x y) = f5Add n (A x) (A y)

theorem f5Additive_sub {n : Nat} {A : Nat → Nat} (hA : IsF5Additive n A) (x y : Nat)
    (hx : x < 5 ^ n) (hy : y < 5 ^ n) : A (f5Sub n x y) = f5Sub n (A x) (A y) := by
  have h1 := hA.2.2 (f5Sub n x y) y (f5Add_lt n x (f5Neg n y)) hy
  rw [f5Sub_add_cancel n x y hx] at h1
  have h2 : f5Sub n (A x) (A y) = f5Sub n (f5Add n (A (f5Sub n x y)) (A y)) (A y) := by rw [h1]
  rw [f5Add_sub_cancel n (A (f5Sub n x y)) (A y) (hA.1 _ (f5Add_lt n x (f5Neg n y)))] at h2
  exact h2.symm

def kerCard (n : Nat) (A : Nat → Nat) : Nat :=
  natFinSum (fun x => if A x = 0 then 1 else 0) (5 ^ n)

private theorem kerCard_le_pow (n : Nat) (A : Nat → Nat) : kerCard n A <= 5 ^ n := by
  unfold kerCard
  have hm := @natFinSum_mono (fun x => if A x = 0 then 1 else 0) (fun _ => 1) (5 ^ n)
    (fun x _ => by split <;> omega)
  rw [natFinSum_const, Nat.mul_one] at hm
  exact hm

private theorem isF5Additive_sub {n : Nat} {A B : Nat → Nat}
    (hA : IsF5Additive n A) (hB : IsF5Additive n B) :
    IsF5Additive n (fun x => f5Sub n (A x) (B x)) := by
  refine ⟨fun x _ => f5Add_lt _ _ _, ?_, fun x y hx hy => ?_⟩
  · dsimp only
    rw [hA.2.1, hB.2.1, f5Sub_self]
  · dsimp only
    rw [hA.2.2 x y hx hy, hB.2.2 x y hx hy]
    unfold f5Sub
    rw [f5Neg_add, f5Add_assoc, ← f5Add_assoc n (A y),
        f5Add_comm n (A y) (f5Neg n (B x)),
        f5Add_assoc n (f5Neg n (B x)), ← f5Add_assoc]

/-- **MAIN THEOREM 1 (EXACT SUBGROUP KERNEL-PRODUCT INEQUALITY — PURE ZERO-MATRIX RANK SUBADDITIVITY!)**:
    For EVERY `n : Nat` and ANY two `F_5^n`-additive maps `A, B`:
      `kerCard n A * kerCard n B <= 5^n * kerCard n (fun x => f5Sub n (A x) (B x))`. -/
theorem f5_ker_product_le_sub (n : Nat) (A B : Nat → Nat) (hA : IsF5Additive n A) (hB : IsF5Additive n B) :
    kerCard n A * kerCard n B <= 5 ^ n * kerCard n (fun x => f5Sub n (A x) (B x)) := by
  let P : Nat → Nat := fun z => natFinSum (fun x => if A x = 0 ∧ B (f5Sub n x z) = 0 then 1 else 0) (5 ^ n)
  have hsumP : natFinSum P (5 ^ n) = kerCard n A * kerCard n B := by
    unfold P
    rw [natFinSum_swap]
    have hx : ∀ x, x < 5 ^ n →
        natFinSum (fun z => if A x = 0 ∧ B (f5Sub n x z) = 0 then 1 else 0) (5 ^ n) =
        (if A x = 0 then 1 else 0) * kerCard n B := by
      intro x _
      by_cases hAx : A x = 0
      · simp only [hAx, true_and, ite_true, Nat.one_mul]
        unfold f5Sub
        rw [natFinSum_congr (5 ^ n) (fun z _ => by rw [f5Add_comm n x (f5Neg n z)])]
        rw [natFinSum_f5_neg n (fun y => if B (f5Add n y x) = 0 then 1 else 0)]
        exact natFinSum_f5_translate (fun y => if B y = 0 then 1 else 0) n x
      · simp only [hAx, false_and, ite_false, Nat.zero_mul]
        exact natFinSum_zero (5 ^ n)
    rw [natFinSum_congr (5 ^ n) hx]
    unfold kerCard
    have hmr : ∀ (f : Nat → Nat) c k, natFinSum (fun i => f i * c) k = natFinSum f k * c := by
      intro f c k
      induction k with
      | zero => simp [natFinSum]
      | succ q ih => simp only [natFinSum, ih, Nat.add_mul]
    rw [hmr]
  have hfiber : ∀ z, z < 5 ^ n → P z <= kerCard n (fun u => f5Sub n (A u) (B u)) := by
    intro z _
    by_cases hex : ∃ x0, x0 < 5 ^ n ∧ A x0 = 0 ∧ B (f5Sub n x0 z) = 0
    · match hex with
      | ⟨x0, hx0, hAx0, hBx0⟩ =>
        unfold P
        rw [← natFinSum_f5_translate
            (fun x => if A x = 0 ∧ B (f5Sub n x z) = 0 then 1 else 0) n x0]
        apply natFinSum_mono (5 ^ n)
        intro u hu
        by_cases hcond : A (f5Add n u x0) = 0 ∧ B (f5Sub n (f5Add n u x0) z) = 0
        · have hAu : A u = 0 := by
            have h1 := hA.2.2 u x0 hu hx0
            rw [hAx0, f5Add_zero_right n (A u) (hA.1 u hu)] at h1
            rw [← h1]
            exact hcond.1
          have hBu : B u = 0 := by
            have hre : f5Sub n (f5Add n u x0) z = f5Add n u (f5Sub n x0 z) := by
              unfold f5Sub
              rw [f5Add_assoc]
            rw [hre] at hcond
            have h1 := hB.2.2 u (f5Sub n x0 z) hu (f5Add_lt n x0 (f5Neg n z))
            rw [hBx0, f5Add_zero_right n (B u) (hB.1 u hu)] at h1
            rw [← h1]
            exact hcond.2
          simp [hcond, hAu, hBu, f5Sub_self]
        · simp [hcond]
    · unfold P
      have h0 : ∀ x, x < 5 ^ n → (if A x = 0 ∧ B (f5Sub n x z) = 0 then 1 else 0) = 0 := by
        intro x hx
        by_cases h : A x = 0 ∧ B (f5Sub n x z) = 0
        · exact absurd ⟨x, hx, h.1, h.2⟩ hex
        · simp [h]
      rw [natFinSum_congr (5 ^ n) h0, natFinSum_zero]
      exact Nat.zero_le _
  rw [← hsumP]
  have hm := natFinSum_mono (5 ^ n) hfiber
  rw [natFinSum_const] at hm
  exact hm

/-! ### Part 3: Exact `Z[ζ_5]` Ring, Linear Orthogonality & THEOREM 2 (Weyl-Differencing Gauss Bound) -/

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

def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c4 + a.c4 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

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

theorem cAdd_comm (a b : Cyc5) : cAdd a b = cAdd b a := by
  cases a; cases b; simp [cAdd]; omega

theorem cAdd_assoc (a b c : Cyc5) : cAdd (cAdd a b) c = cAdd a (cAdd b c) := by
  cases a; cases b; cases c; simp [cAdd]; omega

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by
  cases a; simp [cAdd, cZero]

theorem cAdd_zero_right (a : Cyc5) : cAdd a cZero = a := by
  cases a; simp [cAdd, cZero]

theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by
  cases a; cases b; simp [cTrace, cAdd]; omega

theorem cTrace_zero : cTrace cZero = 0 := rfl

theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by
  cases a; simp [cTrace, cScale]; grind

theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  cases a; cases b; simp [cConj, cAdd]

theorem cConj_zero : cConj cZero = cZero := rfl

theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by
  cases a; cases b; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a; cases b; cases c; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by
  cases a; simp [cConj, cScale]

theorem gnorm_nonneg (a : Cyc5) : 0 <= gnorm a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    have hid : gnorm ⟨a0, a1, a2, a3, a4⟩ =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) + (a0 - a4) * (a0 - a4) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) := by
      simp [gnorm, cTrace, cMul, cConj]; grind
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

/-- 2-Term Parallelogram Inequality in `Z[ζ_5]`: `gnorm (a + b) <= 2 * gnorm a + 2 * gnorm b`. -/
theorem gnorm_add_le_two (a b : Cyc5) : gnorm (cAdd a b) <= 2 * gnorm a + 2 * gnorm b := by
  have hsub := gnorm_nonneg (cAdd a (cScale (-1) b))
  have hid : gnorm (cAdd a b) + gnorm (cAdd a (cScale (-1) b)) = 2 * gnorm a + 2 * gnorm b := by
    cases a; cases b; simp [gnorm, cTrace, cMul, cConj, cAdd, cScale]; grind
  omega

/-- `k`-Term Cauchy–Schwarz in `Z[ζ_5]`: `gnorm (∑_{i < k} f i) <= k * ∑_{i < k} gnorm (f i)`. -/
theorem gnorm_cycFinSum_le (f : Nat → Cyc5) :
    ∀ k, gnorm (cycFinSum f k) <= (k : Int) * intFinSum (fun i => gnorm (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, gnorm, cTrace, cMul, cConj, cZero]
  | k + 1 => by
    simp only [cycFinSum, intFinSum]
    let S := cycFinSum f k
    let x := f k
    have hnn := gnorm_nonneg (cAdd S (cScale (-(k : Int)) x))
    have hid : gnorm (cAdd S (cScale (-(k : Int)) x)) + (k : Int) * gnorm (cAdd S x) =
               ((k : Int) + 1) * gnorm S + ((k : Int) * ((k : Int) + 1)) * gnorm x := by
      cases S; cases x; simp [gnorm, cTrace, cMul, cConj, cAdd, cScale]; grind
    have ih := gnorm_cycFinSum_le f k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.natCast_zero, Int.zero_add, Int.one_mul, Int.zero_mul] at *
      simp [cycFinSum, intFinSum, cAdd_zero_left]
    · have hkpos : (0 : Int) < (k : Int) := by omega
      have h1 : (k : Int) * gnorm (cAdd S x) <=
          ((k : Int) + 1) * ((k : Int) * intFinSum (fun i => gnorm (f i)) k) +
          ((k : Int) * ((k : Int) + 1)) * gnorm x := by
        have hm := Int.mul_le_mul_of_nonneg_left ih (by omega : (0 : Int) <= (k : Int) + 1)
        grind
      have h2 : (k : Int) * gnorm (cAdd S x) <=
          (k : Int) * (((k + 1 : Nat) : Int) * (intFinSum (fun i => gnorm (f i)) k + gnorm x)) := by
        simp only [Int.natCast_add, Int.natCast_one]
        grind
      by_cases hle : gnorm (cAdd S x) <=
          ((k + 1 : Nat) : Int) * (intFinSum (fun i => gnorm (f i)) k + gnorm x)
      · exact hle
      · exfalso
        have hlt := Int.mul_lt_mul_of_pos_left
          (by omega : ((k + 1 : Nat) : Int) * (intFinSum (fun i => gnorm (f i)) k + gnorm x) <
            gnorm (cAdd S x)) hkpos
        omega

theorem cTrace_zetaPow_le4 (r : Nat) : cTrace (zetaPow r) <= 4 := by
  unfold zetaPow
  cases r % 5 with
  | zero => simp [cTrace]
  | succ r1 =>
    cases r1 with
    | zero => simp [cTrace]
    | succ r2 =>
      cases r2 with
      | zero => simp [cTrace]
      | succ r3 =>
        cases r3 with
        | zero => simp [cTrace]
        | succ _ => simp [cTrace]

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  have hb := Nat.mod_lt b (by omega : 0 < 5)
  rw [Nat.add_mod a b 5]
  match a % 5, b % 5, ha, hb with
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _
  | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 2, 4, _, _
  | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ | 3, 4, _, _
  | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ | 4, 4, _, _ => simp [cMul]
  | _ + 5, _, _, _ => omega
  | _, _ + 5, _, _ => omega

theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  match a % 5, ha with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [cConj]
  | _ + 5, _ => omega

theorem cycFinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycFinSum]
    rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cycFinSum_zero : ∀ k, cycFinSum (fun _ => cZero) k = cZero
  | 0 => rfl
  | k + 1 => by simp [cycFinSum, cycFinSum_zero k, cAdd_zero_left]

theorem cycFinSum_add (f g : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_add f g k]
    cases cycFinSum f k; cases cycFinSum g k; cases f k; cases g k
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

theorem cycFinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, cycFinSum (fun i => cycFinSum (fun j => F i j) k) m =
           cycFinSum (fun j => cycFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [cycFinSum]
    rw [cycFinSum_zero]
  | m + 1, k => by
    simp only [cycFinSum]
    rw [cycFinSum_swap F m k,
        cycFinSum_add (fun j => cycFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) =
        cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero => simp [cycFinSum, cAdd_zero_right]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [cycFinSum]
        rw [ihr, Nat.add_comm r (5 * m), cAdd_assoc]
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem cycFinSum_f5_translate (f : Nat → Cyc5) :
    ∀ n a, cycFinSum (fun x => f (f5Add n x a)) (5 ^ n) = cycFinSum f (5 ^ n)
  | 0, _ => by simp [cycFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split, cycFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        cycFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        cycFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        rw [f5Add_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [cycFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact cycFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [cycFinSum_congr 5 hstep]
    let g : Nat → Cyc5 := fun r => cycFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, cycFinSum (fun r => g ((r + c.val) % 5)) 5 = cycFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [cycFinSum]
      | ⟨1, _⟩ =>
        cases g 0; cases g 1; cases g 2; cases g 3; cases g 4
        simp [cycFinSum, cAdd, cZero]; omega
      | ⟨2, _⟩ =>
        cases g 0; cases g 1; cases g 2; cases g 3; cases g 4
        simp [cycFinSum, cAdd, cZero]; omega
      | ⟨3, _⟩ =>
        cases g 0; cases g 1; cases g 2; cases g 3; cases g 4
        simp [cycFinSum, cAdd, cZero]; omega
      | ⟨4, _⟩ =>
        cases g 0; cases g 1; cases g 2; cases g 3; cases g 4
        simp [cycFinSum, cAdd, cZero]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

private theorem cycFinSum_scale_right (g : Nat → Int) (u : Cyc5) :
    ∀ k, cScale (intFinSum g k) u = cycFinSum (fun i => cScale (g i) u) k
  | 0 => by cases u; simp [intFinSum, cycFinSum, cScale, cZero]
  | q + 1 => by
    simp only [intFinSum, cycFinSum]
    rw [← cycFinSum_scale_right g u q]
    cases u
    simp [cScale, cAdd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact `Z[ζ_5]` Linear Character Orthogonality on `F_5^n`:
    `cTrace(cMul u (∑_x ζ_5^{a·x})) = if a = 0 then 5^n * cTrace u else 0`. -/
theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n → cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
           if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by
    simp only [Nat.pow_zero] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [cycFinSum, f5Dot, zetaPow, cAdd_zero_left]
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
      rw [f5Dot_succ_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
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
      simp only [Int.natCast_mul]
      grind
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-- **MAIN THEOREM 2 (EXACT WEYL-DIFFERENCING GAUSS BOUND IN `Z[ζ_5]`)**:
    For EVERY `n : Nat`, EVERY quadratic phase `Q` on `F_5^n` whose discrete derivative is bilinear
    (`Q (x + h) ≡ Q(x) + Q(h) + ⟨M h, x⟩ (mod 5)` with `M h < 5^n`),
      `gnorm (∑_{x < 5^n} ζ_5^{Q(x)}) <= 4 * 5^n * kerCard n M`. -/
theorem f5_quad_gauss_sum_le_kerSize (n : Nat) (Q M : Nat → Nat)
    (hM_lt : ∀ h, h < 5 ^ n → M h < 5 ^ n)
    (hderiv : ∀ x h, x < 5 ^ n → h < 5 ^ n → Q (f5Add n x h) % 5 = (Q x + Q h + f5Dot n (M h) x) % 5) :
    gnorm (cycFinSum (fun x => zetaPow (Q x)) (5 ^ n)) <= 4 * ((5 ^ n : Nat) : Int) * (kerCard n M : Int) := by
  let S := cycFinSum (fun x => zetaPow (Q x)) (5 ^ n)
  have hprod : cMul S (cConj S) =
      cycFinSum (fun h => cMul (zetaPow (Q h)) (cycFinSum (fun x => zetaPow (f5Dot n (M h) x)) (5 ^ n))) (5 ^ n) := by
    unfold S
    rw [cycFinSum_conj, ← cycFinSum_mul_left]
    have hstep : ∀ x, x < 5 ^ n →
        cMul (cycFinSum (fun y => zetaPow (Q y)) (5 ^ n)) (cConj (zetaPow (Q x))) =
        cycFinSum (fun h => cMul (zetaPow (Q h)) (zetaPow (f5Dot n (M h) x))) (5 ^ n) := by
      intro x hx
      rw [← cycFinSum_f5_translate (fun y => zetaPow (Q y)) n x, ← cycFinSum_mul_right]
      apply cycFinSum_congr (5 ^ n)
      intro h hh
      rw [f5Add_comm n h x, cConj_zetaPow, zetaPow_mul, zetaPow_mul]
      unfold zetaPow
      rw [Nat.add_mod, hderiv x h hx hh, ← Nat.add_mod]
      have hcancel : (Q x + Q h + f5Dot n (M h) x + (5 - Q x % 5)) % 5 =
          (Q h + f5Dot n (M h) x) % 5 := by omega
      rw [hcancel]
    rw [cycFinSum_congr (5 ^ n) hstep, cycFinSum_swap]
    apply cycFinSum_congr (5 ^ n)
    intro h _
    rw [cycFinSum_mul_left]
  unfold gnorm
  rw [hprod, cycFinSum_trace]
  have htr : ∀ h, h < 5 ^ n →
      cTrace (cMul (zetaPow (Q h)) (cycFinSum (fun x => zetaPow (f5Dot n (M h) x)) (5 ^ n))) <=
      (4 * ((5 ^ n : Nat) : Int)) * ((if M h = 0 then 1 else 0 : Nat) : Int) := by
    intro h hh
    rw [f5_char_orthog_trace (zetaPow (Q h)) n (M h) (hM_lt h hh)]
    by_cases h0 : M h = 0
    · simp only [h0, ite_true, Int.natCast_one, Int.mul_one]
      have hle4 := cTrace_zetaPow_le4 (Q h)
      have hm := Int.mul_le_mul_of_nonneg_left hle4 (Int.natCast_nonneg (5 ^ n))
      grind
    · simp [h0]
  have hm := intFinSum_mono (5 ^ n) htr
  rw [intFinSum_mul_left, intFinSum_ofNat] at hm
  exact hm

/-! ### Part 4: THEOREMS 3 & 4 — ALL-`k`, ALL-`m` SINGLE-QUADRATIC BARRIER & SUPERPOSITION CEILING -/

/-- **MAIN THEOREM 3 (EXACT ALL-`k`, ALL-`m` SINGLE-QUADRATIC CORRELATION BARRIER ON `F_5^{k*m}`)**:
    For ANY `k` (`2 <= k`) block quadratic forms `Q_0, ..., Q_{k-1}` on `F_5^{k*m}` with additive
    derivative maps `E_j` satisfying `kerCard (k*m) (E_i - E_j) <= 5^{(k-2)*m}` for all `i ≠ j`,
    and ANY single quadratic `P` with additive derivative map `M`:
    there is AT MOST ONE index `j0 < k` with `5^{(k-1)*m} < kerCard (k*m) (E_{j0} - M)`. -/
theorem m03_single_quad_barrier_at_most_one_block (k m : Nat) (hk : 2 <= k)
    (Q E : Nat → Nat → Nat) (P M : Nat → Nat)
    (hE_add : ∀ j, j < k → IsF5Additive (k * m) (E j)) (hM_add : IsF5Additive (k * m) M)
    (hsep : ∀ i j, i < k → j < k → i ≠ j →
      kerCard (k * m) (fun x => f5Sub (k * m) (E i x) (E j x)) <= 5 ^ ((k - 2) * m)) :
    ∀ i j, i < k → j < k → i ≠ j →
      kerCard (k * m) (fun x => f5Sub (k * m) (E i x) (M x)) <= 5 ^ ((k - 1) * m) ∨
      kerCard (k * m) (fun x => f5Sub (k * m) (E j x) (M x)) <= 5 ^ ((k - 1) * m) := by
  let _ := Q
  let _ := P
  intro i j hi hj hne
  let Di : Nat → Nat := fun x => f5Sub (k * m) (E i x) (M x)
  let Dj : Nat → Nat := fun x => f5Sub (k * m) (E j x) (M x)
  have hDi_add : IsF5Additive (k * m) Di := isF5Additive_sub (hE_add i hi) hM_add
  have hDj_add : IsF5Additive (k * m) Dj := isF5Additive_sub (hE_add j hj) hM_add
  have hprod := f5_ker_product_le_sub (k * m) Di Dj hDi_add hDj_add
  have hdiff_eq : ∀ x, x < 5 ^ (k * m) → f5Sub (k * m) (Di x) (Dj x) = f5Sub (k * m) (E i x) (E j x) := by
    intro x hx
    unfold Di Dj f5Sub
    rw [f5Neg_add, f5Neg_neg (k * m) (M x) (hM_add.1 x hx),
        f5Add_assoc, ← f5Add_assoc (k * m) (f5Neg (k * m) (M x)),
        f5Add_comm (k * m) (f5Neg (k * m) (M x)) (f5Neg (k * m) (E j x)),
        f5Add_assoc (k * m) (f5Neg (k * m) (E j x)),
        f5Add_comm (k * m) (f5Neg (k * m) (M x)) (M x), f5Add_neg_self,
        f5Add_zero_right (k * m) _ (f5Neg_lt (k * m) _)]
  have hker_eq : kerCard (k * m) (fun x => f5Sub (k * m) (Di x) (Dj x)) =
      kerCard (k * m) (fun x => f5Sub (k * m) (E i x) (E j x)) := by
    unfold kerCard
    apply natFinSum_congr (5 ^ (k * m))
    intro x hx
    simp only [hdiff_eq x hx]
  rw [hker_eq] at hprod
  have hsep_ij := hsep i j hi hj hne
  have hbound : kerCard (k * m) Di * kerCard (k * m) Dj <=
      5 ^ ((k - 1) * m) * 5 ^ ((k - 1) * m) := by
    have h1 := Nat.le_trans hprod (Nat.mul_le_mul_left (5 ^ (k * m)) hsep_ij)
    rw [← Nat.pow_add] at h1 ⊢
    have hexp : k * m + (k - 2) * m = (k - 1) * m + (k - 1) * m := by
      have hk2 : k = (k - 2) + 2 := by omega
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      grind
    rw [hexp] at h1
    exact h1
  by_cases h1 : kerCard (k * m) Di <= 5 ^ ((k - 1) * m)
  · exact Or.inl h1
  · right
    by_cases h2 : kerCard (k * m) Dj <= 5 ^ ((k - 1) * m)
    · exact h2
    · exfalso
      have hlt := Nat.mul_lt_mul_of_lt_of_lt
        (by omega : 5 ^ ((k - 1) * m) < kerCard (k * m) Di)
        (by omega : 5 ^ ((k - 1) * m) < kerCard (k * m) Dj)
      omega

/-- **MAIN THEOREM 4 (EXACT SINGLE-QUADRATIC CORRELATION CEILING ON `k`-BLOCK SUPERPOSITION)**:
    If AT MOST ONE block `j0 < k` has `gnorm(S_{j0}) <= 4 * N2`, and EVERY OTHER block `j ≠ j0`
    satisfies `gnorm(S_j) <= 4 * D`, then the total superposition `∑_{j < k} S_j` satisfies:
      `gnorm (∑_{j < k} S_j) <= 8 * N2 + 8 * k^2 * D`. -/
theorem m03_single_quad_superposition_ceiling (k : Nat) (N2 D : Int) (hN2 : 0 <= N2) (hD : 0 <= D)
    (S : Nat → Cyc5)
    (hmax : ∀ j, j < k → gnorm (S j) <= 4 * N2)
    (h1bad : ∀ i j, i < k → j < k → i ≠ j → gnorm (S i) <= 4 * D ∨ gnorm (S j) <= 4 * D) :
    gnorm (cycFinSum S k) <= 8 * N2 + 8 * ((k : Int) * (k : Int)) * D := by
  by_cases hex : ∃ j0, j0 < k ∧ 4 * D < gnorm (S j0)
  · match hex with
    | ⟨j0, hj0, hgt0⟩ =>
      let S' : Nat → Cyc5 := fun j => if j = j0 then cZero else S j
      have hdecomp : cycFinSum S k = cAdd (S j0) (cycFinSum S' k) := by
        have hstep : ∀ m, m <= k →
            cycFinSum S m = if j0 < m then cAdd (S j0) (cycFinSum S' m) else cycFinSum S' m := by
          intro m
          induction m with
          | zero => intro _; simp [cycFinSum]
          | succ q ih =>
            intro hq
            simp only [cycFinSum]
            rw [ih (by omega)]
            by_cases heq : q = j0
            · subst heq
              have hnlt : ¬(q < q) := by omega
              simp only [hnlt, ite_false, Nat.lt_succ_self, ite_true]
              have hS' : S' q = cZero := by simp [S']
              rw [hS', cAdd_zero_right, cAdd_comm]
            · have hS' : S' q = S q := by simp [S', heq]
              rw [hS']
              by_cases hlt : j0 < q
              · have hlt2 : j0 < q + 1 := by omega
                simp only [hlt, hlt2, ite_true]
                rw [cAdd_assoc]
              · have hlt2 : ¬(j0 < q + 1) := by omega
                simp only [hlt, hlt2, ite_false]
        have hk' := hstep k (Nat.le_refl k)
        simp only [hj0, ite_true] at hk'
        exact hk'
      rw [hdecomp]
      have hpar := gnorm_add_le_two (S j0) (cycFinSum S' k)
      have hcs := gnorm_cycFinSum_le S' k
      have hS'_le : ∀ j, j < k → gnorm (S' j) <= 4 * D := by
        intro j hj
        unfold S'
        by_cases he : j = j0
        · subst he
          simp [gnorm, cTrace, cMul, cConj, cZero]
          omega
        · simp only [he, ite_false]
          cases h1bad j0 j hj0 hj (Ne.symm he) with
          | inl h => omega
          | inr h => exact h
      have hsum_le : intFinSum (fun j => gnorm (S' j)) k <= (k : Int) * (4 * D) := by
        have hm := intFinSum_mono k hS'_le
        rw [intFinSum_const] at hm
        exact hm
      have hcs' : gnorm (cycFinSum S' k) <= ((k : Int) * (k : Int)) * (4 * D) := by
        have hm := Int.mul_le_mul_of_nonneg_left hsum_le (by omega : (0 : Int) <= (k : Int))
        grind
      have h0le := hmax j0 hj0
      grind
  · have hall : ∀ j, j < k → gnorm (S j) <= 4 * D := by
      intro j hj
      by_cases hgt : 4 * D < gnorm (S j)
      · exact absurd ⟨j, hj, hgt⟩ hex
      · omega
    have hcs := gnorm_cycFinSum_le S k
    have hsum_le : intFinSum (fun j => gnorm (S j)) k <= (k : Int) * (4 * D) := by
      have hm := intFinSum_mono k hall
      rw [intFinSum_const] at hm
      exact hm
    have hcs' : gnorm (cycFinSum S k) <= ((k : Int) * (k : Int)) * (4 * D) := by
      have hm := Int.mul_le_mul_of_nonneg_left hsum_le (by omega : (0 : Int) <= (k : Int))
      grind
    have hk2D : 0 <= ((k : Int) * (k : Int)) * D :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hD
    grind

/-- **END-TO-END SINGLE-QUADRATIC BARRIER (COMBINING THEOREMS 1–4)**:
    For ANY `k >= 2`, ANY `m : Nat`, ANY `k` block quadratic phases `Q_0, ..., Q_{k-1}` on `F_5^{k*m}`
    with additive derivative maps `E_j` satisfying `kerCard (k*m) (E_i - E_j) <= 5^{(k-2)*m}` for `i ≠ j`,
    and ANY single quadratic phase `P` with additive derivative map `M`:
      `gnorm (∑_{j < k} ∑_{x < 5^{km}} ζ_5^{Q_j(x)} * conj(ζ_5^{P(x)}))`
      `<= 8 * (5^{km})^2 + 8 * k^2 * 5^{(2k - 1)*m}`. -/
theorem m03_single_quad_barrier_superposition_end_to_end (k m : Nat) (hk : 2 <= k)
    (Q E : Nat → Nat → Nat) (P M : Nat → Nat)
    (hE_add : ∀ j, j < k → IsF5Additive (k * m) (E j)) (hM_add : IsF5Additive (k * m) M)
    (hsep : ∀ i j, i < k → j < k → i ≠ j →
      kerCard (k * m) (fun x => f5Sub (k * m) (E i x) (E j x)) <= 5 ^ ((k - 2) * m))
    (hQ_deriv : ∀ j, j < k → ∀ x h, x < 5 ^ (k * m) → h < 5 ^ (k * m) →
      Q j (f5Add (k * m) x h) % 5 = (Q j x + Q j h + f5Dot (k * m) (E j h) x) % 5)
    (hP_deriv : ∀ x h, x < 5 ^ (k * m) → h < 5 ^ (k * m) →
      P (f5Add (k * m) x h) % 5 = (P x + P h + f5Dot (k * m) (M h) x) % 5) :
    gnorm (cycFinSum (fun j =>
      cycFinSum (fun x => cMul (zetaPow (Q j x)) (cConj (zetaPow (P x)))) (5 ^ (k * m))) k) <=
    8 * (((5 ^ (k * m) : Nat) : Int) * ((5 ^ (k * m) : Nat) : Int)) +
    8 * ((k : Int) * (k : Int)) * ((5 ^ ((2 * k - 1) * m) : Nat) : Int) := by
  let S : Nat → Cyc5 := fun j =>
    cycFinSum (fun x => cMul (zetaPow (Q j x)) (cConj (zetaPow (P x)))) (5 ^ (k * m))
  have hS_gauss : ∀ j, j < k →
      gnorm (S j) <= 4 * ((5 ^ (k * m) : Nat) : Int) *
        (kerCard (k * m) (fun h => f5Sub (k * m) (E j h) (M h)) : Int) := by
    intro j hj
    let R : Nat → Nat := fun x => (Q j x + (5 - P x % 5)) % 5
    have hSeq : S j = cycFinSum (fun x => zetaPow (R x)) (5 ^ (k * m)) := by
      unfold S
      apply cycFinSum_congr (5 ^ (k * m))
      intro x _
      rw [cConj_zetaPow, zetaPow_mul]
      unfold R zetaPow
      rw [Nat.mod_mod]
    rw [hSeq]
    apply f5_quad_gauss_sum_le_kerSize (k * m) R (fun h => f5Sub (k * m) (E j h) (M h))
    · intro h _
      exact f5Add_lt (k * m) _ _
    · intro x h hx hh
      unfold R
      rw [Nat.mod_mod, Nat.add_mod, hQ_deriv j hj x h hx hh, hP_deriv x h hx hh]
      have hds := f5Dot_sub (k * m) (E j h) (M h) x
      rw [f5Dot_symm (k * m) x (E j h), f5Dot_symm (k * m) x (M h)] at hds
      rw [← hds]
      have hltE := f5Dot_lt (k * m) (E j h) x
      have hltM := f5Dot_lt (k * m) (M h) x
      omega
  have hmax : ∀ j, j < k →
      gnorm (S j) <= 4 * (((5 ^ (k * m) : Nat) : Int) * ((5 ^ (k * m) : Nat) : Int)) := by
    intro j hj
    have hg := hS_gauss j hj
    have hkl : (kerCard (k * m) (fun h => f5Sub (k * m) (E j h) (M h)) : Int) <=
        ((5 ^ (k * m) : Nat) : Int) :=
      Int.ofNat_le.mpr (kerCard_le_pow (k * m) _)
    have h4nn : (0 : Int) <= 4 * ((5 ^ (k * m) : Nat) : Int) :=
      Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_left hkl h4nn
    grind
  have h1bad : ∀ i j, i < k → j < k → i ≠ j →
      gnorm (S i) <= 4 * ((5 ^ ((2 * k - 1) * m) : Nat) : Int) ∨
      gnorm (S j) <= 4 * ((5 ^ ((2 * k - 1) * m) : Nat) : Int) := by
    intro i j hi hj hne
    have h4nn : (0 : Int) <= 4 * ((5 ^ (k * m) : Nat) : Int) :=
      Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    have hexp_eq : ((5 ^ (k * m) : Nat) : Int) * ((5 ^ ((k - 1) * m) : Nat) : Int) =
        ((5 ^ ((2 * k - 1) * m) : Nat) : Int) := by
      have hnat : 5 ^ (k * m) * 5 ^ ((k - 1) * m) = 5 ^ ((2 * k - 1) * m) := by
        rw [← Nat.pow_add]
        congr 1
        have hk2 : 2 * k - 1 = k + (k - 1) := by omega
        rw [hk2, Nat.add_mul]
      rw [← Int.natCast_mul, hnat]
    cases m03_single_quad_barrier_at_most_one_block k m hk Q E P M hE_add hM_add hsep i j hi hj hne with
    | inl hki =>
      left
      have hg := hS_gauss i hi
      have hkl : (kerCard (k * m) (fun h => f5Sub (k * m) (E i h) (M h)) : Int) <=
          ((5 ^ ((k - 1) * m) : Nat) : Int) := Int.ofNat_le.mpr hki
      have hm := Int.mul_le_mul_of_nonneg_left hkl h4nn
      grind
    | inr hkj =>
      right
      have hg := hS_gauss j hj
      have hkl : (kerCard (k * m) (fun h => f5Sub (k * m) (E j h) (M h)) : Int) <=
          ((5 ^ ((k - 1) * m) : Nat) : Int) := Int.ofNat_le.mpr hkj
      have hm := Int.mul_le_mul_of_nonneg_left hkl h4nn
      grind
  exact m03_single_quad_superposition_ceiling k
    (((5 ^ (k * m) : Nat) : Int) * ((5 ^ (k * m) : Nat) : Int))
    ((5 ^ ((2 * k - 1) * m) : Nat) : Int)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    (Int.natCast_nonneg _) S hmax h1bad

/-! ### Part 5: THEOREM 5 — EXACT COLLECTIVE QUADRATIC-SUBSPACE PARSEVAL IDENTITY (`5^{d2}` AMPLIFICATION) -/

def atomSum (N : Nat) (Qvec : Nat → Nat) (f : Nat → Int) (t : Nat) : Int :=
  intFinSum (fun x => if Qvec x = t then f x else 0) N

/-- **MAIN THEOREM 5 (EXACT COLLECTIVE QUADRATIC-SUBSPACE PARSEVAL IDENTITY IN `Z[ζ_5]`)**:
    For EVERY `d2 : Nat`, EVERY `N : Nat`, ANY quadratic factor `Qvec : {0..N-1} → F_5^{d2}`,
    and ANY `f : Nat → Int`:
      `∑_{c < 5^{d2}} gnorm(∑_{x < N} f(x) * ζ_5^{⟨c, Qvec(x)⟩}) = 4 * 5^{d2} * ∑_{t < 5^{d2}} (atomSum t)^2`. -/
theorem m03_collective_quad_subspace_parseval_exact (d2 N : Nat) (Qvec : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < N → Qvec x < 5 ^ d2) :
    intFinSum (fun c => gnorm (cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 c (Qvec x)))) N)) (5 ^ d2) =
    4 * ((5 ^ d2 : Nat) : Int) * intFinSum (fun t => atomSum N Qvec f t * atomSum N Qvec f t) (5 ^ d2) := by
  have hgroup : ∀ c, cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 c (Qvec x)))) N =
      cycFinSum (fun t => cScale (atomSum N Qvec f t) (zetaPow (f5Dot d2 c t))) (5 ^ d2) := by
    intro c
    have h1 : cycFinSum (fun t => cScale (atomSum N Qvec f t) (zetaPow (f5Dot d2 c t))) (5 ^ d2) =
        cycFinSum (fun x => cycFinSum (fun t =>
          cScale (if Qvec x = t then f x else 0) (zetaPow (f5Dot d2 c t))) (5 ^ d2)) N := by
      unfold atomSum
      rw [cycFinSum_congr (5 ^ d2) (fun t _ => cycFinSum_scale_right _ _ N), cycFinSum_swap]
    rw [h1]
    apply cycFinSum_congr N
    intro x hx
    have hind : ∀ (g : Nat → Cyc5) t0 M, t0 < M →
        cycFinSum (fun t => if t0 = t then g t else cZero) M = g t0 := by
      intro g t0 M
      induction M with
      | zero => intro h; omega
      | succ q ih =>
        intro hq
        simp only [cycFinSum]
        by_cases he : t0 = q
        · subst he
          have hz : cycFinSum (fun t => if t0 = t then g t else cZero) t0 = cZero := by
            calc cycFinSum (fun t => if t0 = t then g t else cZero) t0
                = cycFinSum (fun _ => cZero) t0 := cycFinSum_congr t0 (fun t ht => by
                    have hne : t0 ≠ t := by omega
                    simp [hne])
              _ = cZero := cycFinSum_zero t0
          rw [hz, cAdd_zero_left]
          simp
        · simp [he, cAdd_zero_right, ih (by omega)]
    have hpt : ∀ t, t < 5 ^ d2 →
        cScale (if Qvec x = t then f x else 0) (zetaPow (f5Dot d2 c t)) =
        if Qvec x = t then cScale (f x) (zetaPow (f5Dot d2 c t)) else cZero := by
      intro t _
      by_cases he : Qvec x = t
      · simp [he]
      · simp [he, cScale, cZero]
    rw [cycFinSum_congr (5 ^ d2) hpt,
        hind (fun t => cScale (f x) (zetaPow (f5Dot d2 c t))) (Qvec x) (5 ^ d2) (hQ_lt x hx)]
  rw [intFinSum_congr (5 ^ d2) (fun c _ => by rw [hgroup c])]
  let a := atomSum N Qvec f
  have hexp : ∀ c, gnorm (cycFinSum (fun t => cScale (a t) (zetaPow (f5Dot d2 c t))) (5 ^ d2)) =
      intFinSum (fun t1 => intFinSum (fun t2 =>
        (a t1 * a t2) * cTrace (zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c))) (5 ^ d2)) (5 ^ d2) := by
    intro c
    unfold gnorm
    rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ d2)
    intro t1 _
    rw [← cycFinSum_mul_left, cycFinSum_trace]
    apply intFinSum_congr (5 ^ d2)
    intro t2 _
    rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale,
        cConj_zetaPow, zetaPow_mul]
    have hre : zetaPow (f5Dot d2 c t1 + (5 - f5Dot d2 c t2 % 5)) =
        zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c) := by
      unfold zetaPow
      rw [f5Dot_sub d2 t1 t2 c, Nat.mod_eq_of_lt (f5Dot_lt d2 (f5Sub d2 t1 t2) c)]
    rw [hre]
    grind
  rw [intFinSum_congr (5 ^ d2) (fun c _ => hexp c)]
  rw [intFinSum_swap, ← intFinSum_mul_left]
  apply intFinSum_congr (5 ^ d2)
  intro t1 ht1
  rw [intFinSum_swap]
  have hinner : ∀ t2, t2 < 5 ^ d2 →
      intFinSum (fun c => (a t1 * a t2) * cTrace (zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c))) (5 ^ d2) =
      if t2 = t1 then (4 * ((5 ^ d2 : Nat) : Int)) * (a t2 * a t2) else 0 := by
    intro t2 ht2
    rw [intFinSum_mul_left, ← cycFinSum_trace]
    have hid1 : cTrace (cycFinSum (fun c => zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c)) (5 ^ d2)) =
                cTrace (cMul (zetaPow 0) (cycFinSum (fun c => zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c)) (5 ^ d2))) := by
      congr 1
      cases cycFinSum (fun c => zetaPow (f5Dot d2 (f5Sub d2 t1 t2) c)) (5 ^ d2)
      simp [zetaPow, cMul]
    rw [hid1, f5_char_orthog_trace (zetaPow 0) d2 (f5Sub d2 t1 t2) (f5Add_lt d2 t1 (f5Neg d2 t2))]
    have hsub0 : f5Sub d2 t1 t2 = 0 ↔ t1 = t2 := by
      constructor
      · intro h0
        have hcan := f5Sub_add_cancel d2 t1 t2 ht1
        rw [h0, f5Add_comm, f5Add_zero_right d2 t2 ht2] at hcan
        exact hcan.symm
      · intro he
        subst he
        exact f5Sub_self d2 t1
    have htr0 : cTrace (zetaPow 0) = 4 := rfl
    rw [htr0]
    by_cases he : t2 = t1
    · subst he
      simp only [hsub0.mpr rfl, ite_true]
      grind
    · have hne : f5Sub d2 t1 t2 ≠ 0 := fun h => he (hsub0.mp h).symm
      simp [he, hne]
  rw [intFinSum_congr (5 ^ d2) hinner,
      intFinSum_indicator (fun t2 => (4 * ((5 ^ d2 : Nat) : Int)) * (a t2 * a t2)) t1 (5 ^ d2) ht1]

/-- **NONZERO-FREQUENCY SPLIT OF THE COLLECTIVE PARSEVAL IDENTITY**:
    Separating `c = 0` (`gnorm = 4 * (∑_{x < N} f(x))^2`) from `m03_collective_quad_subspace_parseval_exact`:
      `∑_{0 < c < 5^{d2}} gnorm(∑_{x < N} f(x) * ζ_5^{⟨c, Qvec(x)⟩})`
      `= 4 * (5^{d2} * ∑_{t < 5^{d2}} (atomSum t)^2 - (∑_{x < N} f(x))^2)`. -/
theorem m03_collective_quad_subspace_parseval_nonzero (d2 N : Nat) (Qvec : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < N → Qvec x < 5 ^ d2) :
    intFinSum (fun c =>
      gnorm (cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 (c + 1) (Qvec x)))) N)) (5 ^ d2 - 1) =
    4 * (((5 ^ d2 : Nat) : Int) *
      intFinSum (fun t => atomSum N Qvec f t * atomSum N Qvec f t) (5 ^ d2) -
      intFinSum f N * intFinSum f N) := by
  have hpos : 0 < 5 ^ d2 := Nat.pow_pos (by omega : 0 < 5)
  have hfull := m03_collective_quad_subspace_parseval_exact d2 N Qvec f hQ_lt
  have hsplit : 5 ^ d2 = (5 ^ d2 - 1) + 1 := by omega
  have hshift := intFinSum_succ_shift
    (fun c => gnorm (cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 c (Qvec x)))) N)) (5 ^ d2 - 1)
  rw [← hsplit] at hshift
  have hc0 : gnorm (cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 0 (Qvec x)))) N) =
      4 * (intFinSum f N * intFinSum f N) := by
    have hsum0 : cycFinSum (fun x => cScale (f x) (zetaPow (f5Dot d2 0 (Qvec x)))) N =
        cScale (intFinSum f N) (zetaPow 0) := by
      rw [cycFinSum_scale_right]
      apply cycFinSum_congr N
      intro x _
      rw [f5Dot_zero_left]
    rw [hsum0]
    simp [gnorm, cTrace, cMul, cConj, cScale, zetaPow]
  rw [hc0] at hshift
  grind

/-! ### Part 6: Concrete Joint Non-Vacuity Witness on `F_5^2` (`k = 2, m = 1`) -/

private def witnessQ (j x : Nat) : Nat :=
  if j = 0 then (x % 5) * (x % 5) else ((x / 5) % 5) * ((x / 5) % 5)

private def witnessE (j h : Nat) : Nat :=
  if j = 0 then (2 * (h % 5)) % 5 else 5 * ((2 * ((h / 5) % 5)) % 5)

/-- **JOINT NON-VACUITY WITNESS FOR THE SINGLE-QUADRATIC BARRIER (`k = 2, m = 1` on `F_5^2`)**:
    Exhibits two orthogonal diagonal quadratic forms `Q_0(x_0, x_1) = x_0^2`, `Q_1(x_0, x_1) = x_1^2`
    with additive derivatives `E_0(h_0, h_1) = (2 h_0, 0)`, `E_1(h_0, h_1) = (0, 2 h_1)`, and test
    quadratic `P = Q_0`, `M = E_0` satisfying every hypothesis of `f5_quad_gauss_sum_le_kerSize`,
    `m03_single_quad_barrier_at_most_one_block`, `m03_single_quad_superposition_ceiling`, and
    `m03_single_quad_barrier_superposition_end_to_end` with exact separation `kerCard 2 (E_0 - E_1) = 1 = 5^0`,
    one matched block `kerCard 2 (E_0 - M) = 25 > 5^1`, and one suppressed block `kerCard 2 (E_1 - M) = 1 <= 5^1`. -/
theorem nonvacuity_m03_single_quad_barrier :
    ∃ (k m : Nat) (Q E : Nat → Nat → Nat) (P M : Nat → Nat),
      2 <= k ∧
      (∀ j, j < k → IsF5Additive (k * m) (E j)) ∧
      IsF5Additive (k * m) M ∧
      (∀ i j, i < k → j < k → i ≠ j →
        kerCard (k * m) (fun x => f5Sub (k * m) (E i x) (E j x)) <= 5 ^ ((k - 2) * m)) ∧
      (∀ j, j < k → ∀ x h, x < 5 ^ (k * m) → h < 5 ^ (k * m) →
        Q j (f5Add (k * m) x h) % 5 = (Q j x + Q j h + f5Dot (k * m) (E j h) x) % 5) ∧
      (∀ x h, x < 5 ^ (k * m) → h < 5 ^ (k * m) →
        P (f5Add (k * m) x h) % 5 = (P x + P h + f5Dot (k * m) (M h) x) % 5) ∧
      kerCard (k * m) (fun x => f5Sub (k * m) (E 0 x) (M x)) = 25 ∧
      kerCard (k * m) (fun x => f5Sub (k * m) (E 1 x) (M x)) = 1 := by
  have h2add : ∀ a b : Nat, (2 * ((a + b) % 5)) % 5 = ((2 * a) % 5 + (2 * b) % 5) % 5 := by
    intro a b; omega
  have hE0 : IsF5Additive 2 (witnessE 0) := by
    refine ⟨fun x _ => by simp [witnessE]; omega, by simp [witnessE], fun x y _ _ => ?_⟩
    simp only [witnessE, ite_true]
    rw [f5Add_mod5 1 x y, f5Add_succ_eq 1, f5Add_succ_eq 0]
    have h0x : (2 * (x % 5)) % 5 % 5 = (2 * (x % 5)) % 5 := by omega
    have h0y : (2 * (y % 5)) % 5 % 5 = (2 * (y % 5)) % 5 := by omega
    have hdx : (2 * (x % 5)) % 5 / 5 = 0 := by omega
    have hdy : (2 * (y % 5)) % 5 / 5 = 0 := by omega
    rw [h0x, h0y, hdx, hdy]
    simp only [f5Add, Nat.zero_mod, Nat.add_zero, Nat.mul_zero]
    exact h2add (x % 5) (y % 5)
  have hE1 : IsF5Additive 2 (witnessE 1) := by
    refine ⟨fun x _ => by simp [witnessE]; omega, by simp [witnessE], fun x y _ _ => ?_⟩
    simp only [witnessE, show (1 : Nat) ≠ 0 by omega, ite_false]
    rw [f5Add_div5 1 x y, f5Add_mod5 0 (x / 5) (y / 5), f5Add_succ_eq 1, f5Add_succ_eq 0]
    have hmx : (5 * ((2 * (x / 5 % 5)) % 5)) % 5 = 0 := by omega
    have hmy : (5 * ((2 * (y / 5 % 5)) % 5)) % 5 = 0 := by omega
    have hdx : (5 * ((2 * (x / 5 % 5)) % 5)) / 5 % 5 = (2 * (x / 5 % 5)) % 5 := by omega
    have hdy : (5 * ((2 * (y / 5 % 5)) % 5)) / 5 % 5 = (2 * (y / 5 % 5)) % 5 := by omega
    rw [hmx, hmy, hdx, hdy]
    simp only [f5Add, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
    rw [h2add (x / 5 % 5) (y / 5 % 5)]
  have hsq : ∀ a b : Nat, a < 5 → b < 5 →
      ((a + b) % 5) * ((a + b) % 5) % 5 =
      (a * a + b * b + ((2 * b) % 5 * a + 0) % 5) % 5 := by
    intro a b ha hb
    match a, b, ha, hb with
    | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _
    | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _
    | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 2, 4, _, _
    | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ | 3, 4, _, _
    | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ | 4, 4, _, _ => rfl
    | _ + 5, _, _, _ | _, _ + 5, _, _ => omega
  have hd0 : ∀ x h, x < 25 → h < 25 →
      witnessQ 0 (f5Add 2 x h) % 5 = (witnessQ 0 x + witnessQ 0 h + f5Dot 2 (witnessE 0 h) x) % 5 := by
    intro x h _ _
    simp only [witnessQ, witnessE, ite_true]
    rw [f5Add_mod5 1 x h, f5Dot_succ_eq 1, f5Dot_succ_eq 0]
    have hre2 : (2 * (h % 5)) % 5 % 5 = (2 * (h % 5)) % 5 := by omega
    have hre3 : (2 * (h % 5)) % 5 / 5 = 0 := by omega
    rw [hre2, hre3]
    simp only [f5Dot, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    exact hsq (x % 5) (h % 5) (Nat.mod_lt x (by omega)) (Nat.mod_lt h (by omega))
  have hd1 : ∀ x h, x < 25 → h < 25 →
      witnessQ 1 (f5Add 2 x h) % 5 = (witnessQ 1 x + witnessQ 1 h + f5Dot 2 (witnessE 1 h) x) % 5 := by
    intro x h _ _
    simp only [witnessQ, witnessE, show (1 : Nat) ≠ 0 by omega, ite_false]
    rw [f5Add_div5 1 x h, f5Add_mod5 0 (x / 5) (h / 5), f5Dot_succ_eq 1, f5Dot_succ_eq 0]
    have hre2 : (5 * ((2 * (h / 5 % 5)) % 5)) % 5 = 0 := by omega
    have hre3 : (5 * ((2 * (h / 5 % 5)) % 5)) / 5 % 5 = (2 * (h / 5 % 5)) % 5 := by omega
    rw [hre2, hre3]
    simp only [f5Dot, Nat.zero_mul, Nat.zero_add, Nat.mod_mod]
    exact hsq (x / 5 % 5) (h / 5 % 5) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  refine ⟨2, 1, witnessQ, witnessE, witnessQ 0, witnessE 0, by omega, ?_, hE0, ?_, ?_, hd0, ?_, ?_⟩
  · intro j hj
    match j, hj with
    | 0, _ => exact hE0
    | 1, _ => exact hE1
    | _ + 2, _ => omega
  · have h01 : kerCard 2 (fun x => f5Sub 2 (witnessE 0 x) (witnessE 1 x)) = 1 := by decide
    have h10 : kerCard 2 (fun x => f5Sub 2 (witnessE 1 x) (witnessE 0 x)) = 1 := by decide
    intro i j hi hj hne
    match i, j, hi, hj with
    | 0, 1, _, _ => simp [h01]
    | 1, 0, _, _ => simp [h10]
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne
    | _ + 2, _, _, _ | _, _ + 2, _, _ => omega
  · intro j hj x h hx hh
    match j, hj with
    | 0, _ => exact hd0 x h hx hh
    | 1, _ => exact hd1 x h hx hh
    | _ + 2, _ => omega
  · decide
  · decide

end Erdos142.M03SingleQuadBarrierCollective
