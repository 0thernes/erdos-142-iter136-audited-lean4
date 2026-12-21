set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M061 — Exact `F_3^n` Cap-Set Product Lifts, Edel Admissible-Set Expansion, and the `96^r` Family

- **Original atlas filename:** `F3_CapSet_4a_ProductLiftCore.lean`
- **Namespace:** `Erdos142.F3CapSet4aProductLift`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)`, improves the best-known asymptotic cap-set lower
bound in `F_3^n`, or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to mechanical tactic and kernel-reduction issues: single-line
`have := by omega; ...` semicolon scoping, a looping `simp` on `natFinSum`,
argument-order mismatches after `Nat.pow_succ`, nonlinear products inside `omega`,
global unfolding of `card3`/`suppVec`/`allBlocksValid`, and a brute-force `decide`
over `Fin 64 × Fin 64 × Fin 64` (262,144 triples) exceeding `maxRecDepth`. No
mathematical defects were found in any of the 27 original theorem statements. All 27
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by 7 supplementary fidelity and arithmetic-comparison
theorems (`f3Add_comm`, `f3Add_assoc`, `f3Add_triple_self`,
`f3Add_eq_double_iff_sum_zero`, `edelI64_const_weight_4`,
`op02_edel96_beats_pellegrino20`, and `op02_edel96_sixth_root_bracket`).

**Exact formal boundary:** This module unconditionally formalizes (1) base-3
coordinatewise addition on `F_3^n` and the exact equivalence between collinearity
`x + y + z = 0` and 3-term arithmetic progressions `x + z = 2y`; (2) exact Cartesian
product and recursive tensor-power cap-set preservation and cardinality formulas
(`|A × B| = |A| * |B|`, `|A^r| = |A|^r`); (3) Edel's (2004) admissible-set cap
expansion theorem and exact cardinality formula `∑_{u ∈ I} |B1|^{wt(u)}` for all
`d, k` and every admissible `I ⊆ {0, 1}^k` and nonzero cap `B1 ⊆ F_3^d \ {0}`; and
(4) the explicit weight-4 admissible set `I(6, 4)` of size 6 lifting `F_3 \ {0}` to a
96-cap in `F_3^6` (`96^{1/6} ∈ (2.13982, 2.13983)`, strictly beating Pellegrino's
`20^{1/4}`) together with its infinite tensor-power family of size `96^r` in
`F_3^{6r}` for all `r : Nat`. It does not formalize higher-dimensional caps achieving
larger bases (such as the 112-cap in `F_3^6` or later asymptotic cap-set records) or
any integer `r_3(N)` / `r_k(N)` bound for Erdős Problem #142.
-/

namespace Erdos142.F3CapSet4aProductLift

/-! ### Part 1: Finite Sums & Exact `F_3^n` Vector-Space Arithmetic -/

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

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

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

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)

theorem f3Add_lt : ∀ n x y, f3Add n x y < 3 ^ n
  | 0, _, _ => by simp [f3Add]
  | n + 1, x, y => by
    simp only [f3Add, Nat.pow_succ]
    have := f3Add_lt n (x / 3) (y / 3)
    omega

theorem f3Add_split :
    ∀ m n x y, f3Add (m + n) x y = f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)
  | 0, n, x, y => by simp [f3Add]
  | m + 1, n, x, y => by
    have he : m + 1 + n = (m + n) + 1 := by omega
    rw [he]
    simp only [f3Add]
    have hm1 : (x % 3 ^ (m + 1)) % 3 = x % 3 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hm2 : (y % 3 ^ (m + 1)) % 3 = y % 3 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hd1 : (x % 3 ^ (m + 1)) / 3 = (x / 3) % 3 ^ m := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_left_div_self x 3 (3 ^ m)
    have hd2 : (y % 3 ^ (m + 1)) / 3 = (y / 3) % 3 ^ m := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_left_div_self y 3 (3 ^ m)
    have hq1 : (x / 3) / 3 ^ m = x / 3 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hq2 : (y / 3) / 3 ^ m = y / 3 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hm1, hm2, hd1, hd2, f3Add_split m n (x / 3) (y / 3), hq1, hq2, Nat.pow_succ]
    grind

theorem f3Add_zero_iff (m n x y z : Nat) :
    f3Add (m + n) (f3Add (m + n) x y) z = 0 ↔
      f3Add m (f3Add m (x % 3 ^ m) (y % 3 ^ m)) (z % 3 ^ m) = 0 ∧
      f3Add n (f3Add n (x / 3 ^ m) (y / 3 ^ m)) (z / 3 ^ m) = 0 := by
  rw [f3Add_split m n x y, f3Add_split m n _ z]
  have hlt := f3Add_lt m (x % 3 ^ m) (y % 3 ^ m)
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  have hmod : (f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)) % 3 ^ m =
              f3Add m (x % 3 ^ m) (y % 3 ^ m) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv : (f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)) / 3 ^ m =
              f3Add n (x / 3 ^ m) (y / 3 ^ m) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hmod, hdiv]
  constructor
  · intro h0
    have h1 : f3Add m (f3Add m (x % 3 ^ m) (y % 3 ^ m)) (z % 3 ^ m) = 0 := by omega
    have h2 : 3 ^ m * f3Add n (f3Add n (x / 3 ^ m) (y / 3 ^ m)) (z / 3 ^ m) = 0 := by omega
    have h3 : f3Add n (f3Add n (x / 3 ^ m) (y / 3 ^ m)) (z / 3 ^ m) = 0 := by
      cases Nat.mul_eq_zero.mp h2 with
      | inl hz => omega
      | inr hz => exact hz
    exact ⟨h1, h3⟩
  · intro ⟨h1, h2⟩
    rw [h1, h2]
    simp

theorem f3Add_zero_right : ∀ n x, x < 3 ^ n → f3Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f3Add, hx]
  | n + 1, x, hx => by
    simp only [f3Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f3Add_zero_right n (x / 3) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f3Add_zero_left : ∀ n x, x < 3 ^ n → f3Add n 0 x = x
  | 0, x, hx => by simp at hx; simp [f3Add, hx]
  | n + 1, x, hx => by
    simp only [f3Add, Nat.zero_mod, Nat.zero_div, Nat.zero_add, Nat.mod_mod]
    rw [f3Add_zero_left n (x / 3) (by rw [Nat.pow_succ] at hx; omega)]
    omega

/-- Supplementary algebraic fidelity: `f3Add` is commutative in every dimension `n`. -/
theorem f3Add_comm : ∀ n x y, f3Add n x y = f3Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f3Add]
    rw [Nat.add_comm (x % 3) (y % 3), f3Add_comm n (x / 3) (y / 3)]

/-- Supplementary algebraic fidelity: `f3Add` is associative in every dimension `n`. -/
theorem f3Add_assoc : ∀ n x y z, f3Add n (f3Add n x y) z = f3Add n x (f3Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f3Add]
    have hm1 : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by omega
    have hd1 : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) / 3 = f3Add n (x / 3) (y / 3) := by omega
    have hm2 : ((y % 3 + z % 3) % 3 + 3 * f3Add n (y / 3) (z / 3)) % 3 = (y % 3 + z % 3) % 3 := by omega
    have hd2 : ((y % 3 + z % 3) % 3 + 3 * f3Add n (y / 3) (z / 3)) / 3 = f3Add n (y / 3) (z / 3) := by omega
    rw [hm1, hd1, hm2, hd2, f3Add_assoc n (x / 3) (y / 3) (z / 3)]
    have hdig : ((x % 3 + y % 3) % 3 + z % 3) % 3 = (x % 3 + (y % 3 + z % 3) % 3) % 3 := by omega
    rw [hdig]

/-- Supplementary algebraic fidelity: `F_3^n` has exponent 3 (`x + x + x = 0`). -/
theorem f3Add_triple_self : ∀ n x, f3Add n (f3Add n x x) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f3Add]
    have hm : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) % 3 = (x % 3 + x % 3) % 3 := by omega
    have hd : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) / 3 = f3Add n (x / 3) (x / 3) := by omega
    rw [hm, hd, f3Add_triple_self n (x / 3)]
    omega

/-- Supplementary algebraic fidelity: in `F_3^n`, the 3-AP equation `x + z = 2y` is
    exact equivalence to the collinearity condition `x + y + z = 0`. -/
theorem f3Add_eq_double_iff_sum_zero :
    ∀ n x y z, f3Add n x z = f3Add n y y ↔ f3Add n (f3Add n x y) z = 0
  | 0, _, _, _ => by simp [f3Add]
  | n + 1, x, y, z => by
    simp only [f3Add]
    have hm : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by omega
    have hd : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) / 3 = f3Add n (x / 3) (y / 3) := by omega
    rw [hm, hd]
    have ih := f3Add_eq_double_iff_sum_zero n (x / 3) (y / 3) (z / 3)
    constructor
    · intro h
      have hmod : (x % 3 + z % 3) % 3 = (y % 3 + y % 3) % 3 := by omega
      have hdiv : f3Add n (x / 3) (z / 3) = f3Add n (y / 3) (y / 3) := by omega
      have hhi := ih.mp hdiv
      rw [hhi]
      omega
    · intro h
      have hlo : ((x % 3 + y % 3) % 3 + z % 3) % 3 = 0 := by omega
      have hhi : f3Add n (f3Add n (x / 3) (y / 3)) (z / 3) = 0 := by omega
      have hdiv := ih.mpr hhi
      rw [hdiv]
      omega

/-- A subset `A ⊆ F_3^n` is a cap set iff it contains NO three distinct collinear points (`x + y + z = 0 ⇒ x = y = z`). -/
def IsCapSet3 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
    A x = true → A y = true → A z = true →
    f3Add n (f3Add n x y) z = 0 → x = y ∧ y = z

def card3 (n : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) (3 ^ n)

/-! ### Part 2: Exact Cartesian Product & Tensor-Power Cap-Set Theorems on `F_3^n` -/

def capProd (m : Nat) (A B : Nat → Bool) (x : Nat) : Bool :=
  A (x % 3 ^ m) && B (x / 3 ^ m)

/-- **MAIN OP-02 THEOREM 1A (EXACT CARTESIAN PRODUCT CAP-SET THEOREM)**: -/
theorem capSet_product_is_cap (m n : Nat) (A B : Nat → Bool)
    (hA : IsCapSet3 m A) (hB : IsCapSet3 n B) :
    IsCapSet3 (m + n) (capProd m A B) := by
  intro x y z hx hy hz hAx hAy hAz hsum
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  have hdiv_lt : ∀ u, u < 3 ^ (m + n) → u / 3 ^ m < 3 ^ n := fun u hu => by
    rw [Nat.pow_add, Nat.mul_comm] at hu
    exact (Nat.div_lt_iff_lt_mul hp).mpr hu
  have ⟨hAx1, hBx1⟩ := (Bool.and_eq_true _ _).mp hAx
  have ⟨hAy1, hBy1⟩ := (Bool.and_eq_true _ _).mp hAy
  have ⟨hAz1, hBz1⟩ := (Bool.and_eq_true _ _).mp hAz
  have ⟨hs1, hs2⟩ := (f3Add_zero_iff m n x y z).mp hsum
  have ⟨em1, em2⟩ := hA (x % 3 ^ m) (y % 3 ^ m) (z % 3 ^ m)
    (Nat.mod_lt x hp) (Nat.mod_lt y hp) (Nat.mod_lt z hp) hAx1 hAy1 hAz1 hs1
  have ⟨ed1, ed2⟩ := hB (x / 3 ^ m) (y / 3 ^ m) (z / 3 ^ m)
    (hdiv_lt x hx) (hdiv_lt y hy) (hdiv_lt z hz) hBx1 hBy1 hBz1 hs2
  have dx := Nat.div_add_mod x (3 ^ m)
  have dy := Nat.div_add_mod y (3 ^ m)
  have dz := Nat.div_add_mod z (3 ^ m)
  exact ⟨by rw [← dx, ← dy, ed1, em1], by rw [← dy, ← dz, ed2, em2]⟩

/-- **MAIN OP-02 THEOREM 1B (EXACT CARTESIAN PRODUCT CARDINALITY: `|A × B| = |A| * |B|`)**: -/
theorem capSet_product_card (m n : Nat) (A B : Nat → Bool) :
    card3 (m + n) (capProd m A B) = card3 m A * card3 n B := by
  unfold card3 capProd
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  rw [Nat.pow_add, natFinSum_base_split (3 ^ m) hp]
  have h1 : ∀ r, r < 3 ^ m →
      natFinSum (fun q => if (A ((r + 3 ^ m * q) % 3 ^ m) && B ((r + 3 ^ m * q) / 3 ^ m)) then 1 else 0) (3 ^ n) =
      (if A r then 1 else 0) * natFinSum (fun q => if B q then 1 else 0) (3 ^ n) := by
    intro r hr
    have hc : ∀ q, q < 3 ^ n →
        (if (A ((r + 3 ^ m * q) % 3 ^ m) && B ((r + 3 ^ m * q) / 3 ^ m)) then 1 else 0) =
        (if A r then 1 else 0) * (if B q then 1 else 0) := by
      intro q _
      have hm : (r + 3 ^ m * q) % 3 ^ m = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hd : (r + 3 ^ m * q) / 3 ^ m = q := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hm, hd]
      cases A r <;> cases B q <;> simp
    rw [natFinSum_congr (3 ^ n) hc, natFinSum_mul_left]
  rw [natFinSum_congr (3 ^ m) h1, natFinSum_mul_right]

def capPow (d : Nat) (A : Nat → Bool) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | r + 1, x => capProd d A (capPow d A r) x

/-- **MAIN OP-02 THEOREM 2 (EXACT RECURSIVE TENSOR-POWER CAP-SET THEOREM)**:
    For EVERY cap set `A ⊆ F_3^d` and EVERY `r : Nat`, `capPow d A r` is a cap set in `F_3^{d * r}`
    of exact cardinality `|A|^r`! -/
theorem capSet_pow_is_cap_and_card (d : Nat) (A : Nat → Bool) (hA : IsCapSet3 d A) :
    ∀ r, IsCapSet3 (d * r) (capPow d A r) ∧ card3 (d * r) (capPow d A r) = (card3 d A) ^ r
  | 0 => by
    constructor
    · intro x y z hx hy hz _ _ _ _
      simp at hx hy hz
      omega
    · simp [card3, capPow, natFinSum]
  | r + 1 => by
    have ⟨hcap, hcard⟩ := capSet_pow_is_cap_and_card d A hA r
    have he : d * (r + 1) = d + d * r := by rw [Nat.mul_succ, Nat.add_comm]
    rw [he]
    refine ⟨capSet_product_is_cap d (d * r) A (capPow d A r) hA hcap, ?_⟩
    change card3 (d + d * r) (capProd d A (capPow d A r)) = (card3 d A) ^ (r + 1)
    rw [capSet_product_card d (d * r) A (capPow d A r), hcard, Nat.pow_succ, Nat.mul_comm]

/-! ### Part 3: Exact Edel (2004) Admissible-Set Expansion Engine -/

def bitAt (u j : Nat) : Nat := (u / 2 ^ j) % 2

def hamWeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => u % 2 + hamWeight k (u / 2)

/-- An index set `I ⊆ {0, 1}^k` is **Edel-admissible** iff for every triple `(u, v, w) ∈ I^3`,
    having no coordinate `j < k` with `u_j + v_j + w_j = 1` forces `u = v = w`! -/
def IsAdmissible (k : Nat) (I : Nat → Bool) : Prop :=
  ∀ u v w, u < 2 ^ k → v < 2 ^ k → w < 2 ^ k →
    I u = true → I v = true → I w = true →
    (∀ j, j < k → bitAt u j + bitAt v j + bitAt w j ≠ 1) → u = v ∧ v = w

/-- Block `j` of a vector `x ∈ (F_3^d)^k` (base `3^d`). -/
def blockAt (d x j : Nat) : Nat := (x / (3 ^ d) ^ j) % 3 ^ d

/-- Support indicator `u ∈ {0, 1}^k` of `x ∈ (F_3^d)^k` (`bit j = 1` iff block `j` is nonzero). -/
def suppVec (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 3 ^ d = 0 then 0 else 1) + 2 * suppVec d k (x / 3 ^ d)

theorem suppVec_lt (d : Nat) : ∀ k x, suppVec d k x < 2 ^ k
  | 0, _ => by simp [suppVec]
  | k + 1, x => by
    simp only [suppVec, Nat.pow_succ]
    have := suppVec_lt d k (x / 3 ^ d)
    split <;> omega

theorem bitAt_suppVec (d : Nat) :
    ∀ k x j, j < k → bitAt (suppVec d k x) j = if blockAt d x j = 0 then 0 else 1
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, j, hj => by
    cases j with
    | zero =>
      unfold bitAt blockAt
      simp only [suppVec, Nat.pow_zero, Nat.div_one]
      split <;> omega
    | succ r =>
      have hsh_b : bitAt (suppVec d (k + 1) x) (r + 1) = bitAt (suppVec d k (x / 3 ^ d)) r := by
        unfold bitAt
        simp only [suppVec]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
        have hd : ((if x % 3 ^ d = 0 then 0 else 1) + 2 * suppVec d k (x / 3 ^ d)) / 2 =
            suppVec d k (x / 3 ^ d) := by
          split <;> omega
        rw [hd]
      have hsh_x : blockAt d x (r + 1) = blockAt d (x / 3 ^ d) r := by
        unfold blockAt
        rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
      rw [hsh_b, hsh_x]
      exact bitAt_suppVec d k (x / 3 ^ d) r (by omega)

/-- Every block `j < k` of `x ∈ (F_3^d)^k` lies in `{0} ∪ B1` (a valid nonzero block lies in `B1`). -/
def allBlocksValid (d : Nat) (B1 : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, x => (decide (x % 3 ^ d = 0) || B1 (x % 3 ^ d)) && allBlocksValid d B1 k (x / 3 ^ d)

theorem allBlocksValid_iff (d : Nat) (B1 : Nat → Bool) :
    ∀ k x, allBlocksValid d B1 k x = true ↔ ∀ j, j < k → blockAt d x j = 0 ∨ B1 (blockAt d x j) = true
  | 0, _ => by simp [allBlocksValid]
  | k + 1, x => by
    simp only [allBlocksValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [allBlocksValid_iff d B1 k (x / 3 ^ d)]
    have hsh : ∀ r, blockAt d x (r + 1) = blockAt d (x / 3 ^ d) r := fun r => by
      unfold blockAt
      rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
    constructor
    · intro ⟨h0, hall⟩ j hj
      cases j with
      | zero =>
        unfold blockAt
        simp only [Nat.pow_zero, Nat.div_one]
        exact h0
      | succ r =>
        rw [hsh r]
        exact hall r (by omega)
    · intro hall
      refine ⟨?_, fun r hr => by rw [← hsh r]; exact hall (r + 1) (by omega)⟩
      have h0 := hall 0 (Nat.zero_lt_succ k)
      unfold blockAt at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact h0

/-- The Edel admissible-set expansion `edelCap d k I B1 ⊆ F_3^{d * k}`! -/
def edelCap (d k : Nat) (I B1 : Nat → Bool) (x : Nat) : Bool :=
  I (suppVec d k x) && allBlocksValid d B1 k x

theorem f3Add_blockAt (d : Nat) :
    ∀ k x y j, j < k → blockAt d (f3Add (d * k) x y) j = f3Add d (blockAt d x j) (blockAt d y j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, y, j, hj => by
    have he : d * (k + 1) = d + d * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [he, f3Add_split d (d * k) x y]
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have hlt := f3Add_lt d (x % 3 ^ d) (y % 3 ^ d)
    cases j with
    | zero =>
      unfold blockAt
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | succ r =>
      have hsh : ∀ z, blockAt d z (r + 1) = blockAt d (z / 3 ^ d) r := fun z => by
        unfold blockAt
        rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
      rw [hsh, hsh x, hsh y]
      have hd : (f3Add d (x % 3 ^ d) (y % 3 ^ d) + 3 ^ d * f3Add (d * k) (x / 3 ^ d) (y / 3 ^ d)) / 3 ^ d =
                f3Add (d * k) (x / 3 ^ d) (y / 3 ^ d) := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hd]
      exact f3Add_blockAt d k (x / 3 ^ d) (y / 3 ^ d) r (by omega)

theorem blocks_eq_implies_eq (d : Nat) :
    ∀ k x y, x < 3 ^ (d * k) → y < 3 ^ (d * k) → (∀ j, j < k → blockAt d x j = blockAt d y j) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, hall => by
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have h0 := hall 0 (Nat.zero_lt_succ k)
    unfold blockAt at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hsh : ∀ z r, blockAt d z (r + 1) = blockAt d (z / 3 ^ d) r := fun z r => by
      unfold blockAt
      rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
    have hdiv_lt : ∀ z, z < 3 ^ (d * (k + 1)) → z / 3 ^ d < 3 ^ (d * k) := fun z hz => by
      have he : 3 ^ (d * (k + 1)) = 3 ^ (d * k) * 3 ^ d := by rw [Nat.mul_succ, Nat.pow_add]
      rw [he] at hz
      exact (Nat.div_lt_iff_lt_mul hp).mpr hz
    have hd := blocks_eq_implies_eq d k (x / 3 ^ d) (y / 3 ^ d) (hdiv_lt x hx) (hdiv_lt y hy)
      (fun r hr => by rw [← hsh x r, ← hsh y r]; exact hall (r + 1) (by omega))
    have dx := Nat.div_add_mod x (3 ^ d)
    have dy := Nat.div_add_mod y (3 ^ d)
    rw [← dx, ← dy, hd, h0]

/-- **MAIN OP-02 THEOREM 3A (EXACT EDEL ADMISSIBLE-SET CAP EXPANSION THEOREM)**:
    For EVERY admissible set `I ⊆ {0, 1}^k` and EVERY nonzero cap set `B1 ⊆ F_3^d \ {0}` (`B1 0 = false`),
    `edelCap d k I B1` is a CAP SET in `F_3^{d * k}`! -/
theorem edel_admissible_expansion_is_cap (d k : Nat) (I B1 : Nat → Bool)
    (hI : IsAdmissible k I) (hB1_cap : IsCapSet3 d B1) (hB1_nz : B1 0 = false) :
    IsCapSet3 (d * k) (edelCap d k I B1) := by
  have _ := hB1_nz
  intro x y z hx hy hz hEx hEy hEz hsum
  have ⟨hIx, hVx⟩ := (Bool.and_eq_true _ _).mp hEx
  have ⟨hIy, hVy⟩ := (Bool.and_eq_true _ _).mp hEy
  have ⟨hIz, hVz⟩ := (Bool.and_eq_true _ _).mp hEz
  have hVx' := (allBlocksValid_iff d B1 k x).mp hVx
  have hVy' := (allBlocksValid_iff d B1 k y).mp hVy
  have hVz' := (allBlocksValid_iff d B1 k z).mp hVz
  have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
  have hblk_sum : ∀ j, j < k → f3Add d (f3Add d (blockAt d x j) (blockAt d y j)) (blockAt d z j) = 0 := by
    intro j hj
    have h1 := f3Add_blockAt d k (f3Add (d * k) x y) z j hj
    rw [f3Add_blockAt d k x y j hj, hsum] at h1
    have hz0 : blockAt d 0 j = 0 := by unfold blockAt; simp
    rw [hz0] at h1
    exact h1.symm
  have hno1 : ∀ j, j < k → bitAt (suppVec d k x) j + bitAt (suppVec d k y) j + bitAt (suppVec d k z) j ≠ 1 := by
    intro j hj h1
    rw [bitAt_suppVec d k x j hj, bitAt_suppVec d k y j hj, bitAt_suppVec d k z j hj] at h1
    have hsj := hblk_sum j hj
    have bx_lt : blockAt d x j < 3 ^ d := Nat.mod_lt _ hp
    have by_lt : blockAt d y j < 3 ^ d := Nat.mod_lt _ hp
    have bz_lt : blockAt d z j < 3 ^ d := Nat.mod_lt _ hp
    by_cases ex : blockAt d x j = 0 <;> by_cases ey : blockAt d y j = 0 <;> by_cases ez : blockAt d z j = 0
    · simp [ex, ey, ez] at h1
    · rw [ex, ey, f3Add_zero_right d 0 hp, f3Add_zero_left d _ bz_lt] at hsj
      exact ez hsj
    · rw [ex, ez, f3Add_zero_left d _ by_lt, f3Add_zero_right d _ by_lt] at hsj
      exact ey hsj
    · simp [ex, ey, ez] at h1
    · rw [ey, ez, f3Add_zero_right d _ bx_lt, f3Add_zero_right d _ bx_lt] at hsj
      exact ex hsj
    · simp [ex, ey, ez] at h1
    · simp [ex, ey, ez] at h1
    · simp [ex, ey, ez] at h1
  have ⟨hsu1, hsu2⟩ := hI (suppVec d k x) (suppVec d k y) (suppVec d k z)
    (suppVec_lt d k x) (suppVec_lt d k y) (suppVec_lt d k z) hIx hIy hIz hno1
  have hblk_eq : ∀ j, j < k → blockAt d x j = blockAt d y j ∧ blockAt d y j = blockAt d z j := by
    intro j hj
    have hb1 : bitAt (suppVec d k x) j = bitAt (suppVec d k y) j := by rw [hsu1]
    have hb2 : bitAt (suppVec d k y) j = bitAt (suppVec d k z) j := by rw [hsu2]
    rw [bitAt_suppVec d k x j hj, bitAt_suppVec d k y j hj] at hb1
    rw [bitAt_suppVec d k y j hj, bitAt_suppVec d k z j hj] at hb2
    by_cases ex : blockAt d x j = 0
    · simp only [ex, ite_true] at hb1
      have ey : blockAt d y j = 0 := by
        by_cases h : blockAt d y j = 0
        · exact h
        · simp [h] at hb1
      simp only [ey, ite_true] at hb2
      have ez : blockAt d z j = 0 := by
        by_cases h : blockAt d z j = 0
        · exact h
        · simp [h] at hb2
      exact ⟨by rw [ex, ey], by rw [ey, ez]⟩
    · simp only [ex, ite_false] at hb1
      have ey : blockAt d y j ≠ 0 := by
        intro h
        simp [h] at hb1
      simp only [ey, ite_false] at hb2
      have ez : blockAt d z j ≠ 0 := by
        intro h
        simp [h] at hb2
      have hBx : B1 (blockAt d x j) = true := (hVx' j hj).resolve_left ex
      have hBy : B1 (blockAt d y j) = true := (hVy' j hj).resolve_left ey
      have hBz : B1 (blockAt d z j) = true := (hVz' j hj).resolve_left ez
      exact hB1_cap (blockAt d x j) (blockAt d y j) (blockAt d z j)
        (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hBx hBy hBz (hblk_sum j hj)
  exact ⟨blocks_eq_implies_eq d k x y hx hy (fun j hj => (hblk_eq j hj).1),
         blocks_eq_implies_eq d k y z hy hz (fun j hj => (hblk_eq j hj).2)⟩

/-- **MAIN OP-02 THEOREM 3B (EXACT EDEL EXPANSION CARDINALITY: `|C(I, B1)| = ∑_{u ∈ I} |B1|^{wt(u)}`)**: -/
theorem edel_expansion_card (d : Nat) (B1 : Nat → Bool) (hB1_nz : B1 0 = false) :
    ∀ k (I : Nat → Bool),
      card3 (d * k) (edelCap d k I B1) =
      natFinSum (fun u => if I u then (card3 d B1) ^ (hamWeight k u) else 0) (2 ^ k)
  | 0, I => by
    unfold card3 edelCap suppVec allBlocksValid hamWeight
    simp only [Nat.mul_zero, Nat.pow_zero, natFinSum, Nat.zero_add, Bool.and_true]
  | k + 1, I => by
    change natFinSum (fun x => if edelCap d (k + 1) I B1 x then 1 else 0) (3 ^ (d * (k + 1))) =
      natFinSum (fun u => if I u then (card3 d B1) ^ (hamWeight (k + 1) u) else 0) (2 ^ (k + 1))
    have he : d * (k + 1) = d + d * k := by rw [Nat.mul_succ, Nat.add_comm]
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    rw [he, Nat.pow_add, natFinSum_base_split (3 ^ d) hp]
    have hsplit_r : ∀ r, r < 3 ^ d →
        natFinSum (fun q => if edelCap d (k + 1) I B1 (r + 3 ^ d * q) then 1 else 0) (3 ^ (d * k)) =
        if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
        else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0) := by
      intro r hr
      have hcon : ∀ q, q < 3 ^ (d * k) →
          (if edelCap d (k + 1) I B1 (r + 3 ^ d * q) then 1 else 0) =
          if r = 0 then (if edelCap d k (fun u => I (2 * u)) B1 q then 1 else 0)
          else (if B1 r then (if edelCap d k (fun u => I (1 + 2 * u)) B1 q then 1 else 0) else 0) := by
        intro q _
        have hm : (r + 3 ^ d * q) % 3 ^ d = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + 3 ^ d * q) / 3 ^ d = q := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
        simp only [edelCap, suppVec, allBlocksValid, hm, hd]
        by_cases hr0 : r = 0
        · subst hr0
          simp
        · simp only [hr0, ite_false, decide_false, Bool.false_or]
          cases B1 r <;> simp
      rw [natFinSum_congr (3 ^ (d * k)) hcon]
      by_cases hr0 : r = 0
      · simp [hr0, card3]
      · simp only [hr0, ite_false]
        cases B1 r
        · simp [natFinSum_zero]
        · simp [card3]
    rw [natFinSum_congr (3 ^ d) hsplit_r]
    have hadd_r :
        natFinSum (fun r => if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
                            else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0)) (3 ^ d) =
        card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1) +
        card3 d B1 * card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) := by
      have hpt : ∀ r, r < 3 ^ d →
          (if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
           else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0)) =
          (if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1) else 0) +
          (if B1 r then 1 else 0) * card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) := by
        intro r _
        by_cases hr0 : r = 0
        · subst hr0
          simp [hB1_nz]
        · simp only [hr0, ite_false, Nat.zero_add]
          cases B1 r <;> simp
      rw [natFinSum_congr (3 ^ d) hpt, natFinSum_add, natFinSum_indicator (fun _ => _) 0 (3 ^ d) hp, natFinSum_mul_right]
      rfl
    rw [hadd_r, edel_expansion_card d B1 hB1_nz k (fun u => I (2 * u)),
        edel_expansion_card d B1 hB1_nz k (fun u => I (1 + 2 * u))]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, natFinSum_base_split 2 (by omega)]
    simp only [natFinSum, Nat.zero_add]
    have h0 : natFinSum (fun q => if I (2 * q) then card3 d B1 ^ hamWeight (k + 1) (2 * q) else 0) (2 ^ k) =
              natFinSum (fun u => if I (2 * u) then card3 d B1 ^ hamWeight k u else 0) (2 ^ k) := by
      apply natFinSum_congr (2 ^ k)
      intro q _
      simp only [hamWeight]
      have hm : (2 * q) % 2 = 0 := by omega
      have hd : (2 * q) / 2 = q := by omega
      rw [hm, hd, Nat.zero_add]
    have h1 : natFinSum (fun q => if I (1 + 2 * q) then card3 d B1 ^ hamWeight (k + 1) (1 + 2 * q) else 0) (2 ^ k) =
              card3 d B1 * natFinSum (fun u => if I (1 + 2 * u) then card3 d B1 ^ hamWeight k u else 0) (2 ^ k) := by
      rw [← natFinSum_mul_left]
      apply natFinSum_congr (2 ^ k)
      intro q _
      simp only [hamWeight]
      have hm : (1 + 2 * q) % 2 = 1 := by omega
      have hd : (1 + 2 * q) / 2 = q := by omega
      rw [hm, hd]
      cases I (1 + 2 * q)
      · simp
      · simp only [ite_true]
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
    rw [h0, h1]

/-! ### Part 4: Concrete Machine-Checked `96`-Cap in `F_3^6` & Infinite `96^r` Cap-Set Family -/

/-- Exact 6-vector `K_3 ∪ K_3` Edel admissible set `I(6, 4) ⊆ {0, 1}^6` (weight 4):
    bitmasks `60, 57, 58, 39, 15, 23` = `(001111), (100111), (010111), (111001), (111100), (111010)`! -/
def edelI64 (u : Nat) : Bool :=
  u == 60 || u == 57 || u == 58 || u == 39 || u == 15 || u == 23

def f3Nonzero (x : Nat) : Bool := x == 1 || x == 2

private def edelI64Elem : Fin 6 → Nat
  | ⟨0, _⟩ => 60
  | ⟨1, _⟩ => 57
  | ⟨2, _⟩ => 58
  | ⟨3, _⟩ => 39
  | ⟨4, _⟩ => 15
  | ⟨5, _⟩ => 23

private theorem edelI64_mem_exists (u : Nat) (hu : edelI64 u = true) :
    ∃ i : Fin 6, u = edelI64Elem i := by
  unfold edelI64 at hu
  simp only [Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨3, by decide⟩, rfl⟩
  · exact ⟨⟨4, by decide⟩, rfl⟩
  · exact ⟨⟨5, by decide⟩, rfl⟩

private theorem edelI64Elem_admissible :
    ∀ a b c : Fin 6,
      (∀ j : Fin 6, bitAt (edelI64Elem a) j.val + bitAt (edelI64Elem b) j.val + bitAt (edelI64Elem c) j.val ≠ 1) →
      edelI64Elem a = edelI64Elem b ∧ edelI64Elem b = edelI64Elem c := by
  decide

theorem edelI64_admissible_fin :
    ∀ u v w : Fin 64, edelI64 u.val = true → edelI64 v.val = true → edelI64 w.val = true →
      (∀ j : Fin 6, bitAt u.val j.val + bitAt v.val j.val + bitAt w.val j.val ≠ 1) →
      u.val = v.val ∧ v.val = w.val := by
  intro u v w hu hv hw hno1
  have ⟨a, ha⟩ := edelI64_mem_exists u.val hu
  have ⟨b, hb⟩ := edelI64_mem_exists v.val hv
  have ⟨c, hc⟩ := edelI64_mem_exists w.val hw
  rw [ha, hb, hc] at hno1 ⊢
  exact edelI64Elem_admissible a b c hno1

theorem edelI64_is_admissible : IsAdmissible 6 edelI64 := by
  intro u v w hu hv hw hIu hIv hIw hno1
  exact edelI64_admissible_fin ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ hIu hIv hIw (fun j => hno1 j.val j.isLt)

/-- Supplementary sanity check: every element of `edelI64` has exact Hamming weight 4
    and `|edelI64| = 6`. -/
theorem edelI64_const_weight_4 :
    (∀ u, edelI64 u = true → hamWeight 6 u = 4) ∧
    natFinSum (fun u => if edelI64 u then 1 else 0) 64 = 6 := by
  constructor
  · intro u hu
    have ⟨a, ha⟩ := edelI64_mem_exists u hu
    rw [ha]
    have hwt : ∀ i : Fin 6, hamWeight 6 (edelI64Elem i) = 4 := by decide
    exact hwt a
  · decide

theorem f3Nonzero_is_cap : IsCapSet3 1 f3Nonzero := by
  intro x y z hx hy hz h1 h2 h3 hs
  have hf : ∀ a b c : Fin 3, f3Nonzero a.val = true → f3Nonzero b.val = true → f3Nonzero c.val = true →
      f3Add 1 (f3Add 1 a.val b.val) c.val = 0 → a.val = b.val ∧ b.val = c.val := by decide
  exact hf ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 h3 hs

/-- **CONCRETE OP-02 THEOREM 1**: Machine-checked `96`-cap in `F_3^6` (`96^{1/6} ≈ 2.13983`, beats Pellegrino `20^{1/4}`)! -/
theorem op02_edel96_f3_6_cap :
    IsCapSet3 6 (edelCap 1 6 edelI64 f3Nonzero) ∧ card3 6 (edelCap 1 6 edelI64 f3Nonzero) = 96 := by
  have hcap := edel_admissible_expansion_is_cap 1 6 edelI64 f3Nonzero edelI64_is_admissible f3Nonzero_is_cap rfl
  have hcard := edel_expansion_card 1 f3Nonzero rfl 6 edelI64
  simp only [Nat.one_mul] at hcap hcard
  refine ⟨hcap, ?_⟩
  rw [hcard]
  decide

/-- **CONCRETE OP-02 THEOREM 2**: Infinite machine-checked family `∀ r : Nat, ∃ C ⊆ F_3^{6*r}, IsCapSet3 (6*r) C ∧ |C| = 96^r`! -/
theorem op02_infinite_96_power_family (r : Nat) :
    ∃ C : Nat → Bool, IsCapSet3 (6 * r) C ∧ card3 (6 * r) C = 96 ^ r := by
  have ⟨hcap96, hcard96⟩ := op02_edel96_f3_6_cap
  have ⟨hp_cap, hp_card⟩ := capSet_pow_is_cap_and_card 6 (edelCap 1 6 edelI64 f3Nonzero) hcap96 r
  rw [hcard96] at hp_card
  exact ⟨capPow 6 (edelCap 1 6 edelI64 f3Nonzero) r, hp_cap, hp_card⟩

/-- Supplementary arithmetic comparison: `96^{1/6} > 20^{1/4}` (`96^2 = 9216 > 8000 = 20^3`). -/
theorem op02_edel96_beats_pellegrino20 : 20 ^ 3 < 96 ^ 2 := by decide

/-- Supplementary exact decimal bracket: `2.13982 < 96^{1/6} < 2.13983`. -/
theorem op02_edel96_sixth_root_bracket :
    213982 ^ 6 < 96 * 100000 ^ 6 ∧ 96 * 100000 ^ 6 < 213983 ^ 6 := by decide

end Erdos142.F3CapSet4aProductLift
