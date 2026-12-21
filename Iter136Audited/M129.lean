set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M129 — Universal All-`q` Pure-`Int` Khintchine & Chang Polylog Linear Cap on `(Z/qZ)^d`

- **Original atlas filename:** `M04_AllQ_PureInt_KhintchineChangCore.lean`
- **Namespace:** `Erdos142.M04AllQKhintchineChang`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic and elaboration issues: `intFinSum_swap` zero-case
rewriting, single-line `;` tactic sequencing after `by simp` / `by omega` / `by grind`,
`Int.pow_succ` rewriting targets in `int_pow_strict_mono_nonneg`, the `Int.le_total 1 S`
edge case and missing `change` in `int_weighted_cs_1d`, `grind` ring-term saturation on
symbolic exponents in `int_even_pow_tangent_convex`, `int_binomial_expand`,
`zq_khintchine_subgaussian_all_q_all_p`, `int_weighted_pow2_holder_all_k`, and
`m04_all_q_chang_polylog_linear_cap`, and Core naming of `Nat.cast_zero` / `Int.mul_pow` /
`Int.pow_mul` / `Int.pow_pos`. No mathematical defects were found in any of the 31
original theorem statements. All 31 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by 3 supplementary
theorems establishing exact `p = 0` sharpness (`zq_khintchine_subgaussian_p0_sharp`),
universal all-`(q, d, k)` non-vacuity (`nonvacuity_m04_all_q_chang_all_qdk`), and a
concrete strictly-positive-correlation non-vacuity witness on `F_7^1`
(`nonvacuity_m04_f7d_chang_positive_correlation`).

**Exact formal boundary:** This module machine-checks elementary integer finite-sum
identities (including universal base-`q` sum splitting), weighted 1D integer
Cauchy–Schwarz, even-power tangent convexity, `Z/qZ` zero-sum symmetrization Jensen for
all `q` and `p`, the odd double-factorial envelope `oddDF p <= (2 * p)^p` and exact
binomial identity `C(2p, 2r) * oddDF (p - r) * oddDF r = C(p, r) * oddDF p`, integer
binomial expansion, symmetric-difference moments, the universal all-`q` (`q >= 1`),
all-`d`, all-`p` pure-`Int` Khintchine / sub-Gaussian moment bound on `(Z/qZ)^d`,
weighted `2^k`-Hölder for all `k >= 1`, the resulting pure-`Int` Chang moment inequality
and rational-free polylog codimension cap `(d : Int) * η_num^2 <= 16 * p * B^2`
(`p = 2^(k-1)`), and its `q = 7` (`F_7^d`) specialization. It does not formalize
dissociated Fourier spectrum extraction, Sanders's polylogarithmic Bogolyubov–Ruzsa
theorem, higher-order inverse Gowers theory, or any density bound for 4-AP-free or
5-AP-free sets.
-/

namespace Erdos142.M04AllQKhintchineChang

/-! ### Part 1: Finite Sums over `Int`, Universal Base-`q` Splitting & Weighted CS -/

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
    push_cast
    grind

theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega

theorem intFinSum_neg (f : Nat → Int) :
    ∀ k, intFinSum (fun i => - f i) k = - intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_neg f k]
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

/-- **UNIVERSAL BASE-`q` SUM SPLITTING**:
    For EVERY `q, m : Nat` and ANY `f : Nat → Int`:
      `intFinSum f (q * m) = intFinSum (fun r => intFinSum (fun k => f (r + q * k)) m) q`. -/
theorem intFinSum_baseq_split (q : Nat) (f : Nat → Int) :
    ∀ m, intFinSum f (q * m) = intFinSum (fun r => intFinSum (fun k => f (r + q * k)) m) q
  | 0 => by
    simp only [Nat.mul_zero, intFinSum]
    rw [intFinSum_zero]
  | m + 1 => by
    have hs : ∀ t, intFinSum f (q * m + t) =
        intFinSum f (q * m) + intFinSum (fun r => f (r + q * m)) t := by
      intro t
      induction t with
      | zero => simp [intFinSum]
      | succ s ih =>
        have he : q * m + (s + 1) = (q * m + s) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ih, Nat.add_comm s (q * m)]
        omega
    rw [Nat.mul_succ, hs q, intFinSum_baseq_split q f m, ← intFinSum_add]
    apply intFinSum_congr q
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

theorem int_even_pow_nonneg (x : Int) : ∀ p : Nat, 0 <= x ^ (2 * p)
  | 0 => by simp
  | p + 1 => by
    have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [h2, Int.pow_add, Int.pow_succ, Int.pow_one]
    exact Int.mul_nonneg (int_even_pow_nonneg x p) (int_sq_nonneg x)

theorem int_even_pow_mono_sq {a b : Int} (h : a * a <= b * b) :
    ∀ p : Nat, a ^ (2 * p) <= b ^ (2 * p)
  | 0 => by simp
  | p + 1 => by
    have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [h2, Int.pow_add, Int.pow_add, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
    exact Int.mul_le_mul (int_even_pow_mono_sq h p) h (int_sq_nonneg a) (int_even_pow_nonneg b p)

theorem int_pow_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a <= b) :
    ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_mono_nonneg ha hab k) hab ha (Int.pow_nonneg (Int.le_trans ha hab))

theorem int_pow_strict_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a < b) :
    ∀ p : Nat, 1 <= p → a ^ p < b ^ p
  | 0, hp => by omega
  | 1, _ => by
    rw [Int.pow_one, Int.pow_one]
    exact hab
  | p + 2, _ => by
    have ih := int_pow_strict_mono_nonneg ha hab (p + 1) (by omega)
    have hb_pos : 0 < b := by omega
    have h1 : a ^ (p + 1) * a <= a ^ (p + 1) * b :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) (Int.pow_nonneg ha)
    have h2 : a ^ (p + 1) * b < b ^ (p + 1) * b :=
      Int.mul_lt_mul_of_pos_right ih hb_pos
    rw [Int.pow_succ a (p + 1), Int.pow_succ b (p + 1)]
    exact Int.lt_of_le_of_lt h1 h2

private theorem int_mul_pow_aux (a b : Int) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, int_mul_pow_aux a b n]
    grind

private theorem int_pow_mul_aux (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Int.pow_add, Int.pow_succ, int_pow_mul_aux a m n]

private theorem int_pow_pos_aux {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos_aux ha n) ha

theorem int_weighted_cs_1d (w a b : Nat → Int) (m : Nat) (hw : ∀ i, i < m → 0 <= w i) :
    (intFinSum (fun i => w i * (a i * b i)) m) * (intFinSum (fun i => w i * (a i * b i)) m) <=
    (intFinSum (fun i => w i * (a i * a i)) m) * (intFinSum (fun i => w i * (b i * b i)) m) := by
  let S := intFinSum (fun i => w i * (a i * b i)) m
  let A := intFinSum (fun i => w i * (a i * a i)) m
  let B := intFinSum (fun i => w i * (b i * b i)) m
  have hA : 0 <= A := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg (t * a i + s * b i)))
    have he : intFinSum (fun i => w i * ((t * a i + s * b i) * (t * a i + s * b i))) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            w i * ((t * a i + s * b i) * (t * a i + s * b i)) =
            (t * t) * (w i * (a i * a i)) + 2 * (t * s) * (w i * (a i * b i)) + (s * s) * (w i * (b i * b i))),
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

/-! ### Part 2: Universal `Z/qZ` Symmetrization Jensen & All-`q` Khintchine on `(Z/qZ)^d` -/

private theorem tangent_step_poly_id (a b A B1 P : Int) :
    (a * a) * A - ((b * b) * (b * B1) + (2 * P + 4) * ((b * b) * B1) * (a - b)) =
    ((b * b) * A - (b * b) * ((b * B1) + (2 * P + 2) * B1 * (a - b))) +
    ((a * a - b * b) * (A - b * B1) + (b * B1) * ((a - b) * (a - b))) := by
  grind

theorem int_even_pow_tangent_convex (a b : Int) :
    ∀ p : Nat, b ^ (2 * p + 2) + ((2 * p + 2 : Nat) : Int) * (b ^ (2 * p + 1)) * (a - b) <= a ^ (2 * p + 2)
  | 0 => by
    have hsq := int_sq_nonneg (a - b)
    simp only [Nat.mul_zero, Nat.zero_add, Int.pow_succ, Int.pow_zero]
    grind
  | p + 1 => by
    have ih := int_even_pow_tangent_convex a b p
    have hmul := Int.mul_le_mul_of_nonneg_left ih (int_sq_nonneg b)
    have hrem : 0 <= (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) +
                     (b ^ (2 * p + 2)) * ((a - b) * (a - b)) := by
      have h1 : 0 <= (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) := by
        match Int.le_total (a * a) (b * b) with
        | Or.inl hle =>
          have hp := int_even_pow_mono_sq hle (p + 1)
          have h1' : 0 <= b * b - a * a := by omega
          have h2' : 0 <= b ^ (2 * p + 2) - a ^ (2 * p + 2) := by
            have e : 2 * (p + 1) = 2 * p + 2 := by omega
            rw [e] at hp
            omega
          have hm := Int.mul_nonneg h1' h2'
          have hneg : (b * b - a * a) * (b ^ (2 * p + 2) - a ^ (2 * p + 2)) =
                      (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) := by
            generalize a ^ (2 * p + 2) = A
            generalize b ^ (2 * p + 2) = B2
            grind
          rw [hneg] at hm
          exact hm
        | Or.inr hge =>
          have hp := int_even_pow_mono_sq hge (p + 1)
          have h1' : 0 <= a * a - b * b := by omega
          have h2' : 0 <= a ^ (2 * p + 2) - b ^ (2 * p + 2) := by
            have e : 2 * (p + 1) = 2 * p + 2 := by omega
            rw [e] at hp
            omega
          exact Int.mul_nonneg h1' h2'
      have h2 : 0 <= (b ^ (2 * p + 2)) * ((a - b) * (a - b)) := by
        have e : 2 * (p + 1) = 2 * p + 2 := by omega
        exact Int.mul_nonneg (by rw [← e]; exact int_even_pow_nonneg b (p + 1)) (int_sq_nonneg (a - b))
      omega
    have ha4 : a ^ (2 * (p + 1) + 2) = (a * a) * a ^ (2 * p + 2) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ a 1, Int.pow_one]
      exact Int.mul_comm _ _
    have hb2 : b ^ (2 * p + 2) = b * b ^ (2 * p + 1) := by
      rw [Int.pow_succ]
      exact Int.mul_comm _ _
    have hb4 : b ^ (2 * (p + 1) + 2) = (b * b) * (b * b ^ (2 * p + 1)) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ b 1, Int.pow_one, Int.mul_comm, hb2]
    have hb3 : b ^ (2 * (p + 1) + 1) = (b * b) * b ^ (2 * p + 1) := by
      have e : 2 * (p + 1) + 1 = (2 * p + 1) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ b 1, Int.pow_one]
      exact Int.mul_comm _ _
    have hc1 : ((2 * p + 2 : Nat) : Int) = 2 * (p : Int) + 2 := by
      push_cast
      omega
    have hc2 : ((2 * (p + 1) + 2 : Nat) : Int) = 2 * (p : Int) + 4 := by
      push_cast
      omega
    rw [hb2, hc1] at hmul
    rw [hb2] at hrem
    rw [ha4, hb4, hb3, hc2]
    have hid := tangent_step_poly_id a b (a ^ (2 * p + 2)) (b ^ (2 * p + 1)) (p : Int)
    omega

/-- **MAIN THEOREM 1 (UNIVERSAL `Z/qZ` SYMMETRIZATION JENSEN — ALL `q : Nat`, ALL `p : Nat`)**:
    For ANY zero-sum `q`-tuple `Y` (`intFinSum Y q = 0`):
      `(q : Int) * (X + Y r)^(2*p) <= intFinSum (fun s => (X + Y r - Y s)^(2*p)) q`. -/
theorem zq_symmetrization_jensen_all_p (q : Nat) (X : Int) (Y : Nat → Int)
    (hzero : intFinSum Y q = 0) (r p : Nat) :
    (q : Int) * (X + Y r) ^ (2 * p) <= intFinSum (fun s => (X + Y r - Y s) ^ (2 * p)) q := by
  cases p with
  | zero => simp [intFinSum_const]
  | succ k =>
    have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e2]
    let b := X + Y r
    have hpt : ∀ s, s < q →
        b ^ (2 * k + 2) + ((2 * k + 2 : Nat) : Int) * (b ^ (2 * k + 1)) * (- Y s) <=
        (b - Y s) ^ (2 * k + 2) := by
      intro s _
      have h := int_even_pow_tangent_convex (b - Y s) b k
      have hd : (b - Y s) - b = - Y s := by omega
      rw [hd] at h
      exact h
    have hsum := intFinSum_mono q hpt
    rw [intFinSum_add, intFinSum_const, intFinSum_mul_left, intFinSum_neg, hzero] at hsum
    simp only [Int.neg_zero, Int.mul_zero, Int.add_zero] at hsum
    exact hsum

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def oddDF : Nat → Nat
  | 0 => 1
  | p + 1 => (2 * p + 1) * oddDF p

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natChoose_gt : ∀ n k, n < k → natChoose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [natChoose, natChoose_gt n k (by omega), natChoose_gt n (k + 1) (by omega), Nat.add_zero]

private theorem natChoose_succ_self (m : Nat) : natChoose m (m + 1) = 0 :=
  natChoose_gt m (m + 1) (by omega)

private theorem natChoose_self : ∀ m, natChoose m m = 1
  | 0 => rfl
  | m + 1 => by simp [natChoose, natChoose_self m, natChoose_succ_self m]

private theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by simp [natFact]
  | n + 1 => by
    unfold natFact
    exact Nat.mul_pos (by omega) (natFact_pos n)

private theorem nat_pow_mono_left {a b : Nat} (hab : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_mono_left hab k) hab

theorem oddDF_pos : ∀ p, 0 < oddDF p
  | 0 => by simp [oddDF]
  | p + 1 => Nat.mul_pos (by omega) (oddDF_pos p)

theorem oddDF_le_two_p_pow_p : ∀ p : Nat, 1 <= p → oddDF p <= (2 * p) ^ p
  | 0, h => by omega
  | 1, _ => by decide
  | p + 2, _ => by
    have ih := oddDF_le_two_p_pow_p (p + 1) (by omega)
    have h1 := Nat.le_trans ih (nat_pow_mono_left (by omega : 2 * (p + 1) <= 2 * (p + 2)) (p + 1))
    unfold oddDF
    rw [Nat.pow_succ (2 * (p + 2)) (p + 1), Nat.mul_comm ((2 * (p + 2)) ^ (p + 1)) (2 * (p + 2))]
    exact Nat.mul_le_mul (by omega : 2 * (p + 1) + 1 <= 2 * (p + 2)) h1

theorem natChoose_fact_eq : ∀ n k, k <= n → natChoose n k * (natFact k * natFact (n - k)) = natFact n
  | 0, 0, _ => rfl
  | 0, _ + 1, hk => by omega
  | n + 1, 0, _ => by simp [natChoose, natFact]
  | n + 1, k + 1, hk => by
    by_cases heq : k + 1 = n + 1
    · have hk' : k = n := by omega
      rw [hk', natChoose_self (n + 1), Nat.sub_self]
      simp [natFact]
    · have ih1 := natChoose_fact_eq n k (by omega)
      have ih2 := natChoose_fact_eq n (k + 1) (by omega)
      have hs1 : n + 1 - (k + 1) = n - k := by omega
      have hs2 : n - k = (n - (k + 1)) + 1 := by omega
      unfold natChoose
      rw [hs1, Nat.add_mul]
      have t1 : natChoose n k * (natFact (k + 1) * natFact (n - k)) = (k + 1) * natFact n := by
        have hre : natChoose n k * (((k + 1) * natFact k) * natFact (n - k)) =
                   (k + 1) * (natChoose n k * (natFact k * natFact (n - k))) := by grind
        change natChoose n k * (((k + 1) * natFact k) * natFact (n - k)) = (k + 1) * natFact n
        rw [hre, ih1]
      have t2 : natChoose n (k + 1) * (natFact (k + 1) * natFact (n - k)) = (n - k) * natFact n := by
        rw [hs2]
        have hre : natChoose n (k + 1) * (natFact (k + 1) * ((n - (k + 1) + 1) * natFact (n - (k + 1)))) =
                   (n - (k + 1) + 1) * (natChoose n (k + 1) * (natFact (k + 1) * natFact (n - (k + 1)))) := by
          grind
        change natChoose n (k + 1) * (natFact (k + 1) * ((n - (k + 1) + 1) * natFact (n - (k + 1)))) =
               (n - (k + 1) + 1) * natFact n
        rw [hre, ih2]
      rw [t1, t2]
      change (k + 1) * natFact n + (n - k) * natFact n = (n + 1) * natFact n
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [← Nat.add_mul, hsum]

theorem fact_2p_eq_pow2_fact_oddDF : ∀ p, natFact (2 * p) = (2 ^ p) * natFact p * oddDF p
  | 0 => rfl
  | p + 1 => by
    have e2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [e2]
    change ((2 * p + 1) + 1) * ((2 * p + 1) * natFact (2 * p)) =
           2 ^ (p + 1) * ((p + 1) * natFact p) * ((2 * p + 1) * oddDF p)
    rw [Nat.pow_succ, fact_2p_eq_pow2_fact_oddDF p]
    generalize 2 ^ p = P2
    grind

theorem comb_oddDoubleFact_exact_identity (p r : Nat) (hr : r <= p) :
    natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r = natChoose p r * oddDF p := by
  have hden_pos : 0 < (2 ^ p) * (natFact r * natFact (p - r)) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (natFact_pos r) (natFact_pos (p - r)))
  have h1 := natChoose_fact_eq (2 * p) (2 * r) (by omega)
  have h2 := natChoose_fact_eq p r hr
  have hsub : 2 * p - 2 * r = 2 * (p - r) := by omega
  rw [hsub, fact_2p_eq_pow2_fact_oddDF r, fact_2p_eq_pow2_fact_oddDF (p - r),
      fact_2p_eq_pow2_fact_oddDF p] at h1
  have hpow : 2 ^ r * 2 ^ (p - r) = 2 ^ p := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hr]
  have hprod : ((2 ^ p) * (natFact r * natFact (p - r))) *
                 (natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r) =
               ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose p r * oddDF p) := by
    have hL : ((2 ^ p) * (natFact r * natFact (p - r))) *
                (natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r) =
              natChoose (2 * p) (2 * r) *
                (2 ^ r * natFact r * oddDF r * (2 ^ (p - r) * natFact (p - r) * oddDF (p - r))) := by
      rw [← hpow]
      generalize 2 ^ r = A
      generalize 2 ^ (p - r) = B
      grind
    have hR : ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose p r * oddDF p) =
              2 ^ p * natFact p * oddDF p := by
      rw [← h2]
      generalize 2 ^ p = P2
      grind
    rw [hL, h1, hR]
  exact Nat.eq_of_mul_eq_mul_left hden_pos hprod

theorem int_binomial_expand (x y : Int) :
    ∀ m : Nat, (x + y) ^ m = intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ j) (m + 1)
  | 0 => by simp [intFinSum, natChoose]
  | m + 1 => by
    rw [Int.pow_succ, int_binomial_expand x y m]
    have hmul : intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ j) (m + 1) * (x + y) =
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1) +
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) := by
      rw [Int.mul_add, ← intFinSum_mul_right, ← intFinSum_mul_right]
      congr 1
      · apply intFinSum_congr (m + 1)
        intro j hj
        have e : m + 1 - j = (m - j) + 1 := by omega
        rw [e, Int.pow_succ]
        generalize x ^ (m - j) = X
        generalize y ^ j = Y
        grind
      · apply intFinSum_congr (m + 1)
        intro j _
        rw [Int.pow_succ y j]
        generalize x ^ (m - j) = X
        generalize y ^ j = Y
        grind
    rw [hmul]
    have hshift : ∀ (f : Nat → Int) (k : Nat),
        intFinSum (fun j => f (j + 1)) k + f 0 = intFinSum f (k + 1) := by
      intro f k
      induction k with
      | zero => simp [intFinSum]
      | succ r ih =>
        change (intFinSum (fun j => f (j + 1)) r + f (r + 1)) + f 0 = intFinSum f (r + 1) + f (r + 1)
        omega
    have hsplitR : intFinSum (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 2) =
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1) +
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) := by
      have hR1 : intFinSum (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 2) =
          intFinSum (fun j => ((natChoose (m + 1) (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) + x ^ (m + 1) := by
        have hs := hshift (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1)
        rw [← hs]
        simp only [natChoose, Nat.sub_zero, Int.pow_zero, Int.mul_one]
        have h1 : ((1 : Nat) : Int) * x ^ (m + 1) = x ^ (m + 1) := Int.one_mul _
        rw [h1]
        congr 1
        apply intFinSum_congr (m + 1)
        intro j _
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub]
      rw [hR1]
      have hterm : intFinSum (fun j => ((natChoose (m + 1) (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) =
          intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) +
          intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) := by
        rw [← intFinSum_add]
        apply intFinSum_congr (m + 1)
        intro j _
        change (((natChoose m j + natChoose m (j + 1) : Nat) : Int)) * x ^ (m - j) * y ^ (j + 1) = _
        push_cast
        generalize x ^ (m - j) = X
        generalize y ^ (j + 1) = Y
        grind
      rw [hterm]
      have hshift2 : intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) + x ^ (m + 1) =
          intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1) := by
        have hlast : intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) =
            intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) m := by
          change intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) m +
              ((natChoose m (m + 1) : Nat) : Int) * x ^ (m - m) * y ^ (m + 1) = _
          rw [natChoose_succ_self m]
          simp
        rw [hlast]
        have hs2 := hshift (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) m
        rw [← hs2]
        simp only [natChoose, Nat.sub_zero, Int.pow_zero, Int.mul_one]
        have h1 : ((1 : Nat) : Int) * x ^ (m + 1) = x ^ (m + 1) := Int.one_mul _
        rw [h1]
        congr 1
        apply intFinSum_congr m
        intro j _
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub]
      omega
    rw [hsplitR]

theorem intFinSum_even_only (F : Nat → Int) :
    ∀ p : Nat, (∀ r, r < p → F (2 * r + 1) = 0) →
      intFinSum F (2 * p + 1) = intFinSum (fun r => F (2 * r)) (p + 1)
  | 0, _ => by simp [intFinSum]
  | p + 1, hodd => by
    have hL : intFinSum F (2 * (p + 1) + 1) =
        intFinSum F (2 * p + 1) + F (2 * p + 1) + F (2 * p + 2) := by
      have e : 2 * (p + 1) + 1 = ((2 * p + 1) + 1) + 1 := by omega
      rw [e]
      rfl
    have hR : intFinSum (fun r => F (2 * r)) (p + 1 + 1) =
        intFinSum (fun r => F (2 * r)) (p + 1) + F (2 * (p + 1)) := rfl
    rw [hL, hR, intFinSum_even_only F p (fun r hr => hodd r (by omega)), hodd p (by omega)]
    have e2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [e2]
    omega

private theorem int_neg_even_pow (u : Int) : ∀ j : Nat, (-u) ^ (2 * j) = u ^ (2 * j)
  | 0 => by simp
  | j + 1 => by
    have e2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [e2, Int.pow_add, Int.pow_add, int_neg_even_pow u j, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
    have hsq : (-u) * (-u) = u * u := by grind
    rw [hsq]

private theorem int_twoB_even_pow (B : Int) : ∀ j : Nat, (2 * B) ^ (2 * j) = (4 * (B * B)) ^ j
  | 0 => by simp
  | j + 1 => by
    have e2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [e2, Int.pow_add, Int.pow_succ (4 * (B * B)), int_twoB_even_pow B j, Int.pow_succ, Int.pow_one]
    have hsq : (2 * B) * (2 * B) = 4 * (B * B) := by grind
    rw [hsq]

theorem zq_symm_diff_moments (q : Nat) (Y : Nat → Int) (B : Int) (hB_nn : 0 <= B)
    (hY_bnd : ∀ r, r < q → -B <= Y r ∧ Y r <= B) :
    (∀ j : Nat, intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) q) q = 0) ∧
    (∀ j : Nat, intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j)) q) q <=
      ((q : Int) * (q : Int)) * ((4 * (B * B)) ^ j)) := by
  constructor
  · intro j
    have hneg_pow : ∀ u : Int, (-u) ^ (2 * j + 1) = -(u ^ (2 * j + 1)) := by
      intro u
      rw [Int.pow_succ, Int.pow_succ, int_neg_even_pow u j]
      generalize u ^ (2 * j) = U
      grind
    have hsw : intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) q) q =
               - intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) q) q := by
      have h1 : ∀ s r, (Y r - Y s) ^ (2 * j + 1) = - ((Y s - Y r) ^ (2 * j + 1)) := fun s r => by
        have hsub : Y r - Y s = -(Y s - Y r) := by omega
        rw [hsub, hneg_pow]
      calc intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) q) q
          = intFinSum (fun s => intFinSum (fun r => (Y r - Y s) ^ (2 * j + 1)) q) q :=
              intFinSum_swap _ q q
        _ = intFinSum (fun s => intFinSum (fun r => - ((Y s - Y r) ^ (2 * j + 1))) q) q :=
              intFinSum_congr q (fun s _ => intFinSum_congr q (fun r _ => h1 s r))
        _ = intFinSum (fun s => - intFinSum (fun r => (Y s - Y r) ^ (2 * j + 1)) q) q :=
              intFinSum_congr q (fun s _ => intFinSum_neg _ q)
        _ = - intFinSum (fun s => intFinSum (fun r => (Y s - Y r) ^ (2 * j + 1)) q) q :=
              intFinSum_neg _ q
    omega
  · intro j
    have hpt : ∀ r s, r < q → s < q → (Y r - Y s) ^ (2 * j) <= (4 * (B * B)) ^ j := by
      intro r s hr hs
      have h1 := hY_bnd r hr
      have h2 := hY_bnd s hs
      have hsq : (Y r - Y s) * (Y r - Y s) <= (2 * B) * (2 * B) := by
        match Int.le_total 0 (Y r - Y s) with
        | Or.inl h =>
          exact Int.mul_le_mul (by omega : Y r - Y s <= 2 * B) (by omega : Y r - Y s <= 2 * B) h (by omega)
        | Or.inr h =>
          have hn : 0 <= -(Y r - Y s) := by omega
          have hm := Int.mul_le_mul (by omega : -(Y r - Y s) <= 2 * B) (by omega : -(Y r - Y s) <= 2 * B) hn (by omega)
          have he : (-(Y r - Y s)) * (-(Y r - Y s)) = (Y r - Y s) * (Y r - Y s) := by grind
          omega
      have hmp := int_even_pow_mono_sq hsq j
      rw [int_twoB_even_pow B j] at hmp
      exact hmp
    have hm := intFinSum_mono q (fun r hr => intFinSum_mono q (fun s hs => hpt r s hr hs))
    rw [intFinSum_congr q (fun _ _ => intFinSum_const _ q), intFinSum_const, ← Int.mul_assoc] at hm
    exact hm

def S_coordQ (q : Nat) (g : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | d + 1, v => g 0 (v % q) + S_coordQ q (fun j => g (j + 1)) d (v / q)

private theorem khin_step_rearrange_lhs (c2 qd od1 p1 q2 p2 : Int) :
    c2 * (qd * od1 * p1 * (q2 * p2)) = (c2 * od1) * (q2 * qd * p1 * p2) := by
  grind

private theorem khin_step_rearrange_rhs (c1 odp q2 qd p1 p2 : Int) :
    (c1 * odp) * (q2 * qd * p1 * p2) = q2 * qd * odp * (c1 * p1 * p2) := by
  grind

/-- **MAIN THEOREM 2 (UNIVERSAL ALL-`q`, ALL-`p` PURE-`Int` KHINTCHINE / SUB-GAUSSIAN BOUND ON `(Z/qZ)^d`)**:
    For EVERY `q >= 1`, EVERY `d : Nat`, EVERY zero-sum bounded coordinate family `-B <= g j r <= B`,
    and EVERY `p : Nat`:
      `∑_{v < q^d} (S_coordQ q g d v)^(2*p) <= q^d * oddDF p * (4 * d * B^2)^p`. -/
theorem zq_khintchine_subgaussian_all_q_all_p (q : Nat) (hq : 0 < q) (B : Int) (hB_nn : 0 <= B) :
    ∀ d : Nat, ∀ g : Nat → Nat → Int,
      (∀ j, j < d → intFinSum (g j) q = 0) →
      (∀ j r, j < d → r < q → -B <= g j r ∧ g j r <= B) →
      ∀ p : Nat,
        intFinSum (fun v => (S_coordQ q g d v) ^ (2 * p)) (q ^ d) <=
        ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)
  | 0, g, _, _, p => by
    cases p with
    | zero => simp [intFinSum, S_coordQ, oddDF]
    | succ k =>
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      simp [intFinSum, S_coordQ, e, Int.pow_succ]
  | d + 1, g, hzero, hbnd, p => by
    let g' : Nat → Nat → Int := fun j => g (j + 1)
    have hsplit : ∀ r u, r < q → S_coordQ q g (d + 1) (r + q * u) = S_coordQ q g' d u + g 0 r := by
      intro r u hr
      change g 0 ((r + q * u) % q) + S_coordQ q g' d ((r + q * u) / q) = S_coordQ q g' d u + g 0 r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt hr, Nat.zero_add]
      omega
    have hstart :
        intFinSum (fun v => (S_coordQ q g (d + 1) v) ^ (2 * p)) (q ^ (d + 1)) =
        intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d) := by
      rw [Nat.pow_succ q d, Nat.mul_comm (q ^ d) q, intFinSum_baseq_split]
      rw [intFinSum_congr q (fun r hr => intFinSum_congr (q ^ d) (fun u _ => by rw [hsplit r u hr])),
          intFinSum_swap]
    rw [hstart]
    have hq_le :
        (q : Int) * intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d) <=
        intFinSum (fun u => intFinSum (fun r => intFinSum (fun s =>
          (S_coordQ q g' d u + (g 0 r - g 0 s)) ^ (2 * p)) q) q) (q ^ d) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (q ^ d)
      intro u _
      rw [← intFinSum_mul_left]
      apply intFinSum_mono q
      intro r _
      have hj := zq_symmetrization_jensen_all_p q (S_coordQ q g' d u) (g 0) (hzero 0 (by omega)) r p
      have he : ∀ s, S_coordQ q g' d u + g 0 r - g 0 s = S_coordQ q g' d u + (g 0 r - g 0 s) :=
        fun _ => by omega
      rw [intFinSum_congr q (fun s _ => by rw [he s])] at hj
      exact hj
    have hsymm := zq_symm_diff_moments q (g 0) B hB_nn (fun r hr => hbnd 0 r (by omega) hr)
    have hexp_u : ∀ u, u < q ^ d →
        intFinSum (fun r => intFinSum (fun s => (S_coordQ q g' d u + (g 0 r - g 0 s)) ^ (2 * p)) q) q =
        intFinSum (fun r' => ((natChoose (2 * p) (2 * r') : Nat) : Int) *
          (S_coordQ q g' d u) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q) (p + 1) := by
      intro u _
      rw [intFinSum_congr q (fun r _ => intFinSum_congr q (fun s _ =>
            int_binomial_expand (S_coordQ q g' d u) (g 0 r - g 0 s) (2 * p)))]
      rw [intFinSum_congr q (fun r _ => intFinSum_swap _ q (2 * p + 1)), intFinSum_swap]
      have hfactor : ∀ j, j < 2 * p + 1 →
          intFinSum (fun r => intFinSum (fun s => ((natChoose (2 * p) j : Nat) : Int) *
            (S_coordQ q g' d u) ^ (2 * p - j) * (g 0 r - g 0 s) ^ j) q) q =
          ((natChoose (2 * p) j : Nat) : Int) * (S_coordQ q g' d u) ^ (2 * p - j) *
            intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ j) q) q := by
        intro j _
        rw [intFinSum_congr q (fun r _ => intFinSum_mul_left _ _ q), intFinSum_mul_left]
      rw [intFinSum_congr (2 * p + 1) hfactor,
          intFinSum_even_only _ p (fun r' _ => by rw [hsymm.1 r', Int.mul_zero])]
      apply intFinSum_congr (p + 1)
      intro r' hr'
      have hs : 2 * p - 2 * r' = 2 * (p - r') := by omega
      rw [hs]
    have hq_le2 :
        (q : Int) * intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d) <=
        intFinSum (fun r' => intFinSum (fun u => ((natChoose (2 * p) (2 * r') : Nat) : Int) *
          (S_coordQ q g' d u) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q) (q ^ d)) (p + 1) := by
      have hsw_rhs := intFinSum_swap
        (fun u r' => ((natChoose (2 * p) (2 * r') : Nat) : Int) *
          (S_coordQ q g' d u) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q)
        (q ^ d) (p + 1)
      rw [← hsw_rhs, ← intFinSum_congr (q ^ d) hexp_u]
      exact hq_le
    have hterm_le : ∀ r', r' < p + 1 →
        intFinSum (fun u => ((natChoose (2 * p) (2 * r') : Nat) : Int) *
          (S_coordQ q g' d u) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q) (q ^ d) <=
        ((q : Int) * (q : Int)) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
          (((natChoose p r' : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ (p - r')) *
            ((4 * (B * B)) ^ r')) := by
      intro r' hr'
      have hrp : r' <= p := by omega
      rw [intFinSum_mul_right, intFinSum_mul_left]
      have hih := zq_khintchine_subgaussian_all_q_all_p q hq B hB_nn d g'
        (fun j hj => hzero (j + 1) (by omega))
        (fun j r hj hr => hbnd (j + 1) r (by omega) hr) (p - r')
      have hmom := hsymm.2 r'
      have hmom_nn : 0 <= intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q :=
        intFinSum_nonneg q (fun _ _ => intFinSum_nonneg q (fun _ _ => int_even_pow_nonneg _ r'))
      have h4B_nn : (0 : Int) <= (4 * (B * B)) ^ r' :=
        Int.pow_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg B))
      have h4dB_nn : (0 : Int) <= (4 * (d : Int) * (B * B)) ^ (p - r') :=
        Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg B))
      have hm1 := Int.mul_le_mul hih hmom hmom_nn
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h4dB_nn)
      have hm2 := Int.mul_le_mul_of_nonneg_left hm1
        (by omega : (0 : Int) <= ((natChoose (2 * p) (2 * r') : Nat) : Int))
      have hod1 : (1 : Int) <= ((oddDF r' : Nat) : Int) := Int.ofNat_le.mpr (oddDF_pos r')
      have hid := congrArg (fun u : Nat => (u : Int)) (comb_oddDoubleFact_exact_identity p r' hrp)
      push_cast at hid
      have hcomb_le : ((natChoose (2 * p) (2 * r') : Nat) : Int) * ((oddDF (p - r') : Nat) : Int) <=
                      ((natChoose p r' : Nat) : Int) * ((oddDF p : Nat) : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hod1
          (Int.mul_nonneg (by omega : (0 : Int) <= ((natChoose (2 * p) (2 * r') : Nat) : Int))
                          (by omega : (0 : Int) <= ((oddDF (p - r') : Nat) : Int)))
        omega
      have hpos_rest : 0 <= ((q : Int) * (q : Int)) * ((q ^ d : Nat) : Int) *
          ((4 * (d : Int) * (B * B)) ^ (p - r')) * ((4 * (B * B)) ^ r') :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg (q : Int)) (by omega)) h4dB_nn) h4B_nn
      have hm3 := Int.mul_le_mul_of_nonneg_right hcomb_le hpos_rest
      rw [khin_step_rearrange_lhs] at hm2
      rw [khin_step_rearrange_rhs ((natChoose p r' : Nat) : Int) ((oddDF p : Nat) : Int)] at hm3
      have hmul_assoc :
          ((natChoose (2 * p) (2 * r') : Nat) : Int) *
            intFinSum (fun u => (S_coordQ q g' d u) ^ (2 * (p - r'))) (q ^ d) *
            intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q =
          ((natChoose (2 * p) (2 * r') : Nat) : Int) *
            (intFinSum (fun u => (S_coordQ q g' d u) ^ (2 * (p - r'))) (q ^ d) *
              intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) q) q) :=
        Int.mul_assoc _ _ _
      rw [hmul_assoc]
      exact Int.le_trans hm2 hm3
    have hsum_all := intFinSum_mono (p + 1) hterm_le
    rw [intFinSum_mul_left, ← int_binomial_expand (4 * (d : Int) * (B * B)) (4 * (B * B)) p] at hsum_all
    have hadd_d : 4 * (d : Int) * (B * B) + 4 * (B * B) = 4 * ((d + 1 : Nat) : Int) * (B * B) := by
      push_cast
      grind
    rw [hadd_d] at hsum_all
    have hqd : ((q ^ (d + 1) : Nat) : Int) = (q : Int) * ((q ^ d : Nat) : Int) := by
      rw [Nat.pow_succ]
      push_cast
      exact Int.mul_comm _ _
    have hq_pos : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
    have hcomb_eq :
        ((q : Int) * (q : Int)) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
          ((4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p) =
        (q : Int) * (((q ^ (d + 1) : Nat) : Int) * ((oddDF p : Nat) : Int) *
          ((4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p)) := by
      rw [hqd]
      generalize (4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p = P
      grind
    have hcomb :
        (q : Int) * intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d) <=
        (q : Int) * (((q ^ (d + 1) : Nat) : Int) * ((oddDF p : Nat) : Int) *
          ((4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p)) := by
      rw [← hcomb_eq]
      exact Int.le_trans hq_le2 hsum_all
    by_cases hle :
        intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d) <=
        ((q ^ (d + 1) : Nat) : Int) * ((oddDF p : Nat) : Int) *
          ((4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p)
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega :
          ((q ^ (d + 1) : Nat) : Int) * ((oddDF p : Nat) : Int) *
            ((4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p) <
          intFinSum (fun u => intFinSum (fun r => (S_coordQ q g' d u + g 0 r) ^ (2 * p)) q) (q ^ d))
        hq_pos
      omega

/-! ### Part 3: THEOREM 3 — UNIVERSAL ALL-`q` WEIGHTED `2^k`-HÖLDER, CHANG THEOREM & `F_7^d` SPECIALIZATION -/

theorem int_weighted_pow2_holder_all_k (M : Nat) (m : Nat → Int) (C : Int)
    (hm_nn : ∀ i, i < M → 0 <= m i) (hm_ub : ∀ i, i < M → m i <= C) :
    ∀ k : Nat, 1 <= k → ∀ S : Nat → Int,
      (intFinSum (fun i => m i * S i) M) ^ (2 ^ k) <=
      C * (intFinSum m M) ^ (2 ^ k - 1) * intFinSum (fun i => (S i) ^ (2 ^ k)) M
  | 0, hk, _ => by omega
  | 1, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    rw [intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * S i) = m i * S i),
        intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * 1) = m i)] at hcs
    have hC : intFinSum (fun i => m i * (S i * S i)) M <= C * intFinSum (fun i => S i * S i) M := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono M
      intro i hi
      exact Int.mul_le_mul_of_nonneg_right (hm_ub i hi) (int_sq_nonneg (S i))
    have hprod := Int.mul_le_mul_of_nonneg_left hC (intFinSum_nonneg M hm_nn)
    have hpow2 : ∀ u : Int, u ^ (2 ^ 1) = u * u := fun u => by simp [Int.pow_succ]
    have he1 : 2 ^ 1 - 1 = 1 := rfl
    rw [hpow2, intFinSum_congr M (fun i _ => hpow2 (S i)), he1, Int.pow_one]
    have hle := Int.le_trans hcs hprod
    have hre : intFinSum m M * (C * intFinSum (fun i => S i * S i) M) =
               C * intFinSum m M * intFinSum (fun i => S i * S i) M := by grind
    rw [hre] at hle
    exact hle
  | k + 2, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    rw [intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * S i) = m i * S i),
        intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * 1) = m i)] at hcs
    have hpow_step := int_pow_mono_nonneg (int_sq_nonneg _) hcs (2 ^ (k + 1))
    have hih := int_weighted_pow2_holder_all_k M m C hm_nn hm_ub (k + 1) (by omega) (fun i => S i * S i)
    have hL : (intFinSum (fun i => m i * S i) M * intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 1)) =
              (intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 2)) := by
      have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [he, int_pow_mul_aux]
      simp [Int.pow_succ]
    rw [hL, int_mul_pow_aux] at hpow_step
    have hcomb := Int.le_trans hpow_step
      (Int.mul_le_mul_of_nonneg_left hih (Int.pow_nonneg (intFinSum_nonneg M hm_nn)))
    have hexp_m : (intFinSum m M) ^ (2 ^ (k + 1)) * (intFinSum m M) ^ (2 ^ (k + 1) - 1) =
                  (intFinSum m M) ^ (2 ^ (k + 2) - 1) := by
      rw [← Int.pow_add]
      congr 1
      have hp : 1 <= 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2k : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
      omega
    have hS_pow : intFinSum (fun i => (S i * S i) ^ (2 ^ (k + 1))) M =
                  intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M := by
      apply intFinSum_congr M
      intro i _
      have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [he, int_pow_mul_aux]
      simp [Int.pow_succ]
    rw [hS_pow] at hcomb
    have hre :
        (intFinSum m M) ^ (2 ^ (k + 1)) *
          (C * (intFinSum m M) ^ (2 ^ (k + 1) - 1) * intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M) =
        C * ((intFinSum m M) ^ (2 ^ (k + 1)) * (intFinSum m M) ^ (2 ^ (k + 1) - 1)) *
          intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M := by
      generalize (intFinSum m M) ^ (2 ^ (k + 1)) = A
      generalize (intFinSum m M) ^ (2 ^ (k + 1) - 1) = B
      generalize intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M = T
      grind
    rw [hre, hexp_m] at hcomb
    exact hcomb

/-- **MAIN THEOREM 3A (UNIVERSAL ALL-`q` PURE-`Int` CHANG'S THEOREM ON `(Z/qZ)^d`)**:
    For EVERY modulus `q >= 1` (`q = 3, 5, 7, ...`), EVERY `d >= 1`, EVERY `k >= 1` (`p := 2^(k - 1)`):
      (a) Moment bound: `Δ^(2*p) <= C * MA^(2*p - 1) * q^d * oddDF p * (4 * d * B^2)^p`
      (b) Polylog codimension cap (when `d * η_num * MA <= Δ`, `C * q^d <= K * MA`, `K <= 2^p`):
            `(d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B)`. -/
theorem m04_all_q_chang_polylog_linear_cap (q d k : Nat) (hq : 0 < q) (hd : 1 <= d) (hk : 1 <= k)
    (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int)
    (hC_nn : 0 <= C) (hB_nn : 0 <= B) (hη_nn : 0 <= η_num)
    (hm_nn : ∀ v, v < q ^ d → 0 <= m v) (hm_ub : ∀ v, v < q ^ d → m v <= C)
    (hMA_pos : 0 < intFinSum m (q ^ d))
    (hzero : ∀ j, j < d → intFinSum (g j) q = 0)
    (hbnd : ∀ j r, j < d → r < q → -B <= g j r ∧ g j r <= B)
    (hΔ_lb : (d : Int) * η_num * intFinSum m (q ^ d) <= Δ)
    (hcorr : Δ <= intFinSum (fun v => m v * S_coordQ q g d v) (q ^ d))
    (hdens : C * ((q ^ d : Nat) : Int) <= K * intFinSum m (q ^ d))
    (hK_pow : K <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int)) :
    let p := 2 ^ (k - 1)
    let MA := intFinSum m (q ^ d)
    Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
      ((4 * (d : Int) * (B * B)) ^ p) ∧
    (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) := by
  intro p MA
  have hp : 1 <= p := Nat.one_le_pow _ _ (by omega)
  have h2p : 2 * p = 2 ^ k := by
    unfold p
    cases k with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  have hΔ_nn : 0 <= Δ :=
    Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega) hη_nn) (Int.le_of_lt hMA_pos)) hΔ_lb
  have hchang :
      Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
        ((4 * (d : Int) * (B * B)) ^ p) := by
    have hpowΔ := int_pow_mono_nonneg hΔ_nn hcorr (2 * p)
    have hhold := int_weighted_pow2_holder_all_k (q ^ d) m C hm_nn hm_ub k hk (S_coordQ q g d)
    rw [← h2p] at hhold
    have hkhin := zq_khintchine_subgaussian_all_q_all_p q hq B hB_nn d g hzero hbnd p
    have hm := Int.mul_le_mul_of_nonneg_left hkhin
      (Int.mul_nonneg hC_nn (Int.pow_nonneg (m := 2 * p - 1) (Int.le_of_lt hMA_pos)))
    have hstep := Int.le_trans (Int.le_trans hpowΔ hhold) hm
    have hre :
        C * MA ^ (2 * p - 1) *
          (((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) =
        C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
          ((4 * (d : Int) * (B * B)) ^ p) := by
      generalize MA ^ (2 * p - 1) = X
      generalize (4 * (d : Int) * (B * B)) ^ p = Y
      grind
    rw [hre] at hstep
    exact hstep
  refine ⟨hchang, ?_⟩
  have hd_pos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr (by omega)
  have hp_pos : (0 : Int) < (p : Int) := Int.natCast_pos.mpr (by omega)
  have hLHS_nn : 0 <= (d : Int) * η_num * MA :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd_pos) hη_nn) (Int.le_of_lt hMA_pos)
  have h1 := Int.le_trans (int_pow_mono_nonneg hLHS_nn hΔ_lb (2 * p)) hchang
  have hK_le : C * ((q ^ d : Nat) : Int) <= ((2 ^ p : Nat) : Int) * MA :=
    Int.le_trans hdens (Int.mul_le_mul_of_nonneg_right hK_pow (Int.le_of_lt hMA_pos))
  have hod_le : ((oddDF p : Nat) : Int) <= (2 * (p : Int)) ^ p := by
    have h := Int.ofNat_le.mpr (oddDF_le_two_p_pow_p p hp)
    push_cast at h
    exact h
  have hrest_nn : 0 <= MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hMA_pos)) (by omega))
      (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) (int_sq_nonneg B)))
  have h2 :
      C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) <=
      ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
    have hre1 :
        C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) =
        (C * ((q ^ d : Nat) : Int)) * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) := by
      generalize MA ^ (2 * p - 1) = X
      generalize (4 * (d : Int) * (B * B)) ^ p = Y
      grind
    rw [hre1]
    have ha := Int.mul_le_mul_of_nonneg_right hK_le hrest_nn
    have hMA_exp : MA * MA ^ (2 * p - 1) = MA ^ (2 * p) := by
      have e : 2 * p = (2 * p - 1) + 1 := by omega
      rw [e, Int.pow_succ]
      exact Int.mul_comm _ _
    have hb :
        ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) <=
        ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
      have hre2 :
          ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) =
          (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((oddDF p : Nat) : Int) := by
        rw [← hMA_exp]
        generalize MA ^ (2 * p - 1) = X
        generalize (4 * (d : Int) * (B * B)) ^ p = Y
        grind
      have hre3 :
          ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
          (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((2 * (p : Int)) ^ p) := by
        generalize MA ^ (2 * p) = X
        generalize (2 * (p : Int)) ^ p = Z
        generalize (4 * (d : Int) * (B * B)) ^ p = Y
        grind
      rw [hre2, hre3]
      exact Int.mul_le_mul_of_nonneg_left hod_le
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (2 ^ p)) (Int.pow_nonneg (Int.le_of_lt hMA_pos)))
          (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) (int_sq_nonneg B))))
    exact Int.le_trans ha hb
  have h3 := Int.le_trans h1 h2
  have hL_rew :
      ((d : Int) * η_num * MA) ^ (2 * p) =
      (MA ^ (2 * p) * (d : Int) ^ p) * ((d : Int) * (η_num * η_num)) ^ p := by
    have hsq : ((d : Int) * η_num * MA) ^ (2 * p) =
        (((d : Int) * η_num * MA) * ((d : Int) * η_num * MA)) ^ p := by
      rw [int_pow_mul_aux]
      simp [Int.pow_succ]
    have hma2 : MA ^ (2 * p) = (MA * MA) ^ p := by
      rw [int_pow_mul_aux]
      simp [Int.pow_succ]
    rw [hsq, hma2, ← int_mul_pow_aux, ← int_mul_pow_aux]
    congr 1
    grind
  have hR_rew :
      ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
      (MA ^ (2 * p) * (d : Int) ^ p) * (16 * (p : Int) * (B * B)) ^ p := by
    have h2p' : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by
      push_cast
      rfl
    rw [h2p']
    have hprod1 :
        (2 : Int) ^ p * ((2 * (p : Int)) ^ p * (4 * (d : Int) * (B * B)) ^ p) =
        ((d : Int) * (16 * (p : Int) * (B * B))) ^ p := by
      rw [← int_mul_pow_aux, ← int_mul_pow_aux]
      congr 1
      grind
    rw [int_mul_pow_aux (d : Int) (16 * (p : Int) * (B * B)) p] at hprod1
    have hre :
        (2 : Int) ^ p * MA ^ (2 * p) * ((2 * (p : Int)) ^ p * (4 * (d : Int) * (B * B)) ^ p) =
        MA ^ (2 * p) * ((2 : Int) ^ p * ((2 * (p : Int)) ^ p * (4 * (d : Int) * (B * B)) ^ p)) := by
      generalize (2 : Int) ^ p = P2
      generalize MA ^ (2 * p) = PM
      generalize (2 * (p : Int)) ^ p = PP
      generalize (4 * (d : Int) * (B * B)) ^ p = PB
      grind
    rw [hre, hprod1]
    exact (Int.mul_assoc _ _ _).symm
  rw [hL_rew, hR_rew] at h3
  have hpos_fac : 0 < MA ^ (2 * p) * (d : Int) ^ p :=
    Int.mul_pos (int_pow_pos_aux hMA_pos (2 * p)) (int_pow_pos_aux hd_pos p)
  have hpow_le : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p := by
    by_cases hle : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega : (16 * (p : Int) * (B * B)) ^ p < ((d : Int) * (η_num * η_num)) ^ p) hpos_fac
      omega
  by_cases hfin : (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B)
  · exact hfin
  · exfalso
    have hR_nn : 0 <= 16 * (p : Int) * (B * B) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hp_pos)) (int_sq_nonneg B)
    have hlt := int_pow_strict_mono_nonneg hR_nn
      (by omega : 16 * (p : Int) * (B * B) < (d : Int) * (η_num * η_num)) p hp
    omega

/-- **MAIN THEOREM 3B (`M04` `F_7^d` SPECIALIZATION COROLLARY)**:
    Instantiates `m04_all_q_chang_polylog_linear_cap` at `q = 7`. -/
theorem m04_f7d_chang_polylog_codim_cap (d k : Nat) (hd : 1 <= d) (hk : 1 <= k)
    (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int)
    (hC_nn : 0 <= C) (hB_nn : 0 <= B) (hη_nn : 0 <= η_num)
    (hm_nn : ∀ v, v < 7 ^ d → 0 <= m v) (hm_ub : ∀ v, v < 7 ^ d → m v <= C)
    (hMA_pos : 0 < intFinSum m (7 ^ d))
    (hzero : ∀ j, j < d → intFinSum (g j) 7 = 0)
    (hbnd : ∀ j r, j < d → r < 7 → -B <= g j r ∧ g j r <= B)
    (hΔ_lb : (d : Int) * η_num * intFinSum m (7 ^ d) <= Δ)
    (hcorr : Δ <= intFinSum (fun v => m v * S_coordQ 7 g d v) (7 ^ d))
    (hdens : C * ((7 ^ d : Nat) : Int) <= K * intFinSum m (7 ^ d))
    (hK_pow : K <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int)) :
    (d : Int) * (η_num * η_num) <= 16 * ((2 ^ (k - 1) : Nat) : Int) * (B * B) :=
  (m04_all_q_chang_polylog_linear_cap 7 d k (by omega) hd hk m g C K B η_num Δ
    hC_nn hB_nn hη_nn hm_nn hm_ub hMA_pos hzero hbnd hΔ_lb hcorr hdens hK_pow).2

/-! ### Part 4: Supplementary Audit Sharpness & Joint-Satisfiability (Non-Vacuity) Checks -/

/-- Exact `p = 0` sharpness of `zq_khintchine_subgaussian_all_q_all_p`: both sides equal `(q ^ d : Int)`. -/
theorem zq_khintchine_subgaussian_p0_sharp (q d : Nat) (g : Nat → Nat → Int) (B : Int) :
    intFinSum (fun v => (S_coordQ q g d v) ^ (2 * 0)) (q ^ d) =
    ((q ^ d : Nat) : Int) * ((oddDF 0 : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ 0) := by
  simp [intFinSum_const, oddDF]

/-- All-`(q, d, k)` joint satisfiability (non-vacuity) witness for `m04_all_q_chang_polylog_linear_cap`:
    for every `q >= 1`, `d >= 1`, `k >= 1`, all hypotheses are jointly satisfied and yield both bounds. -/
theorem nonvacuity_m04_all_q_chang_all_qdk (q d k : Nat) (hq : 0 < q) (hd : 1 <= d) (hk : 1 <= k) :
    ∃ (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int),
      0 <= C ∧ 0 <= B ∧ 0 <= η_num ∧
      (∀ v, v < q ^ d → 0 <= m v) ∧ (∀ v, v < q ^ d → m v <= C) ∧
      0 < intFinSum m (q ^ d) ∧
      (∀ j, j < d → intFinSum (g j) q = 0) ∧
      (∀ j r, j < d → r < q → -B <= g j r ∧ g j r <= B) ∧
      (d : Int) * η_num * intFinSum m (q ^ d) <= Δ ∧
      Δ <= intFinSum (fun v => m v * S_coordQ q g d v) (q ^ d) ∧
      C * ((q ^ d : Nat) : Int) <= K * intFinSum m (q ^ d) ∧
      K <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int) ∧
      Δ ^ (2 * 2 ^ (k - 1)) <=
        C * (intFinSum m (q ^ d)) ^ (2 * 2 ^ (k - 1) - 1) * ((q ^ d : Nat) : Int) *
          ((oddDF (2 ^ (k - 1)) : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ (2 ^ (k - 1))) ∧
      (d : Int) * (η_num * η_num) <= 16 * ((2 ^ (k - 1) : Nat) : Int) * (B * B) := by
  refine ⟨fun _ => 1, fun _ _ => 0, 1, 1, 0, 0, 0, ?_⟩
  have hMA : intFinSum (fun _ => (1 : Int)) (q ^ d) = ((q ^ d : Nat) : Int) := by
    rw [intFinSum_const, Int.mul_one]
  have hqd_pos : (0 : Int) < ((q ^ d : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos hq)
  have hS0 : ∀ d' v, S_coordQ q (fun _ _ => (0 : Int)) d' v = 0 := by
    intro d'
    induction d' with
    | zero => intro _; rfl
    | succ r ih =>
      intro v
      simp [S_coordQ, ih (v / q)]
  have hcorr0 : intFinSum (fun v => (1 : Int) * S_coordQ q (fun _ _ => 0) d v) (q ^ d) = 0 := by
    rw [intFinSum_congr (q ^ d) (fun v _ => by rw [hS0 d v, Int.mul_zero]), intFinSum_zero]
  have hK : (1 : Int) <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.one_le_pow _ _ (by omega))
  have hres := m04_all_q_chang_polylog_linear_cap q d k hq hd hk
    (fun _ => 1) (fun _ _ => 0) 1 1 0 0 0
    (by omega) (by omega) (by omega)
    (fun _ _ => by omega) (fun _ _ => by omega)
    (by rw [hMA]; exact hqd_pos)
    (fun _ _ => intFinSum_zero q)
    (fun _ _ _ _ => by omega)
    (by simp)
    (by rw [hcorr0]; exact Int.le_refl 0)
    (by rw [hMA]; exact Int.le_refl _)
    hK
  exact ⟨by omega, by omega, by omega, fun _ _ => by dsimp only; omega, fun _ _ => by dsimp only; omega,
    by rw [hMA]; exact hqd_pos, fun _ _ => intFinSum_zero q, fun _ _ _ _ => by dsimp only; omega,
    by simp, by rw [hcorr0]; exact Int.le_refl 0, by rw [hMA]; exact Int.le_refl _,
    hK, hres.1, hres.2⟩

/-- Concrete strictly-positive-correlation (`η_num = 1 > 0`, `Δ = 4 > 0`) non-vacuity witness
    on `F_7^1` (`q = 7, d = 1, k = 1, C = 1, K = 2, B = 2, MA = 4`) for
    `m04_f7d_chang_polylog_codim_cap`. -/
theorem nonvacuity_m04_f7d_chang_positive_correlation :
    ∃ (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int),
      0 < η_num ∧ 0 < Δ ∧ 0 <= C ∧ 0 <= B ∧ 0 <= η_num ∧
      (∀ v, v < 7 ^ 1 → 0 <= m v) ∧ (∀ v, v < 7 ^ 1 → m v <= C) ∧
      0 < intFinSum m (7 ^ 1) ∧
      (∀ j, j < 1 → intFinSum (g j) 7 = 0) ∧
      (∀ j r, j < 1 → r < 7 → -B <= g j r ∧ g j r <= B) ∧
      (1 : Int) * η_num * intFinSum m (7 ^ 1) <= Δ ∧
      Δ <= intFinSum (fun v => m v * S_coordQ 7 g 1 v) (7 ^ 1) ∧
      C * ((7 ^ 1 : Nat) : Int) <= K * intFinSum m (7 ^ 1) ∧
      K <= ((2 ^ (2 ^ (1 - 1)) : Nat) : Int) ∧
      (1 : Int) * (η_num * η_num) <= 16 * ((2 ^ (1 - 1) : Nat) : Int) * (B * B) := by
  let m : Nat → Int := fun v => if v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 then 1 else 0
  let g : Nat → Nat → Int := fun _ r =>
    if r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 then 1
    else if r = 1 ∨ r = 5 then -2
    else 0
  have hm_nn : ∀ v, v < 7 ^ 1 → 0 <= m v := by
    intro v _
    dsimp only [m]
    split <;> omega
  have hm_ub : ∀ v, v < 7 ^ 1 → m v <= 1 := by
    intro v _
    dsimp only [m]
    split <;> omega
  have hMA : intFinSum m (7 ^ 1) = 4 := by decide
  have hzero : ∀ j, j < 1 → intFinSum (g j) 7 = 0 := by
    intro j _
    change intFinSum (g j) 7 = 0
    decide
  have hbnd : ∀ j r, j < 1 → r < 7 → -2 <= g j r ∧ g j r <= 2 := by
    intro j r _ _
    dsimp only [g]
    split
    · omega
    · split <;> omega
  have hcorr_eq : intFinSum (fun v => m v * S_coordQ 7 g 1 v) (7 ^ 1) = 4 := by decide
  have hcap := m04_f7d_chang_polylog_codim_cap 1 1 (by omega) (by omega) m g 1 2 2 1 4
    (by omega) (by omega) (by omega) hm_nn hm_ub
    (by rw [hMA]; omega) hzero hbnd
    (by rw [hMA]; omega)
    (by rw [hcorr_eq]; omega)
    (by rw [hMA]; omega)
    (by decide)
  exact ⟨m, g, 1, 2, 2, 1, 4, by omega, by omega, by omega, by omega, by omega,
    hm_nn, hm_ub, by rw [hMA]; omega, hzero, hbnd,
    by rw [hMA]; omega, by rw [hcorr_eq]; omega, by rw [hMA]; omega, by decide, hcap⟩

end Erdos142.M04AllQKhintchineChang
