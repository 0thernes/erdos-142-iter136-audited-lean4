set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M123 — Pure-`Int` All-`p` Khintchine & Chang Dissociated-Set Dimension Bound on `F_5^d`

- **Original atlas filename:** `M03_2D_ChangDissociated_PolylogCodimCore.lean`
- **Namespace:** `Erdos142.M03_2D_ChangDissociated`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic and elaboration issues: `intFinSum_swap` zero-case
rewriting, single-line `;` tactic sequencing after `by omega` / `by grind` / `by simp`,
the `Int.le_total 1 S` edge case and missing `change` in `int_weighted_cs_1d`,
`grind` ring-term saturation on powers in `int_even_pow_tangent_convex` and
`int_weighted_pow2_holder_all_k`, an under-generalized inductive hypothesis for
`natChoose m (m + 1) = 0`, `Nat.cast_zero` / `Int.mul_pow` core naming, unguided
`Nat.pow_succ` / `Nat.mul_comm` rewriting in `f5_khintchine_subgaussian_all_p`, and
implicit type annotations in `f5_symm_diff_moments`. No mathematical defects were found
in any of the 27 original theorem statements. All 27 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
supplementary sharpness (`f5_khintchine_subgaussian_p0_sharp`) and all-dimension /
all-exponent non-vacuity (`nonvacuity_m03_chang_dissociated_dimension_bound_all_k`)
theorems.

**Exact formal boundary:** This module machine-checks elementary integer finite-sum
identities (including base-5 splitting), exact weighted 1D Cauchy–Schwarz over `Int`,
even-power tangent convexity `b^(2p+2) + (2p+2) b^(2p+1) (a - b) <= a^(2p+2)`,
`F_5` symmetrization Jensen for zero-sum 5-tuples, the exact binomial / odd double
factorial identity `C(2p, 2r) * (2(p-r)-1)!! * (2r-1)!! = C(p, r) * (2p-1)!!`,
integer binomial expansion, symmetric-difference moments on `F_5`, the all-`p`,
all-`d` Khintchine / sub-Gaussian moment inequality on `F_5^d`, weighted `2^k`-Hölder
for all `k >= 1`, and the resulting pure-`Int` Chang dissociated-set dimension bound
`Δ^(2p) <= C * M_A^(2p - 1) * 5^d * oddDF p * (4 * d * B^2)^p` (`p = 2^(k-1)`).
It does not formalize Fourier/dissociated-spectrum extraction on `F_5^n`, Sanders's
polylogarithmic Bogolyubov-Ruzsa theorem, inverse `U^3` theory, or any density bound
for 4-AP-free sets.
-/

namespace Erdos142.M03_2D_ChangDissociated

/-! ### Part 1: Finite Sums over `Int`, Weighted CS & Exact Binomial / Double-Factorial Algebra -/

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

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) = intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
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

theorem int_even_pow_mono_sq {a b : Int} (h : a * a <= b * b) : ∀ p : Nat, a ^ (2 * p) <= b ^ (2 * p)
  | 0 => by simp
  | p + 1 => by
    have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [h2, Int.pow_add, Int.pow_add, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
    exact Int.mul_le_mul (int_even_pow_mono_sq h p) h (int_sq_nonneg a) (int_even_pow_nonneg b p)

theorem int_pow_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_mono_nonneg ha hab k) hab ha (Int.pow_nonneg (Int.le_trans ha hab))

private theorem int_mul_pow (a b : Int) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, int_mul_pow a b n]
    grind

/-- Exact Weighted 1D Cauchy–Schwarz over Pure `Int` (ZERO `sqrt(w)`!):
    For ANY `w i >= 0`: `(∑ w i * a i * b i)^2 <= (∑ w i * a i^2) * (∑ w i * b i^2)`! -/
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

/-! ### Part 2: THEOREM 1 — 3-LINE EVEN-POWER CONVEXITY & `F_5` SYMMETRIZATION JENSEN (ALL `p`)! -/

private theorem tangent_step_poly_id (a b A B1 P : Int) :
    (a * a) * A - ((b * b) * (b * B1) + (2 * P + 4) * ((b * b) * B1) * (a - b)) =
    ((b * b) * A - (b * b) * ((b * B1) + (2 * P + 2) * B1 * (a - b))) +
    ((a * a - b * b) * (A - b * B1) + (b * B1) * ((a - b) * (a - b))) := by
  grind

/-- **MAIN THEOREM 1A (3-LINE EXACT EVEN-POWER TANGENT CONVEXITY FOR ALL `p : Nat`, ALL `a b : Int`)**:
    `b^(2*p) + (2*p) * b^(2*p - 1) * (a - b) <= a^(2*p)` (written cleanly with `p + 1` so `2*p + 1 >= 1`)! -/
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
          have hswap : (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) =
                       (b * b - a * a) * (b ^ (2 * p + 2) - a ^ (2 * p + 2)) := by
            generalize a ^ (2 * p + 2) = X
            generalize b ^ (2 * p + 2) = Y
            grind
          omega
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
    have hsq_pow : ∀ x : Int, x ^ 2 = x * x := fun x => by
      rw [Int.pow_succ, Int.pow_one]
    have ha4 : a ^ (2 * (p + 1) + 2) = (a * a) * a ^ (2 * p + 2) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, hsq_pow]
      grind
    have hb4 : b ^ (2 * (p + 1) + 2) = (b * b) * b ^ (2 * p + 2) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, hsq_pow]
      grind
    have hb3 : b ^ (2 * (p + 1) + 1) = (b * b) * b ^ (2 * p + 1) := by
      have e : 2 * (p + 1) + 1 = (2 * p + 1) + 2 := by omega
      rw [e, Int.pow_add, hsq_pow]
      grind
    have hb2 : b ^ (2 * p + 2) = b * b ^ (2 * p + 1) := by
      rw [Int.pow_succ]
      grind
    have hc1 : ((2 * p + 2 : Nat) : Int) = 2 * (p : Int) + 2 := by omega
    have hc2 : ((2 * (p + 1) + 2 : Nat) : Int) = 2 * (p : Int) + 4 := by omega
    rw [ha4, hb4, hb3, hb2, hc2]
    rw [hb2, hc1] at hmul
    rw [hb2] at hrem
    have hid := tangent_step_poly_id a b (a ^ (2 * p + 2)) (b ^ (2 * p + 1)) (p : Int)
    omega

/-- **MAIN THEOREM 1B (1-LINE `F_5` SYMMETRIZATION JENSEN FOR ALL `p : Nat`)**:
    For ANY zero-sum 5-tuple `Y : Nat → Int` (`intFinSum Y 5 = 0`), ANY `X : Int`, and EVERY `p : Nat`:
      **`5 * (X + Y r)^(2*p) <= ∑_{s < 5} (X + Y r - Y s)^(2*p)`**! -/
theorem f5_symmetrization_jensen_all_p (X : Int) (Y : Nat → Int) (hzero : intFinSum Y 5 = 0) (r p : Nat) :
    5 * (X + Y r) ^ (2 * p) <= intFinSum (fun s => (X + Y r - Y s) ^ (2 * p)) 5 := by
  cases p with
  | zero => simp [intFinSum]
  | succ q =>
    have e2 : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [e2]
    let b := X + Y r
    have hpt : ∀ s, s < 5 → b ^ (2 * q + 2) + ((2 * q + 2 : Nat) : Int) * (b ^ (2 * q + 1)) * (- Y s) <= (b - Y s) ^ (2 * q + 2) := by
      intro s _
      have h := int_even_pow_tangent_convex (b - Y s) b q
      have hd : (b - Y s) - b = - Y s := by omega
      rw [hd] at h
      exact h
    have hsum := intFinSum_mono 5 hpt
    rw [intFinSum_add, intFinSum_const, intFinSum_mul_left] at hsum
    have hneg : intFinSum (fun s => - Y s) 5 = - intFinSum Y 5 := by
      simp [intFinSum]
      omega
    rw [hneg, hzero] at hsum
    simp at hsum
    exact hsum

/-! ### Part 3: THEOREM 2 — EXACT COMBINATORIAL IDENTITY & ALL-`p` KHINTCHINE ON `F_5^d`! -/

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

private theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by simp [natFact]
  | n + 1 => Nat.mul_pos (by omega) (natFact_pos n)

private theorem natChoose_eq_zero_of_lt : ∀ m k, m < k → natChoose m k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, k + 1, h => by
    simp only [natChoose]
    rw [natChoose_eq_zero_of_lt m k (by omega), natChoose_eq_zero_of_lt m (k + 1) (by omega)]

private theorem natChoose_self : ∀ m, natChoose m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [natChoose]
    rw [natChoose_self m, natChoose_eq_zero_of_lt m (m + 1) (by omega)]

theorem oddDF_pos : ∀ p, 0 < oddDF p
  | 0 => by simp [oddDF]
  | p + 1 => Nat.mul_pos (by omega) (oddDF_pos p)

theorem natChoose_fact_eq : ∀ n k, k <= n → natChoose n k * (natFact k * natFact (n - k)) = natFact n
  | 0, 0, _ => rfl
  | 0, _ + 1, hk => by omega
  | n + 1, 0, _ => by simp [natChoose, natFact]
  | n + 1, k + 1, hk => by
    by_cases heq : k + 1 = n + 1
    · rw [heq, natChoose_self (n + 1), Nat.sub_self]
      simp [natFact]
    · have hkn : k <= n := by omega
      have hk1n : k + 1 <= n := by omega
      have ih1 := natChoose_fact_eq n k hkn
      have ih2 := natChoose_fact_eq n (k + 1) hk1n
      have hs1 : n + 1 - (k + 1) = n - k := by omega
      have hs2 : n - k = (n - (k + 1)) + 1 := by omega
      have hfk : natFact (k + 1) = (k + 1) * natFact k := rfl
      have hfnk : natFact (n - k) = ((n - (k + 1)) + 1) * natFact (n - (k + 1)) := by
        rw [hs2]
        rfl
      have hfn : natFact (n + 1) = (n + 1) * natFact n := rfl
      rw [show natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) from rfl, hs1, Nat.add_mul]
      have t1 : natChoose n k * (natFact (k + 1) * natFact (n - k)) = (k + 1) * natFact n := by
        rw [hfk]
        have hre : natChoose n k * (((k + 1) * natFact k) * natFact (n - k)) =
                   (k + 1) * (natChoose n k * (natFact k * natFact (n - k))) := by grind
        rw [hre, ih1]
      have t2 : natChoose n (k + 1) * (natFact (k + 1) * natFact (n - k)) = (n - k) * natFact n := by
        rw [hfnk]
        have hre : natChoose n (k + 1) * (natFact (k + 1) * (((n - (k + 1)) + 1) * natFact (n - (k + 1)))) =
                   ((n - (k + 1)) + 1) * (natChoose n (k + 1) * (natFact (k + 1) * natFact (n - (k + 1)))) := by grind
        rw [hre, ih2, ← hs2]
      rw [t1, t2, hfn]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      grind

theorem fact_2p_eq_pow2_fact_oddDF : ∀ p, natFact (2 * p) = (2 ^ p) * natFact p * oddDF p
  | 0 => rfl
  | p + 1 => by
    have e2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [e2]
    change ((2 * p + 1) + 1) * ((2 * p + 1) * natFact (2 * p)) =
           (2 ^ (p + 1)) * ((p + 1) * natFact p) * ((2 * p + 1) * oddDF p)
    rw [fact_2p_eq_pow2_fact_oddDF p, Nat.pow_succ]
    grind

/-- **MAIN THEOREM 2A (EXACT COMBINATORIAL IDENTITY FOR KHINTCHINE)**:
    For EVERY `p` and EVERY `r <= p`:
      **`natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r = natChoose p r * oddDF p`**! -/
theorem comb_oddDoubleFact_exact_identity (p r : Nat) (hr : r <= p) :
    natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r = natChoose p r * oddDF p := by
  have hden_pos : 0 < (2 ^ p) * (natFact r * natFact (p - r)) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (natFact_pos r) (natFact_pos (p - r)))
  have h1 := natChoose_fact_eq (2 * p) (2 * r) (by omega)
  have h2 := natChoose_fact_eq p r hr
  have hsub : 2 * p - 2 * r = 2 * (p - r) := by omega
  rw [hsub, fact_2p_eq_pow2_fact_oddDF r, fact_2p_eq_pow2_fact_oddDF (p - r), fact_2p_eq_pow2_fact_oddDF p] at h1
  have hpow : 2 ^ r * 2 ^ (p - r) = 2 ^ p := by rw [← Nat.pow_add, Nat.add_sub_cancel' hr]
  have hprod : ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r) =
               ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose p r * oddDF p) := by
    have hL : ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose (2 * p) (2 * r) * oddDF (p - r) * oddDF r) =
              natChoose (2 * p) (2 * r) * (2 ^ r * natFact r * oddDF r * (2 ^ (p - r) * natFact (p - r) * oddDF (p - r))) := by
      rw [← hpow]
      grind
    have hR : ((2 ^ p) * (natFact r * natFact (p - r))) * (natChoose p r * oddDF p) =
              2 ^ p * natFact p * oddDF p := by
      rw [← h2]
      grind
    rw [hL, h1, hR]
  exact Nat.eq_of_mul_eq_mul_left hden_pos hprod

/-- Exact Binomial Expansion over `Int` using `intFinSum`! -/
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
        grind
      · apply intFinSum_congr (m + 1)
        intro j _
        rw [Int.pow_succ y j]
        grind
    rw [hmul]
    have hshift : ∀ (f : Nat → Int) (k : Nat),
        intFinSum (fun j => f (j + 1)) k + f 0 = intFinSum f (k + 1) := by
      intro f k
      induction k with
      | zero => simp [intFinSum]
      | succ r ih =>
        change intFinSum (fun j => f (j + 1)) r + f (r + 1) + f 0 = intFinSum f (r + 1) + f (r + 1)
        omega
    have hsplitR : intFinSum (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 2) =
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1) +
        intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) := by
      have hR1 : intFinSum (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 2) =
          intFinSum (fun j => ((natChoose (m + 1) (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) + x ^ (m + 1) := by
        have hs := hshift (fun j => ((natChoose (m + 1) j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1)
        rw [← hs]
        simp [natChoose]
      rw [hR1]
      have hterm : intFinSum (fun j => ((natChoose (m + 1) (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) =
          intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) +
          intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) := by
        rw [← intFinSum_add]
        apply intFinSum_congr (m + 1)
        intro j _
        have hc : ((natChoose (m + 1) (j + 1) : Nat) : Int) =
                  ((natChoose m j : Nat) : Int) + ((natChoose m (j + 1) : Nat) : Int) := by
          simp only [natChoose]
          push_cast
          rfl
        rw [hc]
        grind
      rw [hterm]
      have hshift2 : intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) + x ^ (m + 1) =
          intFinSum (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) (m + 1) := by
        have hstep : intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) (m + 1) =
            intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) m := by
          change intFinSum (fun j => ((natChoose m (j + 1) : Nat) : Int) * x ^ (m - j) * y ^ (j + 1)) m +
                 ((natChoose m (m + 1) : Nat) : Int) * x ^ (m - m) * y ^ (m + 1) = _
          rw [natChoose_eq_zero_of_lt m (m + 1) (by omega)]
          simp
        rw [hstep]
        have hs2 := hshift (fun j => ((natChoose m j : Nat) : Int) * x ^ (m + 1 - j) * y ^ j) m
        rw [← hs2]
        simp [natChoose]
      omega
    rw [hsplitR]

/-- Even-only sum reduction when odd terms vanish (`∀ r, F (2*r + 1) = 0`)! -/
theorem intFinSum_even_only (F : Nat → Int) :
    ∀ p : Nat, (∀ r, r < p → F (2 * r + 1) = 0) →
      intFinSum F (2 * p + 1) = intFinSum (fun r => F (2 * r)) (p + 1)
  | 0, _ => by simp [intFinSum]
  | p + 1, hodd => by
    have e : 2 * (p + 1) + 1 = (2 * p + 1) + 2 := by omega
    rw [e]
    change intFinSum F (2 * p + 1) + F (2 * p + 1) + F (2 * p + 2) =
           intFinSum (fun r => F (2 * r)) (p + 1) + F (2 * (p + 1))
    rw [intFinSum_even_only F p (fun r hr => hodd r (by omega)), hodd p (by omega)]
    have e2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [e2]
    omega

/-- Exact 1-coordinate symmetric-difference moment step on `Fin 5 × Fin 5`:
    For ANY `Y : Nat → Int` with `-B <= Y r <= B` (`B >= 0`):
    - Every odd moment `∑_{r, s < 5} (Y r - Y s)^(2*j + 1) = 0`!
    - Every even moment `∑_{r, s < 5} (Y r - Y s)^(2*j) <= 25 * (4 * B^2)^j`! -/
theorem f5_symm_diff_moments (Y : Nat → Int) (B : Int) (hB_nn : 0 <= B)
    (hY_bnd : ∀ r, r < 5 → -B <= Y r ∧ Y r <= B) :
    (∀ j : Nat, intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) 5) 5 = 0) ∧
    (∀ j : Nat, intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j)) 5) 5 <= 25 * ((4 * (B * B)) ^ j)) := by
  constructor
  · intro j
    have hneg_pow : ∀ u : Int, (-u) ^ (2 * j + 1) = -(u ^ (2 * j + 1)) := by
      intro u
      rw [Int.pow_succ]
      have he : ∀ q : Nat, (-u) ^ (2 * q) = u ^ (2 * q) := by
        intro q
        induction q with
        | zero => simp
        | succ q' ih =>
          have e2 : 2 * (q' + 1) = 2 * q' + 2 := by omega
          rw [e2, Int.pow_add, Int.pow_add, ih]
          simp [Int.pow_succ]
          grind
      rw [he j]
      grind
    have hsw : intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) 5) 5 =
               - intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) 5) 5 := by
      have h1 : ∀ s r, (Y r - Y s) ^ (2 * j + 1) = - ((Y s - Y r) ^ (2 * j + 1)) := by
        intro s r
        have hsub : Y r - Y s = -(Y s - Y r) := by omega
        rw [hsub, hneg_pow]
      have hneg_sum : ∀ f : Nat → Int, intFinSum (fun i => - f i) 5 = - intFinSum f 5 := by
        intro f
        simp [intFinSum]
        omega
      calc intFinSum (fun r => intFinSum (fun s => (Y r - Y s) ^ (2 * j + 1)) 5) 5
          = intFinSum (fun s => intFinSum (fun r => (Y r - Y s) ^ (2 * j + 1)) 5) 5 := intFinSum_swap _ 5 5
        _ = intFinSum (fun s => intFinSum (fun r => - ((Y s - Y r) ^ (2 * j + 1))) 5) 5 :=
            intFinSum_congr 5 (fun s _ => intFinSum_congr 5 (fun r _ => h1 s r))
        _ = intFinSum (fun s => - intFinSum (fun r => (Y s - Y r) ^ (2 * j + 1)) 5) 5 :=
            intFinSum_congr 5 (fun s _ => hneg_sum _)
        _ = - intFinSum (fun s => intFinSum (fun r => (Y s - Y r) ^ (2 * j + 1)) 5) 5 := hneg_sum _
    omega
  · intro j
    have hpt : ∀ r s, r < 5 → s < 5 → (Y r - Y s) ^ (2 * j) <= (4 * (B * B)) ^ j := by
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
      have h2B : ∀ q : Nat, (2 * B) ^ (2 * q) = (4 * (B * B)) ^ q := by
        intro q
        induction q with
        | zero => simp
        | succ q' ih =>
          have e2 : 2 * (q' + 1) = 2 * q' + 2 := by omega
          rw [e2, Int.pow_add, Int.pow_succ (4 * (B * B)), ih]
          simp [Int.pow_succ]
          grind
      rw [h2B j] at hmp
      exact hmp
    have hm := intFinSum_mono 5 (fun r hr => intFinSum_mono 5 (fun s hs => hpt r s hr hs))
    rw [intFinSum_congr 5 (fun _ _ => intFinSum_const ((4 * (B * B)) ^ j) 5), intFinSum_const] at hm
    grind

/-- Coordinate sum `S_coord d g v := ∑_{j < d} g j (digit5 v j)` on `F_5^d`! -/
def S_coord (g : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | d + 1, v => g 0 (v % 5) + S_coord (fun j => g (j + 1)) d (v / 5)

/-- **MAIN THEOREM 2B (EXACT ALL-`p`, ALL-`d` PURE-`Int` KHINTCHINE / SUB-GAUSSIAN BOUND ON `F_5^d`!)**:
    For EVERY `d : Nat`, EVERY `g : Nat → Nat → Int` with zero-sum coordinates (`∑_{r<5} g j r = 0`)
    and bound `-B <= g j r <= B` (`B >= 0`), and EVERY `p : Nat`:
      **`∑_{v < 5^d} (S_coord g d v)^(2*p) <= 5^d * oddDF p * (4 * d * B^2)^p`**! -/
theorem f5_khintchine_subgaussian_all_p (B : Int) (hB_nn : 0 <= B) :
    ∀ d : Nat, ∀ g : Nat → Nat → Int,
      (∀ j, j < d → intFinSum (g j) 5 = 0) →
      (∀ j r, j < d → r < 5 → -B <= g j r ∧ g j r <= B) →
      ∀ p : Nat,
        intFinSum (fun v => (S_coord g d v) ^ (2 * p)) (5 ^ d) <=
        ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)
  | 0, _, _, _, p => by
    cases p with
    | zero => simp [intFinSum, S_coord, oddDF]
    | succ q =>
      have e : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      simp [intFinSum, S_coord, e, Int.pow_succ]
  | d + 1, g, hzero, hbnd, p => by
    have h5pow : 5 ^ (d + 1) = 5 * 5 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    let g' : Nat → Nat → Int := fun j => g (j + 1)
    have hsplit : ∀ r q, r < 5 → S_coord g (d + 1) (r + 5 * q) = S_coord g' d q + g 0 r := by
      intro r q hr
      change g 0 ((r + 5 * q) % 5) + S_coord g' d ((r + 5 * q) / 5) = S_coord g' d q + g 0 r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add]
      omega
    have hlhs : intFinSum (fun v => (S_coord g (d + 1) v) ^ (2 * p)) (5 ^ (d + 1)) =
                intFinSum (fun q => intFinSum (fun r => (S_coord g' d q + g 0 r) ^ (2 * p)) 5) (5 ^ d) := by
      rw [h5pow, intFinSum_base5_split]
      rw [intFinSum_congr 5 (fun r hr => intFinSum_congr (5 ^ d) (fun q _ => by rw [hsplit r q hr])), intFinSum_swap]
    rw [hlhs]
    have h5_le : 5 * intFinSum (fun q => intFinSum (fun r => (S_coord g' d q + g 0 r) ^ (2 * p)) 5) (5 ^ d) <=
                 intFinSum (fun q => intFinSum (fun r => intFinSum (fun s => (S_coord g' d q + (g 0 r - g 0 s)) ^ (2 * p)) 5) 5) (5 ^ d) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ d)
      intro q _
      rw [← intFinSum_mul_left]
      apply intFinSum_mono 5
      intro r _
      have hj := f5_symmetrization_jensen_all_p (S_coord g' d q) (g 0) (hzero 0 (by omega)) r p
      have he : ∀ s, S_coord g' d q + g 0 r - g 0 s = S_coord g' d q + (g 0 r - g 0 s) := fun _ => by omega
      rw [intFinSum_congr 5 (fun s _ => by rw [he s])] at hj
      exact hj
    have hsymm := f5_symm_diff_moments (g 0) B hB_nn (fun r hr => hbnd 0 r (by omega) hr)
    have hexp_q : ∀ q, q < 5 ^ d →
        intFinSum (fun r => intFinSum (fun s => (S_coord g' d q + (g 0 r - g 0 s)) ^ (2 * p)) 5) 5 =
        intFinSum (fun r' => ((natChoose (2 * p) (2 * r') : Nat) : Int) * (S_coord g' d q) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) (p + 1) := by
      intro q _
      rw [intFinSum_congr 5 (fun r _ => intFinSum_congr 5 (fun s _ => int_binomial_expand (S_coord g' d q) (g 0 r - g 0 s) (2 * p)))]
      rw [intFinSum_congr 5 (fun r _ => intFinSum_swap _ 5 (2 * p + 1)), intFinSum_swap]
      have hfactor : ∀ j, j < 2 * p + 1 →
          intFinSum (fun r => intFinSum (fun s => ((natChoose (2 * p) j : Nat) : Int) * (S_coord g' d q) ^ (2 * p - j) * (g 0 r - g 0 s) ^ j) 5) 5 =
          ((natChoose (2 * p) j : Nat) : Int) * (S_coord g' d q) ^ (2 * p - j) * intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ j) 5) 5 := by
        intro j _
        rw [intFinSum_congr 5 (fun r _ => intFinSum_mul_left _ _ 5), intFinSum_mul_left]
      rw [intFinSum_congr (2 * p + 1) hfactor]
      rw [intFinSum_even_only _ p (fun r' _ => by rw [hsymm.1 r', Int.mul_zero])]
      apply intFinSum_congr (p + 1)
      intro r' hr'
      have hs : 2 * p - 2 * r' = 2 * (p - r') := by omega
      rw [hs]
    have h5_le' : 5 * intFinSum (fun q => intFinSum (fun r => (S_coord g' d q + g 0 r) ^ (2 * p)) 5) (5 ^ d) <=
                  intFinSum (fun r' => intFinSum (fun q =>
                    ((natChoose (2 * p) (2 * r') : Nat) : Int) * (S_coord g' d q) ^ (2 * (p - r')) *
                    intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) (5 ^ d)) (p + 1) := by
      calc 5 * intFinSum (fun q => intFinSum (fun r => (S_coord g' d q + g 0 r) ^ (2 * p)) 5) (5 ^ d)
          <= intFinSum (fun q => intFinSum (fun r => intFinSum (fun s => (S_coord g' d q + (g 0 r - g 0 s)) ^ (2 * p)) 5) 5) (5 ^ d) := h5_le
        _ = intFinSum (fun q => intFinSum (fun r' =>
              ((natChoose (2 * p) (2 * r') : Nat) : Int) * (S_coord g' d q) ^ (2 * (p - r')) *
              intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) (p + 1)) (5 ^ d) :=
            intFinSum_congr (5 ^ d) hexp_q
        _ = intFinSum (fun r' => intFinSum (fun q =>
              ((natChoose (2 * p) (2 * r') : Nat) : Int) * (S_coord g' d q) ^ (2 * (p - r')) *
              intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) (5 ^ d)) (p + 1) :=
            intFinSum_swap _ (5 ^ d) (p + 1)
    have hterm_le : ∀ r', r' < p + 1 →
        intFinSum (fun q => ((natChoose (2 * p) (2 * r') : Nat) : Int) * (S_coord g' d q) ^ (2 * (p - r')) *
          intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) (5 ^ d) <=
        25 * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
          (((natChoose p r' : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ (p - r')) * ((4 * (B * B)) ^ r')) := by
      intro r' hr'
      have hrp : r' <= p := by omega
      rw [intFinSum_mul_right, intFinSum_mul_left]
      have hih := f5_khintchine_subgaussian_all_p B hB_nn d g'
        (fun j hj => hzero (j + 1) (by omega)) (fun j r hj hr => hbnd (j + 1) r (by omega) hr) (p - r')
      have hmom := hsymm.2 r'
      have hmom_nn : 0 <= intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5 :=
        intFinSum_nonneg 5 (fun _ _ => intFinSum_nonneg 5 (fun _ _ => int_even_pow_nonneg _ r'))
      have hch_nn : (0 : Int) <= ((natChoose (2 * p) (2 * r') : Nat) : Int) := by omega
      have h4B_nn : (0 : Int) <= (4 * (B * B)) ^ r' := Int.pow_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg B))
      have h4dB_nn : (0 : Int) <= (4 * (d : Int) * (B * B)) ^ (p - r') :=
        Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg B))
      have hm1 := Int.mul_le_mul hih hmom hmom_nn (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h4dB_nn)
      have hm2 := Int.mul_le_mul_of_nonneg_left hm1 hch_nn
      have hod1 : (1 : Int) <= ((oddDF r' : Nat) : Int) := Int.ofNat_le.mpr (oddDF_pos r')
      have hid := congrArg (fun u : Nat => (u : Int)) (comb_oddDoubleFact_exact_identity p r' hrp)
      push_cast at hid
      have hcomb_le : ((natChoose (2 * p) (2 * r') : Nat) : Int) * ((oddDF (p - r') : Nat) : Int) <=
                      ((natChoose p r' : Nat) : Int) * ((oddDF p : Nat) : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hod1
          (Int.mul_nonneg (by omega : (0 : Int) <= ((natChoose (2 * p) (2 * r') : Nat) : Int))
                          (by omega : (0 : Int) <= ((oddDF (p - r') : Nat) : Int)))
        grind
      have hpos_rest : 0 <= 25 * ((5 ^ d : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ (p - r')) * ((4 * (B * B)) ^ r') :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h4dB_nn) h4B_nn
      have hm3 := Int.mul_le_mul_of_nonneg_right hcomb_le hpos_rest
      have hreL : ((natChoose (2 * p) (2 * r') : Nat) : Int) *
                  intFinSum (fun q => (S_coord g' d q) ^ (2 * (p - r'))) (5 ^ d) *
                  intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5 =
                  ((natChoose (2 * p) (2 * r') : Nat) : Int) *
                  (intFinSum (fun q => (S_coord g' d q) ^ (2 * (p - r'))) (5 ^ d) *
                   intFinSum (fun r => intFinSum (fun s => (g 0 r - g 0 s) ^ (2 * r')) 5) 5) :=
        Int.mul_assoc _ _ _
      have hreM : ((natChoose (2 * p) (2 * r') : Nat) : Int) *
                  (((5 ^ d : Nat) : Int) * ((oddDF (p - r') : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ (p - r') *
                   (25 * (4 * (B * B)) ^ r')) =
                  ((natChoose (2 * p) (2 * r') : Nat) : Int) * ((oddDF (p - r') : Nat) : Int) *
                  (25 * ((5 ^ d : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ (p - r') * (4 * (B * B)) ^ r') := by
        generalize ((5 ^ d : Nat) : Int) = U
        generalize (4 * (d : Int) * (B * B)) ^ (p - r') = V
        generalize (4 * (B * B)) ^ r' = W
        grind
      have hreR : ((natChoose p r' : Nat) : Int) * ((oddDF p : Nat) : Int) *
                  (25 * ((5 ^ d : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ (p - r') * (4 * (B * B)) ^ r') =
                  25 * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) *
                  (((natChoose p r' : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ (p - r') * (4 * (B * B)) ^ r') := by
        generalize ((5 ^ d : Nat) : Int) = U
        generalize (4 * (d : Int) * (B * B)) ^ (p - r') = V
        generalize (4 * (B * B)) ^ r' = W
        grind
      rw [hreL]
      exact Int.le_trans hm2 (by rw [hreM, ← hreR]; exact hm3)
    have hsum_all := intFinSum_mono (p + 1) hterm_le
    rw [intFinSum_mul_left, ← int_binomial_expand (4 * (d : Int) * (B * B)) (4 * (B * B)) p] at hsum_all
    have hadd_d : 4 * (d : Int) * (B * B) + 4 * (B * B) = 4 * ((d + 1 : Nat) : Int) * (B * B) := by
      push_cast
      grind
    rw [hadd_d] at hsum_all
    have h5d : ((5 ^ (d + 1) : Nat) : Int) = 5 * ((5 ^ d : Nat) : Int) := by
      rw [h5pow]
      push_cast
      rfl
    have hcomb := Int.le_trans h5_le' hsum_all
    rw [h5d]
    have hrhs_eq : 25 * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * (4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p =
                   5 * (5 * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * (4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p) := by
      generalize ((5 ^ d : Nat) : Int) = U
      generalize ((oddDF p : Nat) : Int) = V
      generalize (4 * ((d + 1 : Nat) : Int) * (B * B)) ^ p = W
      grind
    rw [hrhs_eq] at hcomb
    omega

/-! ### Part 4: THEOREMS 3 & 4 — 5-LINE WEIGHTED `2^k`-HÖLDER & EXACT PURE-`Int` CHANG'S THEOREM! -/

/-- **MAIN THEOREM 3 (5-LINE WEIGHTED `2^k`-HÖLDER INEQUALITY — ALL `k >= 1`, ZERO ROOTS!)**:
    For EVERY `k >= 1`, EVERY `0 <= m i <= C`, and ANY `S i : Int`:
      **`(∑_{i < M} m i * S i)^(2^k) <= C * (∑_{i < M} m i)^(2^k - 1) * ∑_{i < M} (S i)^(2^k)`**! -/
theorem int_weighted_pow2_holder_all_k (M : Nat) (m : Nat → Int) (C : Int)
    (hm_nn : ∀ i, i < M → 0 <= m i) (hm_ub : ∀ i, i < M → m i <= C) :
    ∀ k : Nat, 1 <= k → ∀ S : Nat → Int,
      (intFinSum (fun i => m i * S i) M) ^ (2 ^ k) <=
      C * (intFinSum m M) ^ (2 ^ k - 1) * intFinSum (fun i => (S i) ^ (2 ^ k)) M
  | 0, hk, _ => by omega
  | 1, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    have h1 : intFinSum (fun i => m i * (1 * S i)) M = intFinSum (fun i => m i * S i) M :=
      intFinSum_congr M (fun _ _ => by grind)
    have h2 : intFinSum (fun i => m i * (1 * 1)) M = intFinSum m M :=
      intFinSum_congr M (fun _ _ => by grind)
    rw [h1, h2] at hcs
    have hC : intFinSum (fun i => m i * (S i * S i)) M <= C * intFinSum (fun i => S i * S i) M := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono M
      intro i hi
      exact Int.mul_le_mul_of_nonneg_right (hm_ub i hi) (int_sq_nonneg (S i))
    have hm_sum_nn : 0 <= intFinSum m M := intFinSum_nonneg M hm_nn
    have hprod := Int.mul_le_mul_of_nonneg_left hC hm_sum_nn
    have hpow2 : ∀ u : Int, u ^ (2 ^ 1) = u * u := fun u => by
      show u ^ 2 = u * u
      rw [Int.pow_succ, Int.pow_one]
    rw [hpow2, intFinSum_congr M (fun i _ => hpow2 (S i))]
    have hpow1 : (intFinSum m M) ^ (2 ^ 1 - 1) = intFinSum m M := Int.pow_one _
    rw [hpow1]
    have hstep := Int.le_trans hcs hprod
    have hrhs : intFinSum m M * (C * intFinSum (fun i => S i * S i) M) =
                C * intFinSum m M * intFinSum (fun i => S i * S i) M := by
      grind
    rw [hrhs] at hstep
    exact hstep
  | k + 2, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    have h1 : intFinSum (fun i => m i * (1 * S i)) M = intFinSum (fun i => m i * S i) M :=
      intFinSum_congr M (fun _ _ => by grind)
    have h2 : intFinSum (fun i => m i * (1 * 1)) M = intFinSum m M :=
      intFinSum_congr M (fun _ _ => by grind)
    rw [h1, h2] at hcs
    have hpow_step := int_pow_mono_nonneg (int_sq_nonneg _) hcs (2 ^ (k + 1))
    have hih := int_weighted_pow2_holder_all_k M m C hm_nn hm_ub (k + 1) (by omega) (fun i => S i * S i)
    have hsq_pow : ∀ u : Int, u ^ 2 = u * u := fun u => by
      rw [Int.pow_succ, Int.pow_one]
    have hL : (intFinSum (fun i => m i * S i) M * intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 1)) =
              (intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 2)) := by
      have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ 2 (k + 1)]
        omega
      rw [he, Int.pow_mul, hsq_pow]
    have hR_mul : (intFinSum m M * intFinSum (fun i => m i * (S i * S i)) M) ^ (2 ^ (k + 1)) =
                  (intFinSum m M) ^ (2 ^ (k + 1)) * (intFinSum (fun i => m i * (S i * S i)) M) ^ (2 ^ (k + 1)) :=
      int_mul_pow _ _ _
    rw [hL, hR_mul] at hpow_step
    have hm_nn_sum : 0 <= (intFinSum m M) ^ (2 ^ (k + 1)) := Int.pow_nonneg (intFinSum_nonneg M hm_nn)
    have hcomb := Int.le_trans hpow_step (Int.mul_le_mul_of_nonneg_left hih hm_nn_sum)
    have hexp_m : (intFinSum m M) ^ (2 ^ (k + 1)) * (intFinSum m M) ^ (2 ^ (k + 1) - 1) =
                  (intFinSum m M) ^ (2 ^ (k + 2) - 1) := by
      rw [← Int.pow_add]
      congr 1
      have hp : 1 <= 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ 2 (k + 1)]
      omega
    have hS_pow : intFinSum (fun i => (S i * S i) ^ (2 ^ (k + 1))) M =
                  intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M := by
      apply intFinSum_congr M
      intro i _
      have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ 2 (k + 1)]
        omega
      rw [he, Int.pow_mul, hsq_pow]
    rw [hS_pow] at hcomb
    have hrhs : (intFinSum m M) ^ (2 ^ (k + 1)) *
                (C * (intFinSum m M) ^ (2 ^ (k + 1) - 1) * intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M) =
                C * (intFinSum m M) ^ (2 ^ (k + 2) - 1) * intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M := by
      rw [← hexp_m]
      generalize (intFinSum m M) ^ (2 ^ (k + 1)) = U
      generalize (intFinSum m M) ^ (2 ^ (k + 1) - 1) = V
      generalize intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M = W
      grind
    rw [hrhs] at hcomb
    exact hcomb

/-- **MAIN THEOREM 4 (EXACT PURE-`Int` CHANG'S DISSOCIATED-SET DIMENSION BOUND ON `F_5^d` — ALL `k >= 1`!)**:
    For EVERY `d : Nat`, EVERY `k >= 1` (`p := 2 ^ (k - 1)`, so `2 * p = 2 ^ k`), ANY fiber counts `0 <= m v <= C`
    on `F_5^d` (`M_A := ∑ m v`), and ANY zero-sum bounded coordinate functions `-B <= g j r <= B` (`0 <= B`):
    if `0 <= Δ <= ∑_{v < 5^d} m v * S_coord g d v`, then unconditionally:
      **`Δ^(2*p) <= C * M_A^(2*p - 1) * 5^d * oddDF p * (4 * d * B^2)^p`**! -/
theorem m03_chang_dissociated_dimension_bound_all_k (d k : Nat) (hk : 1 <= k)
    (m : Nat → Int) (g : Nat → Nat → Int) (C B Δ : Int)
    (hC_nn : 0 <= C) (hB_nn : 0 <= B) (hΔ_nn : 0 <= Δ)
    (hm_nn : ∀ v, v < 5 ^ d → 0 <= m v) (hm_ub : ∀ v, v < 5 ^ d → m v <= C)
    (hzero : ∀ j, j < d → intFinSum (g j) 5 = 0)
    (hbnd : ∀ j r, j < d → r < 5 → -B <= g j r ∧ g j r <= B)
    (hcorr : Δ <= intFinSum (fun v => m v * S_coord g d v) (5 ^ d)) :
    let p := 2 ^ (k - 1)
    let MA := intFinSum m (5 ^ d)
    Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) := by
  intro p MA
  have h2p : 2 * p = 2 ^ k := by
    unfold p
    cases k with
    | zero => omega
    | succ r =>
      simp [Nat.pow_succ]
      omega
  have hpowΔ := int_pow_mono_nonneg hΔ_nn hcorr (2 * p)
  have hhold := int_weighted_pow2_holder_all_k (5 ^ d) m C hm_nn hm_ub k hk (S_coord g d)
  rw [← h2p] at hhold
  have hkhin := f5_khintchine_subgaussian_all_p B hB_nn d g hzero hbnd p
  have hpref_nn : 0 <= C * MA ^ (2 * p - 1) := Int.mul_nonneg hC_nn (Int.pow_nonneg (intFinSum_nonneg (5 ^ d) hm_nn))
  have hm := Int.mul_le_mul_of_nonneg_left hkhin hpref_nn
  have hstep := Int.le_trans (Int.le_trans hpowΔ hhold) hm
  have hre : C * MA ^ (2 * p - 1) * (((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ p) =
             C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * (4 * (d : Int) * (B * B)) ^ p := by
    generalize MA ^ (2 * p - 1) = U
    generalize ((5 ^ d : Nat) : Int) = V
    generalize ((oddDF p : Nat) : Int) = W
    generalize (4 * (d : Int) * (B * B)) ^ p = Z
    grind
  rw [hre] at hstep
  exact hstep

/-! ### Part 5: Supplementary Sharpness & Non-Vacuity Verification -/

/-- Exact sharpness of `f5_khintchine_subgaussian_all_p` at `p = 0`: both sides equal `5^d`. -/
theorem f5_khintchine_subgaussian_p0_sharp (B : Int) (d : Nat) (g : Nat → Nat → Int) :
    intFinSum (fun v => (S_coord g d v) ^ (2 * 0)) (5 ^ d) =
    ((5 ^ d : Nat) : Int) * ((oddDF 0 : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ 0) := by
  simp only [Nat.mul_zero, Int.pow_zero, oddDF]
  rw [intFinSum_const]
  simp

private theorem intFinSum_point0 (f : Nat → Int) :
    ∀ M, 0 < M → intFinSum (fun v => if v = 0 then f v else 0) M = f 0
  | 0, h => by omega
  | 1, _ => by simp [intFinSum]
  | M + 2, _ => by
    change intFinSum (fun v => if v = 0 then f v else 0) (M + 1) +
           (if M + 1 = 0 then f (M + 1) else 0) = f 0
    rw [intFinSum_point0 f (M + 1) (by omega)]
    simp

private theorem S_coord_unit_zero :
    ∀ d : Nat, S_coord (fun _ r => if r = 0 then (1 : Int) else if r = 1 then -1 else 0) d 0 = (d : Int)
  | 0 => rfl
  | d + 1 => by
    unfold S_coord
    simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte]
    rw [S_coord_unit_zero d]
    push_cast
    omega

/-- Non-vacuity witness for `m03_chang_dissociated_dimension_bound_all_k`:
    for EVERY dimension `d >= 1` and EVERY exponent parameter `k >= 1`, there exist concrete
    fiber counts `m`, zero-sum coordinate functions `g`, and strictly positive parameters
    `C = 1`, `B = 1`, `Δ = d > 0`, `M_A = 1 > 0` satisfying all hypotheses simultaneously. -/
theorem nonvacuity_m03_chang_dissociated_dimension_bound_all_k (d k : Nat) (hd : 1 <= d) (hk : 1 <= k) :
    ∃ (m : Nat → Int) (g : Nat → Nat → Int) (C B Δ : Int),
      0 < C ∧ 0 < B ∧ 0 < Δ ∧
      (∀ v, v < 5 ^ d → 0 <= m v) ∧
      (∀ v, v < 5 ^ d → m v <= C) ∧
      (∀ j, j < d → intFinSum (g j) 5 = 0) ∧
      (∀ j r, j < d → r < 5 → -B <= g j r ∧ g j r <= B) ∧
      0 < intFinSum m (5 ^ d) ∧
      Δ <= intFinSum (fun v => m v * S_coord g d v) (5 ^ d) ∧
      let p := 2 ^ (k - 1)
      let MA := intFinSum m (5 ^ d)
      Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) := by
  let m : Nat → Int := fun v => if v = 0 then 1 else 0
  let g : Nat → Nat → Int := fun _ r => if r = 0 then 1 else if r = 1 then -1 else 0
  have h5pos : 0 < 5 ^ d := Nat.pow_pos (by omega)
  have hm_nn : ∀ v, v < 5 ^ d → 0 <= m v := by
    intro v _
    dsimp [m]
    split <;> omega
  have hm_ub : ∀ v, v < 5 ^ d → m v <= 1 := by
    intro v _
    dsimp [m]
    split <;> omega
  have hzero : ∀ j, j < d → intFinSum (g j) 5 = 0 := by
    intro j _
    simp [g, intFinSum]
  have hbnd : ∀ j r, j < d → r < 5 → (-1 : Int) <= g j r ∧ g j r <= 1 := by
    intro j r _ _
    dsimp [g]
    split
    · omega
    · split <;> omega
  have hMA : intFinSum m (5 ^ d) = 1 := by
    simpa [m] using intFinSum_point0 (fun _ => (1 : Int)) (5 ^ d) h5pos
  have hcorr_eq : intFinSum (fun v => m v * S_coord g d v) (5 ^ d) = (d : Int) := by
    have heq : intFinSum (fun v => m v * S_coord g d v) (5 ^ d) =
               intFinSum (fun v => if v = 0 then S_coord g d v else 0) (5 ^ d) := by
      apply intFinSum_congr (5 ^ d)
      intro v _
      dsimp [m]
      split <;> simp
    rw [heq, intFinSum_point0 (fun v => S_coord g d v) (5 ^ d) h5pos, S_coord_unit_zero d]
  have hcorr : (d : Int) <= intFinSum (fun v => m v * S_coord g d v) (5 ^ d) := by
    rw [hcorr_eq]
    exact Int.le_refl _
  refine ⟨m, g, 1, 1, (d : Int), by omega, by omega, by omega, hm_nn, hm_ub, hzero, hbnd, by omega, hcorr, ?_⟩
  exact m03_chang_dissociated_dimension_bound_all_k d k hk m g 1 1 (d : Int)
    (by omega) (by omega) (by omega) hm_nn hm_ub hzero hbnd hcorr

end Erdos142.M03_2D_ChangDissociated
