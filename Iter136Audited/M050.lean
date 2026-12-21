set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M050 — Exact Rényi-2 Collision-Entropy & Convolution Engine on `Z/NZ`

- **Original atlas filename:** `Z_PFR_EntropicRuzsaCore.lean`
- **Namespace:** `Erdos142.ZPFREntropicRuzsa`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)`, proves integer PFR (`Z`-PFR), or resolves the
open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/syntax issues (missing `intFinSum_zero` rewrite in
the base case of `intFinSum_swap`, single-line `by ...; tactic` scoping inside `have`
clauses, `match Int.le_total 1 S` boundary case in integer Cauchy-Schwarz, `conv`
rewriting the modulus inside `intFinSum_mod_add_eq`, unquantified reversal helper in
`intFinSum_mod_neg_eq`, and `rw [h1, h2]` rewrite-order collisions in `E2_diff_eq_inner_autocorr`
and `E2_conv_eq_diff`). No mathematical defects were found in any of the 28 original
theorem statements. All 28 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, accompanied by 3 supplementary verification
theorems confirming non-negativity and positive mass of the `Z/12Z` witness
(`p12_q12_r12_valid`), its exact cleared-denominator values (`renyi2_Z12_exact_values`),
and the universal negation of the naive Rényi-2 Ruzsa triangle inequality
(`not_renyi2_naive_submodularity`).

**Exact formal boundary:** For arbitrary `N > 0` and integer-valued functions on
`Z/NZ`, this module machine-checks: (1) finite-sum identities, integer 1D and weighted
Cauchy-Schwarz, and modular translation/negation sum invariance; (2) exact convolution
and cross-correlation mass laws, the autocorrelation inner-product identity
`E2(p - q) = ∑_d (p ∘ p)(d) * (q ∘ q)(d)`, convolution-difference energy equality
`E2(p + q) = E2(p - q)`, the Cauchy-Schwarz self-energy bound
`E2(p - q)^2 ≤ E2(p - p) * E2(q - q)`, Young/data-processing contraction
`E2(p ± q) ≤ W_p^2 * E2(q)` for `p ≥ 0`, Rényi-2 subadditivity
`E2(p) * E2(r) ≤ E2(p - r)` and the weak Ruzsa triangle bound
`E2(p - q) * E2(q - r) ≤ W_q^4 * E2(p - r)` for `p, q, r ≥ 0`, and kernel-smoothing
contraction `E2((p * K) - (q * K)) ≤ W_K^4 * E2(p - q)` for `K ≥ 0`; and (3) an
explicit counterexample on `Z/12Z` (`p = 1_{3Z}`, `r = 1_{4Z}`, `q = 3p + 4r`)
refuting the naive Rényi-2 Ruzsa triangle inequality
`E2(p - q) * E2(q - r) ≤ W_q^2 * E2(q) * E2(p - r)` (`870,912 > 746,496`, ratio `7/6`).
This module does not formalize Shannon entropy, real logarithms, Marton/PFR
entropic distance minimization, or any density bound for `k`-AP-free sets.
-/

namespace Erdos142.ZPFREntropicRuzsa

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact Modular Arithmetic on `Z/NZ` -/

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => int_sq_nonneg (t * a i + s * b i))
    have he : intFinSum (fun i => (t * a i + s * b i) * (t * a i + s * b i)) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            (t * a i + s * b i) * (t * a i + s * b i) =
            (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i)),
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

theorem int_weighted_cs_1d (w D : Nat → Int) (m : Nat) (hw : ∀ i, i < m → 0 <= w i) :
    (intFinSum (fun i => w i * D i) m) * (intFinSum (fun i => w i * D i) m) <=
    (intFinSum w m) * (intFinSum (fun i => w i * (D i * D i)) m) := by
  let S := intFinSum (fun i => w i * D i) m
  let W := intFinSum w m
  let E := intFinSum (fun i => w i * (D i * D i)) m
  have hW : 0 <= W := intFinSum_nonneg m hw
  have hE : 0 <= E := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * W + 2 * (t * s) * S + (s * s) * E := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg (t + s * D i)))
    have he : intFinSum (fun i => w i * ((t + s * D i) * (t + s * D i))) m =
              (t * t) * W + 2 * (t * s) * S + (s * s) * E := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            w i * ((t + s * D i) * (t + s * D i)) =
            (t * t) * w i + (2 * (t * s)) * (w i * D i) + (s * s) * (w i * (D i * D i))),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hE0 : E = 0
  · have h1 := hq 1 (-(W + 1) * S)
    simp only [hE0, Int.mul_zero, Int.add_zero] at h1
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
        have hm : (W + 1) * 1 <= (W + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * W + 2 * (1 * (-(W + 1) * S)) * S = W - 2 * ((W + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= W * E
    rw [hS0, hE0]
    simp
  · have hEpos : 0 < E := by omega
    have h1 := hq E (-S)
    have hid : (E * E) * W + 2 * (E * (-S)) * S + ((-S) * (-S)) * E = E * (W * E - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= W * E
    · exact hle
    · exfalso
      have hneg : E * (W * E - S * S) < 0 := Int.mul_neg_of_pos_of_neg hEpos (by omega)
      omega

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_mod x t N, Nat.add_mod x (t % N) N, Nat.mod_mod]
  rw [hrew]
  let a := N - r
  have hsplit : a + r = N := by omega
  have hspL : intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    have hs := intFinSum_split (fun x => f ((x + r) % N)) a r
    rw [hsplit] at hs
    exact hs
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hspR : intFinSum f N = intFinSum f r + intFinSum (fun i => f (r + i)) a := by
    have hsplit2 : r + a = N := by omega
    rw [← hsplit2]
    exact intFinSum_split f r a
  rw [hspL, h1, h2, hspR, Int.add_comm]

theorem intFinSum_mod_neg_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    intFinSum (fun x => f ((N - x % N) % N)) N = intFinSum f N := by
  have hstep : ∀ (g : Nat → Int) (m : Nat),
      intFinSum g (m + 1) = g 0 + intFinSum (fun i => g (i + 1)) m := by
    intro g m
    induction m with
    | zero => simp [intFinSum]
    | succ r ihr =>
      change intFinSum g (r + 1) + g (r + 1) = g 0 + (intFinSum (fun i => g (i + 1)) r + g (r + 1))
      rw [ihr]
      omega
  have hrev : ∀ (g : Nat → Int) (k : Nat),
      intFinSum (fun i => g (k - 1 - i)) k = intFinSum g k := by
    intro g k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih =>
      have hsp : intFinSum (fun i => g (q + 1 - 1 - i)) (q + 1) =
          g q + intFinSum (fun i => g (q - 1 - i)) q := by
        rw [hstep (fun i => g (q + 1 - 1 - i)) q]
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        congr 1
        apply intFinSum_congr q
        intro i _
        congr 1
        omega
      rw [hsp, ih]
      simp only [intFinSum]
      omega
  cases N with
  | zero => omega
  | succ q =>
    rw [hstep (fun x => f ((q + 1 - x % (q + 1)) % (q + 1))) q, hstep f q]
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
    congr 1
    have hc : ∀ i, i < q → f ((q + 1 - (i + 1) % (q + 1)) % (q + 1)) = f ((q - 1 - i) + 1) := by
      intro i hi
      congr 1
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < q + 1),
          Nat.mod_eq_of_lt (by omega : q + 1 - (i + 1) < q + 1)]
      omega
    rw [intFinSum_congr q hc]
    exact hrev (fun i => f (i + 1)) q

/-! ### Part 2: Exact Rényi-2 Collision-Entropy & Convolution Engine on `Z/NZ` -/

def zAdd (N a b : Nat) : Nat := (a + b) % N
def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N
def massZ (N : Nat) (p : Nat → Int) : Int := intFinSum p N
def E2 (N : Nat) (p : Nat → Int) : Int := intFinSum (fun x => p x * p x) N
def convZ (N : Nat) (p q : Nat → Int) (z : Nat) : Int :=
  intFinSum (fun x => p x * q (zSub N z x)) N
def diffZ (N : Nat) (p q : Nat → Int) (z : Nat) : Int :=
  intFinSum (fun x => p x * q (zAdd N x z)) N

private theorem mod_add_right_cancel (N : Nat) (hN : 0 < N) (a b c : Nat)
    (heq : (a + c) % N = (b + c) % N) : a % N = b % N := by
  have h1 : (a + c + (N - c % N)) % N = (b + c + (N - c % N)) % N := by
    rw [Nat.add_mod (a + c), heq, ← Nat.add_mod]
  have hc_lt : c % N < N := Nat.mod_lt c hN
  have hdiv := Nat.div_add_mod c N
  have ea : a + c + (N - c % N) = a + (c / N + 1) * N := by grind
  have eb : b + c + (N - c % N) = b + (c / N + 1) * N := by grind
  rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
  exact h1

private theorem zSub_add_cancel (N : Nat) (hN : 0 < N) (y d : Nat) (hy : y < N) :
    zSub N ((y + d) % N) d = y := by
  unfold zSub
  have hd_lt : d % N < N := Nat.mod_lt d hN
  have hdiv := Nat.div_add_mod d N
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he : y + d + (N - d % N) = y + (d / N + 1) * N := by grind
  rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem convZ_mass (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    massZ N (convZ N p q) = massZ N p * massZ N q := by
  unfold massZ convZ
  rw [intFinSum_swap, ← intFinSum_mul_right]
  apply intFinSum_congr N
  intro x _
  rw [intFinSum_mul_left]
  congr 1
  exact intFinSum_mod_add_eq N hN q (N - x % N)

theorem diffZ_mass (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    massZ N (diffZ N p q) = massZ N p * massZ N q := by
  unfold massZ diffZ
  rw [intFinSum_swap, ← intFinSum_mul_right]
  apply intFinSum_congr N
  intro x _
  rw [intFinSum_mul_left]
  congr 1
  have hrew : intFinSum (fun z => q (zAdd N x z)) N = intFinSum (fun z => q ((z + x) % N)) N :=
    intFinSum_congr N (fun z _ => by unfold zAdd; rw [Nat.add_comm])
  rw [hrew]
  exact intFinSum_mod_add_eq N hN q x

/-- Exact autocorrelation inner-product identity:
    `E2(p - q) = ∑_{d < N} (p ∘ p)(d) * (q ∘ q)(d)`. -/
theorem E2_diff_eq_inner_autocorr (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    E2 N (diffZ N p q) = intFinSum (fun d => diffZ N p p d * diffZ N q q d) N := by
  unfold E2 diffZ
  have hexp : ∀ z, z < N →
      (intFinSum (fun x => p x * q (zAdd N x z)) N) * (intFinSum (fun x => p x * q (zAdd N x z)) N) =
      intFinSum (fun x => intFinSum (fun d =>
        (p x * p (zAdd N x d)) * (q (zAdd N x z) * q (zAdd N (zAdd N x z) d))) N) N := by
    intro z _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr N
    intro x _
    rw [← intFinSum_mul_left]
    rw [← intFinSum_mod_add_eq N hN (fun y => (p x * q (zAdd N x z)) * (p y * q (zAdd N y z))) x]
    apply intFinSum_congr N
    intro d _
    have h1 : (d + x) % N = zAdd N x d := by unfold zAdd; rw [Nat.add_comm]
    have h2 : zAdd N (zAdd N x d) z = zAdd N (zAdd N x z) d := by
      unfold zAdd
      rw [Nat.add_mod ((x + d) % N), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((x + z) % N), Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    rw [h1, h2]
    grind
  rw [intFinSum_congr N hexp, intFinSum_swap]
  have hsw : ∀ x, x < N →
      intFinSum (fun z => intFinSum (fun d =>
        (p x * p (zAdd N x d)) * (q (zAdd N x z) * q (zAdd N (zAdd N x z) d))) N) N =
      intFinSum (fun d => (p x * p (zAdd N x d)) * intFinSum (fun y => q y * q (zAdd N y d)) N) N := by
    intro x _
    rw [intFinSum_swap]
    apply intFinSum_congr N
    intro d _
    rw [intFinSum_mul_left]
    congr 1
    have hc : intFinSum (fun z => q (zAdd N x z) * q (zAdd N (zAdd N x z) d)) N =
              intFinSum (fun z => q ((z + x) % N) * q (zAdd N ((z + x) % N) d)) N :=
      intFinSum_congr N (fun z _ => by unfold zAdd; rw [Nat.add_comm x z])
    rw [hc]
    exact intFinSum_mod_add_eq N hN (fun y => q y * q (zAdd N y d)) x
  rw [intFinSum_congr N hsw, intFinSum_swap]
  apply intFinSum_congr N
  intro d _
  rw [← intFinSum_mul_right]

/-- Exact convolution-vs-difference collision energy identity:
    `E2(p + q) = E2(p - q)`. -/
theorem E2_conv_eq_diff (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    E2 N (convZ N p q) = E2 N (diffZ N p q) := by
  rw [E2_diff_eq_inner_autocorr N hN p q]
  unfold E2 convZ diffZ
  have hexp : ∀ z, z < N →
      (intFinSum (fun x => p x * q (zSub N z x)) N) * (intFinSum (fun x => p x * q (zSub N z x)) N) =
      intFinSum (fun x => intFinSum (fun d =>
        (p x * p (zAdd N x d)) * (q (zSub N z x) * q (zSub N (zSub N z x) d))) N) N := by
    intro z _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr N
    intro x _
    rw [← intFinSum_mul_left]
    rw [← intFinSum_mod_add_eq N hN (fun y => (p x * q (zSub N z x)) * (p y * q (zSub N z y))) x]
    apply intFinSum_congr N
    intro d _
    have h1 : (d + x) % N = zAdd N x d := by unfold zAdd; rw [Nat.add_comm]
    have h2 : zSub N z (zAdd N x d) = zSub N (zSub N z x) d := by
      unfold zSub zAdd
      have hx_lt : x % N < N := Nat.mod_lt x hN
      have hd_lt : d % N < N := Nat.mod_lt d hN
      have hxd_lt : (x + d) % N < N := Nat.mod_lt (x + d) hN
      have hcong : ((N - (x + d) % N) + (x + d) % N) % N =
                   ((N - x % N) + (N - d % N) + (x + d) % N) % N := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hxd_lt), Nat.mod_self]
        rw [Nat.add_mod _ ((x + d) % N), Nat.mod_mod, ← Nat.add_mod]
        have hx := Nat.div_add_mod x N
        have hd := Nat.div_add_mod d N
        have he : (N - x % N) + (N - d % N) + (x + d) = (x / N + d / N + 2) * N := by grind
        rw [he, Nat.mul_mod_left]
      have hmod_eq : (N - (x + d) % N) % N = ((N - x % N) + (N - d % N)) % N :=
        mod_add_right_cancel N hN _ _ ((x + d) % N) hcong
      rw [Nat.add_mod z, Nat.mod_mod, hmod_eq, ← Nat.add_mod,
          Nat.add_mod ((z + (N - x % N)) % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h1, h2]
    grind
  rw [intFinSum_congr N hexp, intFinSum_swap]
  have hsw : ∀ x, x < N →
      intFinSum (fun z => intFinSum (fun d =>
        (p x * p (zAdd N x d)) * (q (zSub N z x) * q (zSub N (zSub N z x) d))) N) N =
      intFinSum (fun d => (p x * p (zAdd N x d)) * intFinSum (fun y => q y * q (zAdd N y d)) N) N := by
    intro x _
    rw [intFinSum_swap]
    apply intFinSum_congr N
    intro d _
    rw [intFinSum_mul_left]
    congr 1
    have hsh1 := intFinSum_mod_add_eq N hN (fun u => q u * q (zSub N u d)) (N - x % N)
    change intFinSum (fun z => q ((z + (N - x % N)) % N) * q (zSub N ((z + (N - x % N)) % N) d)) N = _
    rw [hsh1]
    rw [← intFinSum_mod_add_eq N hN (fun u => q u * q (zSub N u d)) d]
    apply intFinSum_congr N
    intro y hy
    rw [zSub_add_cancel N hN y d hy]
    unfold zAdd
    grind
  rw [intFinSum_congr N hsw, intFinSum_swap]
  apply intFinSum_congr N
  intro d _
  rw [← intFinSum_mul_right]

/-- Exact Rényi-2 Cauchy-Schwarz self-energy bound:
    `E2(p - q)^2 <= E2(p - p) * E2(q - q)`. -/
theorem E2_diff_sq_le_self (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    E2 N (diffZ N p q) * E2 N (diffZ N p q) <= E2 N (diffZ N p p) * E2 N (diffZ N q q) := by
  rw [E2_diff_eq_inner_autocorr N hN p q]
  exact int_cs_1d (diffZ N p p) (diffZ N q q) N

/-- Exact Rényi-2 data processing / convolution contraction:
    for every nonnegative `p >= 0` (`mass W_p = ∑ p`) and any `q`,
    `E2(p + q) <= W_p^2 * E2(q)`. -/
theorem E2_conv_le_right (N : Nat) (hN : 0 < N) (p q : Nat → Int) (hp : ∀ x, x < N → 0 <= p x) :
    E2 N (convZ N p q) <= massZ N p * massZ N p * E2 N q := by
  unfold E2 convZ massZ
  have hpt : ∀ z, z < N →
      (intFinSum (fun x => p x * q (zSub N z x)) N) * (intFinSum (fun x => p x * q (zSub N z x)) N) <=
      intFinSum p N * intFinSum (fun x => p x * (q (zSub N z x) * q (zSub N z x))) N :=
    fun z _ => int_weighted_cs_1d p (fun x => q (zSub N z x)) N hp
  have hsum := intFinSum_mono N hpt
  rw [intFinSum_mul_left, intFinSum_swap] at hsum
  have hx : ∀ x, x < N →
      intFinSum (fun z => p x * (q (zSub N z x) * q (zSub N z x))) N =
      p x * intFinSum (fun u => q u * q u) N := by
    intro x _
    rw [intFinSum_mul_left]
    congr 1
    exact intFinSum_mod_add_eq N hN (fun u => q u * q u) (N - x % N)
  rw [intFinSum_congr N hx, intFinSum_mul_right] at hsum
  have hre : intFinSum p N * (intFinSum p N * intFinSum (fun u => q u * q u) N) =
             intFinSum p N * intFinSum p N * intFinSum (fun u => q u * q u) N := by grind
  rw [← hre]
  exact hsum

theorem E2_diff_le_right (N : Nat) (hN : 0 < N) (p q : Nat → Int) (hp : ∀ x, x < N → 0 <= p x) :
    E2 N (diffZ N p q) <= massZ N p * massZ N p * E2 N q := by
  rw [← E2_conv_eq_diff N hN p q]
  exact E2_conv_le_right N hN p q hp

theorem E2_diff_le_left (N : Nat) (hN : 0 < N) (p q : Nat → Int) (hq : ∀ x, x < N → 0 <= q x) :
    E2 N (diffZ N p q) <= massZ N q * massZ N q * E2 N p := by
  have hcomm : E2 N (diffZ N p q) = E2 N (diffZ N q p) := by
    rw [E2_diff_eq_inner_autocorr N hN p q, E2_diff_eq_inner_autocorr N hN q p]
    apply intFinSum_congr N
    intro d _
    grind
  rw [hcomm]
  exact E2_diff_le_right N hN q p hq

/-- Exact Rényi-2 diagonal lower bound (subadditivity of collision entropy):
    for every nonnegative `p, r >= 0`, `E2(p) * E2(r) <= E2(p - r)`. -/
theorem E2_self_mul_le_diff (N : Nat) (hN : 0 < N) (p r : Nat → Int)
    (hp : ∀ x, x < N → 0 <= p x) (hr : ∀ x, x < N → 0 <= r x) :
    E2 N p * E2 N r <= E2 N (diffZ N p r) := by
  rw [E2_diff_eq_inner_autocorr N hN p r]
  have h0 : diffZ N p p 0 * diffZ N r r 0 = E2 N p * E2 N r := by
    unfold diffZ E2
    have h1 : ∀ f : Nat → Int, intFinSum (fun x => f x * f (zAdd N x 0)) N = intFinSum (fun x => f x * f x) N := by
      intro f
      apply intFinSum_congr N
      intro x hx
      unfold zAdd
      rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
    rw [h1 p, h1 r]
  rw [← h0]
  have hpt : ∀ d, d < N → (if d = 0 then diffZ N p p 0 * diffZ N r r 0 else 0) <= diffZ N p p d * diffZ N r r d := by
    intro d _
    by_cases hd0 : d = 0
    · subst hd0
      simp
    · simp only [hd0, ite_false]
      have hdp : 0 <= diffZ N p p d :=
        intFinSum_nonneg N (fun x hx => Int.mul_nonneg (hp x hx) (hp _ (Nat.mod_lt _ hN)))
      have hdr : 0 <= diffZ N r r d :=
        intFinSum_nonneg N (fun x hx => Int.mul_nonneg (hr x hx) (hr _ (Nat.mod_lt _ hN)))
      exact Int.mul_nonneg hdp hdr
  have hs := intFinSum_mono N hpt
  rw [intFinSum_indicator (fun _ => diffZ N p p 0 * diffZ N r r 0) 0 N hN] at hs
  exact hs

/-- Exact weak Rényi-2 Ruzsa triangle inequality:
    for every nonnegative `p, q, r >= 0`,
    `E2(p - q) * E2(q - r) <= W_q^4 * E2(p - r)`. -/
theorem E2_weak_ruzsa_triangle (N : Nat) (hN : 0 < N) (p q r : Nat → Int)
    (hp : ∀ x, x < N → 0 <= p x) (hq : ∀ x, x < N → 0 <= q x) (hr : ∀ x, x < N → 0 <= r x) :
    E2 N (diffZ N p q) * E2 N (diffZ N q r) <= (massZ N q) ^ 4 * E2 N (diffZ N p r) := by
  have h1 := E2_diff_le_left N hN p q hq
  have h2 := E2_diff_le_right N hN q r hq
  have h3 := E2_self_mul_le_diff N hN p r hp hr
  have hE2_nn : 0 <= E2 N (diffZ N q r) := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
  have hEp_nn : 0 <= E2 N p := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
  have hWq2_nn : 0 <= massZ N q * massZ N q := int_sq_nonneg _
  have hm := Int.mul_le_mul h1 h2 hE2_nn (Int.mul_nonneg hWq2_nn hEp_nn)
  have hre : (massZ N q * massZ N q * E2 N p) * (massZ N q * massZ N q * E2 N r) =
             (massZ N q) ^ 4 * (E2 N p * E2 N r) := by grind
  rw [hre] at hm
  have hWq4_nn : 0 <= (massZ N q) ^ 4 := by
    have hpow : (massZ N q) ^ 4 = (massZ N q * massZ N q) * (massZ N q * massZ N q) := by grind
    rw [hpow]
    exact int_sq_nonneg _
  exact Int.le_trans hm (Int.mul_le_mul_of_nonneg_left h3 hWq4_nn)

/-- Exact commutation of difference cross-correlation with kernel convolution on `Z/NZ`:
    `diffZ (convZ p K) (convZ q K) = convZ (diffZ p q) (diffZ K K)`. -/
theorem diff_conv_comm_kernel (N : Nat) (hN : 0 < N) (p q K : Nat → Int) (z : Nat) (hz : z < N) :
    diffZ N (convZ N p K) (convZ N q K) z = convZ N (diffZ N p q) (diffZ N K K) z := by
  have _ := hz
  unfold diffZ convZ
  have hl : intFinSum (fun x => intFinSum (fun a => p a * K (zSub N x a)) N *
              intFinSum (fun b => q b * K (zSub N (zAdd N x z) b)) N) N =
            intFinSum (fun a => intFinSum (fun b => intFinSum (fun x =>
              (p a * q b) * (K (zSub N x a) * K (zSub N (zAdd N x z) b))) N) N) N := by
    have h1 : ∀ x, x < N →
        intFinSum (fun a => p a * K (zSub N x a)) N * intFinSum (fun b => q b * K (zSub N (zAdd N x z) b)) N =
        intFinSum (fun a => intFinSum (fun b => (p a * q b) * (K (zSub N x a) * K (zSub N (zAdd N x z) b))) N) N := by
      intro x _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr N
      intro a _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro b _
      grind
    rw [intFinSum_congr N h1, intFinSum_swap]
    apply intFinSum_congr N
    intro a _
    exact intFinSum_swap _ N N
  rw [hl]
  have hinner : ∀ a, a < N →
      intFinSum (fun b => intFinSum (fun x => (p a * q b) * (K (zSub N x a) * K (zSub N (zAdd N x z) b))) N) N =
      intFinSum (fun u => (p a * q (zAdd N a u)) * intFinSum (fun y => K y * K (zAdd N y (zSub N z u))) N) N := by
    intro a _
    rw [← intFinSum_mod_add_eq N hN
      (fun b => intFinSum (fun x => (p a * q b) * (K (zSub N x a) * K (zSub N (zAdd N x z) b))) N) a]
    apply intFinSum_congr N
    intro u _
    have hb : (u + a) % N = zAdd N a u := by unfold zAdd; rw [Nat.add_comm]
    rw [hb, intFinSum_mul_left]
    congr 1
    rw [← intFinSum_mod_add_eq N hN (fun x => K (zSub N x a) * K (zSub N (zAdd N x z) (zAdd N a u))) a]
    apply intFinSum_congr N
    intro y hy
    have e1 : zSub N ((y + a) % N) a = y := zSub_add_cancel N hN y a hy
    have e2 : zSub N (zAdd N ((y + a) % N) z) (zAdd N a u) = zAdd N y (zSub N z u) := by
      unfold zSub zAdd
      rw [Nat.mod_mod (a + u) N]
      have hu_lt : u % N < N := Nat.mod_lt u hN
      have hau_lt : (a + u) % N < N := Nat.mod_lt (a + u) hN
      have hdiv_au := Nat.div_add_mod (a + u) N
      have hdiv_u := Nat.div_add_mod u N
      have hL : ((((y + a) % N + z) % N + (N - (a + u) % N)) + (a + u)) % N = (y + a + z) % N := by
        rw [Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
        have he1 : y + a + (z + (N - (a + u) % N + (a + u))) = (y + a + z) + ((a + u) / N + 1) * N := by grind
        rw [he1, Nat.add_mul_mod_self_right]
      have hR : ((y + (z + (N - u % N)) % N) + (a + u)) % N = (y + a + z) % N := by
        rw [Nat.add_assoc, ← Nat.add_mod_mod y, Nat.mod_add_mod, Nat.add_mod_mod]
        have he2 : y + (z + (N - u % N) + (a + u)) = (y + a + z) + (u / N + 1) * N := by grind
        rw [he2, Nat.add_mul_mod_self_right]
      exact mod_add_right_cancel N hN _ _ (a + u) (hL.trans hR.symm)
    rw [e1, e2]
  rw [intFinSum_congr N hinner, intFinSum_swap]
  apply intFinSum_congr N
  intro u _
  rw [← intFinSum_mul_right]

/-- Exact kernel-smoothing contraction on `Z/NZ`:
    for every `p, q` and every nonnegative smoothing kernel `K >= 0`,
    `E2((p * K) - (q * K)) <= W_K^4 * E2(p - q)`. -/
theorem E2_kernel_smoothing_mono (N : Nat) (hN : 0 < N) (p q K : Nat → Int)
    (hK : ∀ x, x < N → 0 <= K x) :
    E2 N (diffZ N (convZ N p K) (convZ N q K)) <= (massZ N K) ^ 4 * E2 N (diffZ N p q) := by
  have heq : E2 N (diffZ N (convZ N p K) (convZ N q K)) = E2 N (convZ N (diffZ N p q) (diffZ N K K)) := by
    unfold E2
    apply intFinSum_congr N
    intro z hz
    rw [diff_conv_comm_kernel N hN p q K z hz]
  rw [heq]
  have hcomm : E2 N (convZ N (diffZ N p q) (diffZ N K K)) = E2 N (convZ N (diffZ N K K) (diffZ N p q)) := by
    rw [E2_conv_eq_diff N hN, E2_conv_eq_diff N hN,
        E2_diff_eq_inner_autocorr N hN, E2_diff_eq_inner_autocorr N hN]
    apply intFinSum_congr N
    intro d _
    grind
  rw [hcomm]
  have hKK_nn : ∀ u, u < N → 0 <= diffZ N K K u := fun u _ =>
    intFinSum_nonneg N (fun x hx => Int.mul_nonneg (hK x hx) (hK _ (Nat.mod_lt _ hN)))
  have hdp := E2_conv_le_right N hN (diffZ N K K) (diffZ N p q) hKK_nn
  rw [diffZ_mass N hN K K] at hdp
  have hre : (massZ N K * massZ N K) * (massZ N K * massZ N K) = (massZ N K) ^ 4 := by grind
  rw [hre] at hdp
  exact hdp

/-! ### Part 3: Exact Refutation of Naive `W_q^2 * E2(q)` Rényi-2 Submodularity on `Z/12Z` -/

def p12 : Nat → Int := fun x => if x % 3 = 0 then 1 else 0
def r12 : Nat → Int := fun x => if x % 4 = 0 then 1 else 0
def q12 : Nat → Int := fun x => 3 * p12 x + 4 * r12 x

/-- Exact counterexample on `Z/12Z` refuting the naive `W_q^2 * E2(q)` Rényi-2 Ruzsa
    triangle inequality: with `p = 1_{3Z}`, `r = 1_{4Z}`, `q = 3p + 4r >= 0`,
    `W_q^2 * E2(q) * E2(p - r) = 746,496 < 870,912 = E2(p - q) * E2(q - r)`. -/
theorem renyi2_naive_submodularity_false_Z12 :
    massZ 12 q12 * massZ 12 q12 * E2 12 q12 * E2 12 (diffZ 12 p12 r12) <
      E2 12 (diffZ 12 p12 q12) * E2 12 (diffZ 12 q12 r12) := by
  decide

/-- Supplementary validity check: `p12`, `q12`, `r12` are non-negative on `Z/12Z` with
    strictly positive masses (`4`, `24`, `3`), also witnessing non-vacuity of
    `E2_weak_ruzsa_triangle` and `E2_kernel_smoothing_mono`. -/
theorem p12_q12_r12_valid :
    (∀ x, x < 12 → 0 <= p12 x) ∧
    (∀ x, x < 12 → 0 <= q12 x) ∧
    (∀ x, x < 12 → 0 <= r12 x) ∧
    0 < massZ 12 p12 ∧ 0 < massZ 12 q12 ∧ 0 < massZ 12 r12 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro x _
    unfold p12
    split <;> omega
  · intro x _
    unfold q12 p12 r12
    split <;> split <;> omega
  · intro x _
    unfold r12
    split <;> omega

/-- Supplementary exact-value certificate for the `Z/12Z` witness. -/
theorem renyi2_Z12_exact_values :
    massZ 12 q12 = 24 ∧
    E2 12 q12 = 108 ∧
    E2 12 (diffZ 12 p12 r12) = 12 ∧
    E2 12 (diffZ 12 p12 q12) = 1152 ∧
    E2 12 (diffZ 12 q12 r12) = 756 ∧
    massZ 12 q12 * massZ 12 q12 * E2 12 q12 * E2 12 (diffZ 12 p12 r12) = 746496 ∧
    E2 12 (diffZ 12 p12 q12) * E2 12 (diffZ 12 q12 r12) = 870912 := by
  decide

/-- Universal refutation of the naive Rényi-2 Ruzsa triangle inequality for
    non-negative positive-mass distributions on `Z/NZ`. -/
theorem not_renyi2_naive_submodularity :
    ¬ (∀ (N : Nat), 0 < N → ∀ (p q r : Nat → Int),
        (∀ x, x < N → 0 <= p x) →
        (∀ x, x < N → 0 <= q x) →
        (∀ x, x < N → 0 <= r x) →
        0 < massZ N p → 0 < massZ N q → 0 < massZ N r →
        E2 N (diffZ N p q) * E2 N (diffZ N q r) <=
          massZ N q * massZ N q * E2 N q * E2 N (diffZ N p r)) := by
  intro hall
  obtain ⟨hp, hq, hr, hmp, hmq, hmr⟩ := p12_q12_r12_valid
  have hle := hall 12 (by omega) p12 q12 r12 hp hq hr hmp hmq hmr
  have hlt := renyi2_naive_submodularity_false_Z12
  omega

end Erdos142.ZPFREntropicRuzsa
