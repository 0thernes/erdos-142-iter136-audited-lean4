set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M104 — Even-`k` Antisymmetric Positivity and Constant-Fiber Mixed-Factor Lower Bounds

- **Original atlas filename:** `M03_EvenK_AntisymPositivity_MixedFactorCore.lean`
- **Namespace:** `Erdos142.M03EvenKAntisymPositivity`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/elaboration errors (`natFinSum_swap` zero-case rewrite,
semicolon scoping inside `by omega` in `natFinSum_indicator` and index-splitting helpers,
`grind` integer-cast splitting in `nat_rounding_excess_cs`, modular-addition rewriting and
loop-order/beta-reduction in `k4AltCount_eq_mirrored`, and un-reduced `let`-bindings in the
two `m03_*` corollaries). No mathematical defects were found in any of the 18 original theorem
statements. All 18 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by supplementary helper/bridge/witness theorems
establishing universal sharpness of the integer rounding-excess Cauchy-Schwarz bound
(`nat_rounding_excess_cs_sharp`), the explicit constant-fiber reduction from a general
two-coordinate mixed model `mixedK4AltCount` (`mixedK4AltCount_const_fiber`,
`m03_mixed_const_fiber_lower_bound`), non-vacuity of the prime-modulus strict-positivity
hypotheses (`isPrimeNat_five`, `nonvacuity_m03_k4_pure_quadratic_factor`), exact counts for
the `Z/5Z` odd-`k` contrast witnesses (`odd_k_deficiency_exact_counts_z5`), and the exact
mod-5 equivalence between `s0 - 4*s1 + 6*s2 - 4*s3 + s4 ≡ 0 (mod 5)` and
`s0 + s1 + s2 + s3 + s4 ≡ 0 (mod 5)` (`k5_alt_binom_mod5_iff`).

**Exact formal boundary:** This module machine-checks finite counting identities and
elementary discrete Cauchy-Schwarz inequalities over `Nat` for mirrored congruences
`L(a) % M = L(b) % M`, their instantiation to the 4-variable alternating-binomial model
`(s0 + 3 * s2) % M = (s3 + 3 * s1) % M`, strict positivity `|S|^4 < p * k4AltCount p S` for
proper nonempty `S ⊂ Z/pZ` (`IsPrimeNat p`), constant-fiber lower bounds for mixed
`H × Z/MZ` models, and concrete `Z/5Z` deficiency witnesses at `k = 3` and `k = 5`. It does
not formalize Gowers-Wolf equidistribution of high-rank polynomial factors over `F_p^n`,
higher-order Fourier analysis, or density bounds for 4-AP-free subsets of `{1, ..., N}` or
`F_p^n`.
-/

namespace Erdos142.M03EvenKAntisymPositivity

/-! ### Part 1: Finite Sums & Exact Integer Rounding-Excess Cauchy-Schwarz -/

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
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem natFinSum_add_split (g : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum g (a + b) = natFinSum g a + natFinSum (fun r => g (a + r)) b
  | 0 => by simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_add_split g a b]
    omega

theorem natFinSum_mul_split (g : Nat → Nat) (M : Nat) :
    ∀ k, natFinSum g (M * k) = natFinSum (fun r => natFinSum (fun q => g (r + M * q)) k) M
  | 0 => by simp [natFinSum, natFinSum_zero]
  | k + 1 => by
    rw [Nat.mul_succ, natFinSum_add_split g (M * k) M, natFinSum_mul_split g M k, ← natFinSum_add]
    apply natFinSum_congr M
    intro r _
    simp only [natFinSum, Nat.add_comm r (M * k)]

/-- Consecutive-integer inequality in `Nat`: `∀ x q, (2*q + 1) * x <= x * x + q * (q + 1)`. -/
theorem nat_consec_sq_bound (x q : Nat) : (2 * q + 1) * x <= x * x + q * (q + 1) := by
  by_cases h : x <= q
  · have hq : q = x + (q - x) := by omega
    have hpoly : ∀ a d : Nat,
        (2 * (a + d) + 1) * a + (d * d + d) = a * a + (a + d) * (a + d + 1) := by
      intro a d
      grind
    have heq := hpoly x (q - x)
    rw [← hq] at heq
    omega
  · have hx : x = q + 1 + (x - (q + 1)) := by omega
    have hpoly : ∀ a d : Nat,
        (2 * a + 1) * (a + 1 + d) + (d * d + d) = (a + 1 + d) * (a + 1 + d) + a * (a + 1) := by
      intro a d
      grind
    have heq := hpoly q (x - (q + 1))
    rw [← hx] at heq
    omega

/-- **MAIN THEOREM 1 (EXACT INTEGER ROUNDING-EXCESS CAUCHY-SCHWARZ)**:
    For every `M >= 1` and every `r : Nat → Nat` with `S_tot = ∑_{t < M} r t` and `rem = S_tot % M`:
      `S_tot^2 + rem * (M - rem) <= M * ∑_{t < M} (r t)^2`. -/
theorem nat_rounding_excess_cs (M : Nat) (hM : 0 < M) (r : Nat → Nat) :
    let S_tot := natFinSum r M
    let rem := S_tot % M
    S_tot * S_tot + rem * (M - rem) <= M * natFinSum (fun t => r t * r t) M := by
  intro S_tot rem
  let q := S_tot / M
  have hdiv : M * q + rem = S_tot := Nat.div_add_mod S_tot M
  have hrem_lt : rem < M := Nat.mod_lt S_tot hM
  have hMsplit : (M - rem) + rem = M := by omega
  have hsum := natFinSum_mono M (fun t _ => nat_consec_sq_bound (r t) q)
  rw [natFinSum_mul_left, natFinSum_add, natFinSum_const] at hsum
  have hmul : M * ((2 * q + 1) * S_tot) <= M * (natFinSum (fun t => r t * r t) M + M * (q * (q + 1))) :=
    Nat.mul_le_mul_left M hsum
  have hpoly : ∀ d a b : Nat,
      (d + a) * ((2 * b + 1) * ((d + a) * b + a)) =
      ((d + a) * b + a) * ((d + a) * b + a) + a * d + (d + a) * ((d + a) * (b * (b + 1))) := by
    intro d a b
    grind
  have hid := hpoly (M - rem) rem q
  rw [hMsplit, hdiv] at hid
  rw [hid, Nat.mul_add M] at hmul
  exact Nat.le_of_add_le_add_right hmul

/-- Universal sharpness of `nat_rounding_excess_cs`: for every `M >= 1` and every total `S_tot`,
    the balanced rounding profile attains exact equality in `nat_rounding_excess_cs`. -/
theorem nat_rounding_excess_cs_sharp (M S_tot : Nat) (hM : 0 < M) :
    ∃ r : Nat → Nat,
      natFinSum r M = S_tot ∧
      S_tot * S_tot + (S_tot % M) * (M - S_tot % M) = M * natFinSum (fun t => r t * r t) M := by
  let q := S_tot / M
  let rem := S_tot % M
  let r : Nat → Nat := fun t => if t < rem then q + 1 else q
  have hdiv : M * q + rem = S_tot := Nat.div_add_mod S_tot M
  have hrem_lt : rem < M := Nat.mod_lt S_tot hM
  have hMsplit : rem + (M - rem) = M := by omega
  have hsum_r : natFinSum r M = S_tot := by
    have hsplit : natFinSum r M = natFinSum r (rem + (M - rem)) := by rw [hMsplit]
    rw [hsplit, natFinSum_add_split]
    have h1 : natFinSum r rem = rem * (q + 1) := by
      calc natFinSum r rem
          = natFinSum (fun _ => q + 1) rem := natFinSum_congr rem (fun i hi => by simp [r, hi])
        _ = rem * (q + 1) := natFinSum_const (q + 1) rem
    have h2 : natFinSum (fun t => r (rem + t)) (M - rem) = (M - rem) * q := by
      calc natFinSum (fun t => r (rem + t)) (M - rem)
          = natFinSum (fun _ => q) (M - rem) := natFinSum_congr (M - rem) (fun i _ => by
              have hnot : ¬ (rem + i < rem) := by omega
              simp [r, hnot])
        _ = (M - rem) * q := natFinSum_const q (M - rem)
    rw [h1, h2]
    have hpoly : ∀ a d b : Nat, a * (b + 1) + d * b = (a + d) * b + a := by
      intro a d b
      grind
    rw [hpoly rem (M - rem) q, hMsplit, hdiv]
  have hsum_sq : natFinSum (fun t => r t * r t) M = rem * ((q + 1) * (q + 1)) + (M - rem) * (q * q) := by
    have hsplit : natFinSum (fun t => r t * r t) M = natFinSum (fun t => r t * r t) (rem + (M - rem)) := by
      rw [hMsplit]
    rw [hsplit, natFinSum_add_split]
    have h1 : natFinSum (fun t => r t * r t) rem = rem * ((q + 1) * (q + 1)) := by
      calc natFinSum (fun t => r t * r t) rem
          = natFinSum (fun _ => (q + 1) * (q + 1)) rem := natFinSum_congr rem (fun i hi => by simp [r, hi])
        _ = rem * ((q + 1) * (q + 1)) := natFinSum_const ((q + 1) * (q + 1)) rem
    have h2 : natFinSum (fun t => r (rem + t) * r (rem + t)) (M - rem) = (M - rem) * (q * q) := by
      calc natFinSum (fun t => r (rem + t) * r (rem + t)) (M - rem)
          = natFinSum (fun _ => q * q) (M - rem) := natFinSum_congr (M - rem) (fun i _ => by
              have hnot : ¬ (rem + i < rem) := by omega
              simp [r, hnot])
        _ = (M - rem) * (q * q) := natFinSum_const (q * q) (M - rem)
    rw [h1, h2]
  refine ⟨r, hsum_r, ?_⟩
  rw [hsum_sq]
  have hpoly : ∀ a d b : Nat,
      ((a + d) * b + a) * ((a + d) * b + a) + a * d =
      (a + d) * (a * ((b + 1) * (b + 1)) + d * (b * b)) := by
    intro a d b
    grind
  have hid := hpoly rem (M - rem) q
  rw [hMsplit, hdiv] at hid
  exact hid

/-! ### Part 2: Universal Even-`k = 2m` Mirrored Alternating-Binomial Energy Positivity -/

/-- For any domain of `D` half-tuples (`0 <= a < D`), weight-bucket function `L : Nat → Nat` (mod `M`),
    and indicator `inHalf : Nat → Bool`, the mirrored `2m`-tuple equation `L(a) % M = L(b) % M`
    counts `∑_{a, b < D, inHalf a, inHalf b, L a % M = L b % M} 1 = ∑_{t < M} R(t)^2`. -/
def mirroredPairCount (M D : Nat) (inHalf : Nat → Bool) (L : Nat → Nat) : Nat :=
  natFinSum (fun a => natFinSum (fun b =>
    if inHalf a && inHalf b && decide (L a % M = L b % M) then 1 else 0) D) D

def bucketCount (M D : Nat) (inHalf : Nat → Bool) (L : Nat → Nat) (t : Nat) : Nat :=
  natFinSum (fun a => if inHalf a && decide (L a % M = t) then 1 else 0) D

/-- Exact mirrored-pair energy identity:
    `mirroredPairCount M D inHalf L = ∑_{t < M} (bucketCount M D inHalf L t)^2`. -/
theorem mirroredPairCount_eq_bucket_sq_sum (M D : Nat) (hM : 0 < M) (inHalf : Nat → Bool) (L : Nat → Nat) :
    mirroredPairCount M D inHalf L =
      natFinSum (fun t => bucketCount M D inHalf L t * bucketCount M D inHalf L t) M := by
  unfold mirroredPairCount bucketCount
  have hrhs : natFinSum (fun t =>
      natFinSum (fun a => if inHalf a && decide (L a % M = t) then 1 else 0) D *
      natFinSum (fun b => if inHalf b && decide (L b % M = t) then 1 else 0) D) M =
    natFinSum (fun a => natFinSum (fun b =>
      natFinSum (fun t =>
        (if inHalf a && decide (L a % M = t) then 1 else 0) *
        (if inHalf b && decide (L b % M = t) then 1 else 0)) M) D) D := by
    have hstep1 : ∀ t, t < M →
        natFinSum (fun a => if inHalf a && decide (L a % M = t) then 1 else 0) D *
        natFinSum (fun b => if inHalf b && decide (L b % M = t) then 1 else 0) D =
        natFinSum (fun a => natFinSum (fun b =>
          (if inHalf a && decide (L a % M = t) then 1 else 0) *
          (if inHalf b && decide (L b % M = t) then 1 else 0)) D) D := by
      intro t _
      rw [← natFinSum_mul_right]
      apply natFinSum_congr D
      intro a _
      rw [natFinSum_mul_left]
    rw [natFinSum_congr M hstep1, natFinSum_swap]
    apply natFinSum_congr D
    intro a _
    rw [natFinSum_swap]
  rw [hrhs]
  apply natFinSum_congr D
  intro a _
  apply natFinSum_congr D
  intro b _
  have hlt_a : L a % M < M := Nat.mod_lt (L a) hM
  cases ha : inHalf a
  · simp [natFinSum_zero]
  · cases hb : inHalf b
    · simp [natFinSum_zero]
    · simp only [Bool.true_and]
      have hc : ∀ t, t < M →
          (if decide (L a % M = t) then 1 else 0) * (if decide (L b % M = t) then 1 else 0) =
          if t = L a % M then (if decide (L a % M = L b % M) then 1 else 0) else 0 := by
        intro t _
        by_cases ht : t = L a % M
        · subst ht
          by_cases hab : L a % M = L b % M <;> simp [hab, eq_comm]
        · have hne : L a % M ≠ t := Ne.symm ht
          simp [ht, hne]
      rw [natFinSum_congr M hc, natFinSum_indicator _ (L a % M) M hlt_a]

theorem bucketCount_sum_eq_halfCard (M D : Nat) (hM : 0 < M) (inHalf : Nat → Bool) (L : Nat → Nat) :
    natFinSum (bucketCount M D inHalf L) M = natFinSum (fun a => if inHalf a then 1 else 0) D := by
  unfold bucketCount
  rw [natFinSum_swap]
  apply natFinSum_congr D
  intro a _
  cases ha : inHalf a
  · simp [natFinSum_zero]
  · simp only [Bool.true_and, ite_true]
    have hc : ∀ t, t < M → (if decide (L a % M = t) then 1 else 0) = if t = L a % M then 1 else 0 := by
      intro t _
      by_cases he : t = L a % M <;> simp [he, eq_comm]
    rw [natFinSum_congr M hc, natFinSum_indicator (fun _ => 1) (L a % M) M (Nat.mod_lt (L a) hM)]

/-- **MAIN THEOREM 2 (UNIVERSAL EVEN-`k = 2m` POLYNOMIAL-FACTOR ENERGY POSITIVITY WITH ROUNDING EXCESS)**:
    For every `M >= 1`, every half-space size `D`, any half-tuple subset `inHalf` (e.g. `S^m` of size `|S|^m`),
    and any alternating half-weight map `L`:
      `H^2 + (H % M) * (M - H % M) <= M * mirroredPairCount M D inHalf L` (`H = |inHalf|`). -/
theorem universal_even_k_antisym_energy_positivity (M D : Nat) (hM : 0 < M) (inHalf : Nat → Bool) (L : Nat → Nat) :
    let H := natFinSum (fun a => if inHalf a then 1 else 0) D
    H * H + (H % M) * (M - H % M) <= M * mirroredPairCount M D inHalf L := by
  intro H
  rw [mirroredPairCount_eq_bucket_sq_sum M D hM inHalf L]
  have hcs := nat_rounding_excess_cs M hM (bucketCount M D inHalf L)
  rw [bucketCount_sum_eq_halfCard M D hM inHalf L] at hcs
  exact hcs

/-! ### Part 3: Concrete `M03` (`k = 4`) Strict Prime-Factor Positivity & Mixed-Factor Lower Bound -/

def k4AltCount (M : Nat) (S : Nat → Bool) : Nat :=
  natFinSum (fun s0 => natFinSum (fun s1 => natFinSum (fun s2 => natFinSum (fun s3 =>
    if S s0 && S s1 && S s2 && S s3 && decide ((s0 + 3 * s2) % M = (s3 + 3 * s1) % M) then 1 else 0) M) M) M) M

def cardMod (M : Nat) (S : Nat → Bool) : Nat :=
  natFinSum (fun x => if S x then 1 else 0) M

def IsPrimeNat (p : Nat) : Prop :=
  2 <= p ∧ ∀ a b : Nat, p ∣ (a * b) → p ∣ a ∨ p ∣ b

theorem cardMod_prod_sq (M : Nat) (hM : 0 < M) (S : Nat → Bool) :
    natFinSum (fun idx => if S (idx % M) && S (idx / M) then 1 else 0) (M * M) =
      cardMod M S * cardMod M S := by
  rw [natFinSum_mul_split _ M M]
  unfold cardMod
  have hr : ∀ r, r < M →
      natFinSum (fun q => if S ((r + M * q) % M) && S ((r + M * q) / M) then 1 else 0) M =
      (if S r then 1 else 0) * natFinSum (fun q => if S q then 1 else 0) M := by
    intro r hr
    have hc : ∀ q, q < M →
        (if S ((r + M * q) % M) && S ((r + M * q) / M) then 1 else 0) =
        (if S r then 1 else 0) * (if S q then 1 else 0) := by
      intro q _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr, Nat.zero_add]
      cases S r <;> cases S q <;> simp
    rw [natFinSum_congr M hc, natFinSum_mul_left]
  rw [natFinSum_congr M hr, natFinSum_mul_right]

theorem k4AltCount_eq_mirrored (M : Nat) (hM : 0 < M) (S : Nat → Bool) :
    k4AltCount M S = mirroredPairCount M (M * M) (fun idx => S (idx % M) && S (idx / M))
      (fun idx => (idx % M + (M - 3 % M) * (idx / M)) % M) := by
  have hmod_equiv : ∀ s0 s1 s2 s3,
      ((s0 + (M - 3 % M) * s1) % M = (s3 + (M - 3 % M) * s2) % M) ↔
      ((s0 + 3 * s2) % M = (s3 + 3 * s1) % M) := by
    intro s0 s1 s2 s3
    let c := 3 % M
    have hc : c < M := Nat.mod_lt 3 hM
    have hmc : M - c + c = M := Nat.sub_add_cancel (by omega)
    have hmul_c : ∀ x, ((M - c) * x + c * x) % M = 0 := fun x => by
      rw [← Nat.add_mul, hmc, Nat.mul_mod_right]
    have h3_c : ∀ x, (3 * x) % M = (c * x) % M := fun x => by
      dsimp only [c]
      rw [Nat.mul_mod 3 x, Nat.mul_mod (3 % M) x, Nat.mod_mod]
    have hadd_mod_zero : ∀ a b, b % M = 0 → (a + b) % M = a % M := fun a b hb => by
      rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
    have hadd_congr : ∀ a b k, a % M = b % M → (a + k) % M = (b + k) % M := fun a b k h => by
      rw [Nat.add_mod a k, h, ← Nat.add_mod b k]
    have h3_replace : ∀ a x, (a + 3 * x) % M = (a + c * x) % M := fun a x => by
      rw [Nat.add_mod a (3 * x), h3_c x, ← Nat.add_mod a (c * x)]
    constructor
    · intro h
      have h1 := hadd_congr _ _ (c * s1 + c * s2) h
      have hL : (s0 + (M - c) * s1 + (c * s1 + c * s2)) % M = (s0 + 3 * s2) % M := by
        have re : s0 + (M - c) * s1 + (c * s1 + c * s2) =
            (s0 + c * s2) + ((M - c) * s1 + c * s1) := by omega
        rw [re, hadd_mod_zero _ _ (hmul_c s1), ← h3_replace]
      have hR : (s3 + (M - c) * s2 + (c * s1 + c * s2)) % M = (s3 + 3 * s1) % M := by
        have re : s3 + (M - c) * s2 + (c * s1 + c * s2) =
            (s3 + c * s1) + ((M - c) * s2 + c * s2) := by omega
        rw [re, hadd_mod_zero _ _ (hmul_c s2), ← h3_replace]
      rw [hL, hR] at h1
      exact h1
    · intro h
      have h1 := hadd_congr _ _ ((M - c) * s1 + (M - c) * s2) h
      have hL : (s0 + 3 * s2 + ((M - c) * s1 + (M - c) * s2)) % M = (s0 + (M - c) * s1) % M := by
        have h1' : (s0 + 3 * s2 + ((M - c) * s1 + (M - c) * s2)) % M =
            (s0 + c * s2 + ((M - c) * s1 + (M - c) * s2)) % M :=
          hadd_congr _ _ _ (h3_replace s0 s2)
        have re : s0 + c * s2 + ((M - c) * s1 + (M - c) * s2) =
            (s0 + (M - c) * s1) + ((M - c) * s2 + c * s2) := by omega
        rw [h1', re, hadd_mod_zero _ _ (hmul_c s2)]
      have hR : (s3 + 3 * s1 + ((M - c) * s1 + (M - c) * s2)) % M = (s3 + (M - c) * s2) % M := by
        have h1' : (s3 + 3 * s1 + ((M - c) * s1 + (M - c) * s2)) % M =
            (s3 + c * s1 + ((M - c) * s1 + (M - c) * s2)) % M :=
          hadd_congr _ _ _ (h3_replace s3 s1)
        have re : s3 + c * s1 + ((M - c) * s1 + (M - c) * s2) =
            (s3 + (M - c) * s2) + ((M - c) * s1 + c * s1) := by omega
        rw [h1', re, hadd_mod_zero _ _ (hmul_c s1)]
      rw [hL, hR] at h1
      exact h1
  unfold mirroredPairCount k4AltCount
  rw [natFinSum_mul_split _ M M]
  apply natFinSum_congr M
  intro s0 hs0
  apply natFinSum_congr M
  intro s1 hs1
  rw [natFinSum_mul_split _ M M, natFinSum_swap]
  apply natFinSum_congr M
  intro s3 hs3
  apply natFinSum_congr M
  intro s2 hs2
  dsimp only
  have ma : (s0 + M * s1) % M = s0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0]
  have da : (s0 + M * s1) / M = s1 := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hs0, Nat.zero_add]
  have mb : (s3 + M * s2) % M = s3 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs3]
  have db : (s3 + M * s2) / M = s2 := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hs3, Nat.zero_add]
  simp only [ma, da, mb, db, Nat.mod_mod]
  by_cases heq : (s0 + 3 * s2) % M = (s3 + 3 * s1) % M
  · have heq' := (hmod_equiv s0 s1 s2 s3).mpr heq
    cases S s0 <;> cases S s1 <;> cases S s2 <;> cases S s3 <;> simp [heq, heq']
  · have heq' : (s0 + (M - 3 % M) * s1) % M ≠ (s3 + (M - 3 % M) * s2) % M :=
      fun h => heq ((hmod_equiv s0 s1 s2 s3).mp h)
    cases S s0 <;> cases S s1 <;> cases S s2 <;> cases S s3 <;> simp [heq, heq']

/-- **MAIN THEOREM 3 (`M03` PURE QUADRATIC-FACTOR MODEL STRICT POSITIVITY ON ANY PRIME `p`)**:
    For every prime `p` (`IsPrimeNat p`) and every proper nonempty `S ⊂ Z/pZ` (`0 < |S| < p`):
      `|S|^4 < p * k4AltCount p S`. -/
theorem m03_k4_pure_quadratic_factor_strict_positivity (p : Nat) (hp : IsPrimeNat p) (S : Nat → Bool)
    (hpos : 0 < cardMod p S) (hprop : cardMod p S < p) :
    cardMod p S * cardMod p S * cardMod p S * cardMod p S < p * k4AltCount p S := by
  have hp0 : 0 < p := by
    have := hp.1
    omega
  rw [k4AltCount_eq_mirrored p hp0 S]
  have hmain := universal_even_k_antisym_energy_positivity p (p * p) hp0
    (fun idx => S (idx % p) && S (idx / p))
    (fun idx => (idx % p + (p - 3 % p) * (idx / p)) % p)
  dsimp only at hmain
  rw [cardMod_prod_sq p hp0 S] at hmain
  have hnot_div : (cardMod p S * cardMod p S) % p ≠ 0 := by
    intro h0
    have hd : p ∣ (cardMod p S * cardMod p S) :=
      ⟨(cardMod p S * cardMod p S) / p, by
        have := Nat.div_add_mod (cardMod p S * cardMod p S) p
        omega⟩
    have hps : p ∣ cardMod p S := by
      cases hp.2 _ _ hd with
      | inl h => exact h
      | inr h => exact h
    match hps with
    | ⟨q, hq⟩ =>
      cases q with
      | zero =>
        simp at hq
        omega
      | succ r =>
        rw [Nat.mul_succ] at hq
        have hnn : 0 <= p * r := Nat.zero_le _
        omega
  have hrem_lt : (cardMod p S * cardMod p S) % p < p := Nat.mod_lt _ hp0
  have hex_pos : 0 < ((cardMod p S * cardMod p S) % p) * (p - (cardMod p S * cardMod p S) % p) :=
    Nat.mul_pos (by omega) (by omega)
  have hre : cardMod p S * cardMod p S * (cardMod p S * cardMod p S) =
      cardMod p S * cardMod p S * cardMod p S * cardMod p S := by grind
  rw [hre] at hmain
  omega

/-- **MAIN THEOREM 4 (`M03` CONSTANT-FIBER MIXED-FACTOR LOWER BOUND)**:
    Constant-fiber mixed 4-AP count over `H × Z/MZ` satisfies
    `H^2 * |S0|^4 <= M * ∑_{u < H} ∑_{v < H} k4AltCount M S0`. -/
theorem m03_mixed_factor_deficiency_forces_linear_coupling (H M : Nat) (hM : 0 < M) (S0 : Nat → Bool) :
    H * H * (cardMod M S0 * cardMod M S0 * cardMod M S0 * cardMod M S0) <=
    M * natFinSum (fun _ => natFinSum (fun _ => k4AltCount M S0) H) H := by
  have hinner : natFinSum (fun _ => natFinSum (fun _ => k4AltCount M S0) H) H = H * H * k4AltCount M S0 := by
    rw [natFinSum_congr H (fun _ _ => natFinSum_const (k4AltCount M S0) H), natFinSum_const]
    grind
  rw [hinner, k4AltCount_eq_mirrored M hM S0]
  have hmain := universal_even_k_antisym_energy_positivity M (M * M) hM
    (fun idx => S0 (idx % M) && S0 (idx / M))
    (fun idx => (idx % M + (M - 3 % M) * (idx / M)) % M)
  dsimp only at hmain
  rw [cardMod_prod_sq M hM S0] at hmain
  have h1 : cardMod M S0 * cardMod M S0 * cardMod M S0 * cardMod M S0 <=
      M * mirroredPairCount M (M * M) (fun idx => S0 (idx % M) && S0 (idx / M))
        (fun idx => (idx % M + (M - 3 % M) * (idx / M)) % M) := by
    have hre : cardMod M S0 * cardMod M S0 * (cardMod M S0 * cardMod M S0) =
        cardMod M S0 * cardMod M S0 * cardMod M S0 * cardMod M S0 := by grind
    rw [hre] at hmain
    omega
  have h2 := Nat.mul_le_mul_left (H * H) h1
  have hR : H * H * (M * mirroredPairCount M (M * M) (fun idx => S0 (idx % M) && S0 (idx / M))
              (fun idx => (idx % M + (M - 3 % M) * (idx / M)) % M)) =
            M * (H * H * mirroredPairCount M (M * M) (fun idx => S0 (idx % M) && S0 (idx / M))
              (fun idx => (idx % M + (M - 3 % M) * (idx / M)) % M)) := by grind
  rw [hR] at h2
  exact h2

/-- Explicit two-coordinate mixed linear-quadratic 4-AP model count on `Z/HZ × Z/MZ`. -/
def mixedK4AltCount (H M : Nat) (S_mix : Nat → Nat → Bool) : Nat :=
  natFinSum (fun u => natFinSum (fun v =>
    natFinSum (fun s0 => natFinSum (fun s1 => natFinSum (fun s2 => natFinSum (fun s3 =>
      if S_mix (u % H) s0 && S_mix ((u + v) % H) s1 &&
         S_mix ((u + 2 * v) % H) s2 && S_mix ((u + 3 * v) % H) s3 &&
         decide ((s0 + 3 * s2) % M = (s3 + 3 * s1) % M)
      then 1 else 0) M) M) M) M) H) H

/-- Bridge lemma: whenever a mixed model `S_mix` has constant linear fibers (`∀ w < H, S_mix w = S0`),
    its full mixed 4-AP count equals the constant-fiber double sum of `k4AltCount M S0`. -/
theorem mixedK4AltCount_const_fiber (H M : Nat) (S_mix : Nat → Nat → Bool) (S0 : Nat → Bool)
    (hconst : ∀ w, w < H → S_mix w = S0) :
    mixedK4AltCount H M S_mix = natFinSum (fun _ => natFinSum (fun _ => k4AltCount M S0) H) H := by
  cases H with
  | zero => simp [mixedK4AltCount, natFinSum]
  | succ H' =>
    have hH : 0 < H' + 1 := Nat.succ_pos H'
    unfold mixedK4AltCount k4AltCount
    apply natFinSum_congr (H' + 1)
    intro u _
    apply natFinSum_congr (H' + 1)
    intro v _
    have h0 : S_mix (u % (H' + 1)) = S0 := hconst _ (Nat.mod_lt _ hH)
    have h1 : S_mix ((u + v) % (H' + 1)) = S0 := hconst _ (Nat.mod_lt _ hH)
    have h2 : S_mix ((u + 2 * v) % (H' + 1)) = S0 := hconst _ (Nat.mod_lt _ hH)
    have h3 : S_mix ((u + 3 * v) % (H' + 1)) = S0 := hconst _ (Nat.mod_lt _ hH)
    simp only [h0, h1, h2, h3]

/-- Full constant-fiber lower bound directly on `mixedK4AltCount H M S_mix`. -/
theorem m03_mixed_const_fiber_lower_bound (H M : Nat) (hM : 0 < M)
    (S_mix : Nat → Nat → Bool) (S0 : Nat → Bool) (hconst : ∀ w, w < H → S_mix w = S0) :
    H * H * (cardMod M S0 * cardMod M S0 * cardMod M S0 * cardMod M S0) <=
    M * mixedK4AltCount H M S_mix := by
  rw [mixedK4AltCount_const_fiber H M S_mix S0 hconst]
  exact m03_mixed_factor_deficiency_forces_linear_coupling H M hM S0

/-! ### Part 4: Exact Odd-`k` (`k = 3` and `k = 5`) Deficiency Contrast Witnesses on `Z/5Z` -/

def set013 (x : Nat) : Bool := x == 0 || x == 1 || x == 3
def set01 (x : Nat) : Bool := x == 0 || x == 1

/-- Non-vacuity witness: `5` satisfies `IsPrimeNat 5`. -/
theorem isPrimeNat_five : IsPrimeNat 5 := by
  refine ⟨by omega, ?_⟩
  intro a b h
  rcases h with ⟨k, hk⟩
  have hmod : (a * b) % 5 = 0 := by
    rw [hk, Nat.mul_mod_right]
  rw [Nat.mul_mod] at hmod
  have ha : a % 5 < 5 := Nat.mod_lt a (by omega)
  have hb : b % 5 < 5 := Nat.mod_lt b (by omega)
  have h5 : ∀ x y : Fin 5, (x.val * y.val) % 5 = 0 → x.val = 0 ∨ y.val = 0 := by decide
  have hor : a % 5 = 0 ∨ b % 5 = 0 := h5 ⟨a % 5, ha⟩ ⟨b % 5, hb⟩ hmod
  cases hor with
  | inl ha0 => exact Or.inl ⟨a / 5, by have := Nat.div_add_mod a 5; omega⟩
  | inr hb0 => exact Or.inr ⟨b / 5, by have := Nat.div_add_mod b 5; omega⟩

/-- Non-vacuity of `m03_k4_pure_quadratic_factor_strict_positivity`: `p = 5`, `S = set01`
    satisfies `IsPrimeNat p` and `0 < cardMod p S < p` (`cardMod 5 set01 = 2`). -/
theorem nonvacuity_m03_k4_pure_quadratic_factor :
    ∃ p S, IsPrimeNat p ∧ 0 < cardMod p S ∧ cardMod p S < p :=
  ⟨5, set01, isPrimeNat_five, by decide, by decide⟩

/-- Mod-5 equivalence confirming that `(a + b + c + d + e) % 5 = 0` in
    `odd_k_deficiency_contrast_z5` is the exact `k = 5` alternating-binomial constraint
    `a - 4*b + 6*c - 4*d + e ≡ 0 (mod 5)`. -/
theorem k5_alt_binom_mod5_iff (a b c d e : Nat) :
    (a + 6 * c + e) % 5 = (4 * b + 4 * d) % 5 ↔ (a + b + c + d + e) % 5 = 0 := by
  omega

/-- Exact count verification for the `Z/5Z` odd-`k` witnesses (`5` solutions for `k = 3`
    on `{0, 1, 3}` and `2` solutions for `k = 5` on `{0, 1}`). -/
theorem odd_k_deficiency_exact_counts_z5 :
    (natFinSum (fun a => natFinSum (fun b => natFinSum (fun c =>
      if set013 a && set013 b && set013 c && decide ((a + c) % 5 = (2 * b) % 5) then 1 else 0) 5) 5) 5 = 5) ∧
    (natFinSum (fun a => natFinSum (fun b => natFinSum (fun c => natFinSum (fun d => natFinSum (fun e =>
      if set01 a && set01 b && set01 c && set01 d && set01 e && decide ((a + b + c + d + e) % 5 = 0) then 1 else 0) 5) 5) 5) 5) 5 = 2) := by
  decide

/-- **MAIN THEOREM 5 (EXACT ODD-`k` DEFICIENCY CONTRAST ON `Z/5Z`, kernel-checked via `decide`)**:
    Unlike even `k = 4, 6` (which always satisfy `5 * N >= |S|^k`), odd `k = 3` (`5 * 5 = 25 < 27 = 3^3`)
    and odd `k = 5` (`5 * 2 = 10 < 32 = 2^5`, `31.25%`) drop strictly below random density. -/
theorem odd_k_deficiency_contrast_z5 :
    (5 * natFinSum (fun a => natFinSum (fun b => natFinSum (fun c =>
      if set013 a && set013 b && set013 c && decide ((a + c) % 5 = (2 * b) % 5) then 1 else 0) 5) 5) 5 < 3 ^ 3) ∧
    (5 * natFinSum (fun a => natFinSum (fun b => natFinSum (fun c => natFinSum (fun d => natFinSum (fun e =>
      if set01 a && set01 b && set01 c && set01 d && set01 e && decide ((a + b + c + d + e) % 5 = 0) then 1 else 0) 5) 5) 5) 5) 5 < 2 ^ 5) := by
  decide

end Erdos142.M03EvenKAntisymPositivity
