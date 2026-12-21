set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M106 — Exact Capped Pythagorean Regularity Ceiling and Constant-1 Relative `U^3` GvN on `F_5^n`

- **Original atlas filename:** `M03_PythagoreanCappedReg_RelativeU3Core.lean`
- **Namespace:** `Erdos142.M03PythagoreanCappedRelU3`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/elaboration errors (`intFinSum_swap` zero-case rewrite,
semicolon scoping inside `by omega`/`by simp`/`by grind` blocks in `intFinSum_base5_split`,
`int_sq_nonneg`, `int_cs_1d`, `int_cs_2d`, `int_cs_3d`, and `m03_relative_u3_gvn_sharp_const1`,
`Int.le_total 1 S` missing the `S = 1` branch in `int_cs_1d`/`int_cs_2d`, over-broad
`unfold f5Add` unfolding the inductive call in `intFinSum_f5_translate`/`scale2`/`scale3`,
and associative-rewrite direction `← f5Add_assoc` in `m03_relative_u3_gvn_sharp_const1`).
No mathematical defects were found in any of the 26 original theorem statements. All 26
original theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core, accompanied by six supplementary non-vacuity and sharpness theorems witnessing joint
satisfiability of all conditional hypotheses and sharpness of both main bounds.

**Exact formal boundary:** This module machine-checks (1) finite-sum algebra and 1D/2D/3D
integer Cauchy–Schwarz inequalities; (2) the exact `(q+p)/q`-capped Pythagorean telescoping
energy ceiling and its halting/atom-jump dichotomy for finite orthogonal refinement sequences
over `Int`, together with concrete `p = 1, q = 5` (`1.20x`) and `p = 1, q = 4` non-vacuity
and sharpness witnesses; and (3) `F_5^n` digitwise abelian arithmetic, translation and
invertible scaling invariance (`2` and `3` mod `5`), the exact constant-1 unbounded relative
`U^3` generalized von Neumann inequality
`(T4_rel n A h)^8 <= 5^n * |A|^8 * U2_f5 n (indA A) * U3_f5 n h` (shown sharp with equality
in every dimension `n : Nat`), and its `U^2`-pseudorandom `2 * |A|^{12} * U3_f5 n h`
corollary with both all-dimension and proper-subset `F_5` non-vacuity witnesses. It does not
formalize Gowers `U^3` inverse theorems, Bogolyubov–Ruzsa regularity iteration, or asymptotic
density bounds for 4-AP-free subsets of `{1, ..., N}` or `F_5^n`.
-/

namespace Erdos142.M03PythagoreanCappedRelU3

/-! ### Part 1: Finite Sums & 1D/2D/3D Integer Cauchy–Schwarz -/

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
    simp only [intFinSum, intFinSum_const c k]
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
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hsplit : ∀ k, intFinSum f (5 * m + k) =
        intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hsplit 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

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

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

theorem int_cs_3d (a b : Nat → Nat → Nat → Int) (m k l : Nat) :
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun r => a i j r * b i j r) l) k) m) *
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun r => a i j r * b i j r) l) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun r => a i j r * a i j r) l) k) m) *
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun r => b i j r * b i j r) l) k) m) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [intFinSum, intFinSum_zero]
  · have hk : 0 < k := by omega
    have hflat : ∀ (F : Nat → Nat → Int),
        intFinSum (fun i => intFinSum (fun j => F i j) k) m =
        intFinSum (fun w => F (w / k) (w % k)) (m * k) := by
      intro F
      have hsp : ∀ q, intFinSum (fun w => F (w / k) (w % k)) (q * k) =
          intFinSum (fun i => intFinSum (fun j => F i j) k) q := by
        intro q
        induction q with
        | zero => simp [intFinSum]
        | succ t ih =>
          have hs : ∀ s, intFinSum (fun w => F (w / k) (w % k)) (t * k + s) =
              intFinSum (fun w => F (w / k) (w % k)) (t * k) +
              intFinSum (fun j => F ((t * k + j) / k) ((t * k + j) % k)) s := by
            intro s
            induction s with
            | zero => simp [intFinSum]
            | succ u ihu =>
              have he : t * k + (u + 1) = (t * k + u) + 1 := by omega
              rw [he]
              simp only [intFinSum]
              rw [ihu]
              omega
          rw [Nat.succ_mul, hs k, ih]
          simp only [intFinSum]
          congr 1
          apply intFinSum_congr k
          intro j hj
          rw [Nat.mul_comm t k, Nat.add_comm (k * t) j, Nat.add_mul_div_left _ _ hk,
              Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      exact (hsp m).symm
    rw [hflat, hflat, hflat]
    exact int_cs_2d (fun w r => a (w / k) (w % k) r) (fun w r => b (w / k) (w % k) r) (m * k) l

/-! ### Part 2: Exact `(q+p)/q`-Capped Pythagorean Regularity Ceiling & Halting Dichotomy -/

theorem pythagorean_refinement_step (N : Nat) (f0 f1 : Nat → Int)
    (horth : intFinSum (fun x => f0 x * (f1 x - f0 x)) N = 0) :
    intFinSum (fun x => f1 x * f1 x) N =
    intFinSum (fun x => f0 x * f0 x) N + intFinSum (fun x => (f1 x - f0 x) * (f1 x - f0 x)) N := by
  have hpt : ∀ x, x < N →
      f1 x * f1 x = f0 x * f0 x + 2 * (f0 x * (f1 x - f0 x)) + (f1 x - f0 x) * (f1 x - f0 x) :=
    fun x _ => by grind
  rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_add, intFinSum_mul_left, horth]
  omega

/-- **MAIN THEOREM 1 (Exact `(q+p)/q`-Capped Pythagorean Regularity Ceiling):**
    For any finite orthogonal refinement sequence `f 0, ..., f T` on `{0, ..., N - 1}`
    preserving total mass `S = ∑ f 0 = ∑ f T`, with nonnegative final values `0 <= f T x`
    bounded by `q * N * f T x <= (q + p) * S` (`0 <= q`), the cumulative `L^2` refinement
    energy is capped by `q * N * ∑_{t < T} ||f (t + 1) - f t||_2^2 <= p * S^2`, and
    consequently any `T` steps each advancing `L^2` energy by at least `(δ / D)^2 * S^2 / N`
    (with `0 < S`) satisfy `T * q * δ^2 <= p * D^2`. -/
theorem m03_pythagorean_capped_regularity_ceiling (N T : Nat) (p q D δ : Int) (hq : 0 <= q)
    (f : Nat → Nat → Int)
    (hmean0 : intFinSum (f 0) N = intFinSum (f T) N)
    (horth : ∀ t, t < T → intFinSum (fun x => f t x * (f (t + 1) x - f t x)) N = 0)
    (hnnT : ∀ x, x < N → 0 <= f T x)
    (hcapT : ∀ x, x < N → q * (N : Int) * f T x <= (q + p) * intFinSum (f T) N) :
    let S := intFinSum (f T) N
    q * (N : Int) * intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N) T <= p * (S * S) ∧
    (0 < S →
      (∀ t, t < T → (δ * δ) * (S * S) <= (D * D) * (N : Int) * intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N) →
      (T : Int) * q * (δ * δ) <= p * (D * D)) := by
  intro S
  have hteles : ∀ k, k <= T →
      intFinSum (fun x => f k x * f k x) N =
      intFinSum (fun x => f 0 x * f 0 x) N +
      intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N) k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [intFinSum]
    | succ r ih =>
      intro hr
      have hstep := pythagorean_refinement_step N (f r) (f (r + 1)) (horth r (by omega))
      rw [hstep, ih (by omega)]
      simp only [intFinSum]
      omega
  have hT_eq := hteles T (Nat.le_refl T)
  have hcs0 : S * S <= (N : Int) * intFinSum (fun x => f 0 x * f 0 x) N := by
    have hc := int_cs_1d (fun _ => (1 : Int)) (f 0) N
    rw [intFinSum_congr N (fun _ _ => by simp : ∀ x, x < N → (1 : Int) * f 0 x = f 0 x),
        intFinSum_congr N (fun _ _ => by simp : ∀ x, x < N → (1 : Int) * 1 = 1),
        intFinSum_const, Int.mul_one, hmean0] at hc
    exact hc
  have hcap_sum : q * (N : Int) * intFinSum (fun x => f T x * f T x) N <= (q + p) * (S * S) := by
    have hpt : ∀ x, x < N → (q * (N : Int)) * (f T x * f T x) <= ((q + p) * S) * f T x := fun x hx => by
      have hm := Int.mul_le_mul_of_nonneg_right (hcapT x hx) (hnnT x hx)
      grind
    have hs := intFinSum_mono N hpt
    rw [intFinSum_mul_left, intFinSum_mul_left] at hs
    have hr : ((q + p) * S) * S = (q + p) * (S * S) := by grind
    rw [hr] at hs
    exact hs
  have hmain : q * (N : Int) * intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N) T <= p * (S * S) := by
    have hq0 := Int.mul_le_mul_of_nonneg_left hcs0 hq
    rw [hT_eq, Int.mul_add] at hcap_sum
    grind
  refine ⟨hmain, fun hS_pos hsteps => ?_⟩
  have hsum_steps : (T : Int) * ((δ * δ) * (S * S)) <=
      (D * D) * (N : Int) * intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N) T := by
    have hs := intFinSum_mono T hsteps
    rw [intFinSum_const, intFinSum_mul_left] at hs
    exact hs
  have h1 := Int.mul_le_mul_of_nonneg_left hsum_steps hq
  have h2 := Int.mul_le_mul_of_nonneg_left hmain (int_sq_nonneg D)
  have hS2_pos : 0 < S * S := Int.mul_pos hS_pos hS_pos
  have hcomb : ((T : Int) * q * (δ * δ)) * (S * S) <= (p * (D * D)) * (S * S) := by grind
  by_cases hle : (T : Int) * q * (δ * δ) <= p * (D * D)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_right (by omega : p * (D * D) < (T : Int) * q * (δ * δ)) hS2_pos
    omega

/-- **MAIN THEOREM 2 (Regularity-or-`(q+p)/q`-Atom-Jump Dichotomy):**
    Whenever the step budget exceeds the Pythagorean ceiling (`p * D^2 < T * q * δ^2`),
    either some final atom `x0 < N` exceeds the `(q+p)/q` mean cap or some step `t0 < T`
    has `L^2` refinement energy strictly below the `(δ / D)^2 * S^2 / N` threshold. -/
theorem m03_pythagorean_regularity_or_120x_jump (N T : Nat) (p q D δ : Int) (hq : 0 <= q)
    (f : Nat → Nat → Int)
    (hS_pos : 0 < intFinSum (f T) N)
    (hmean0 : intFinSum (f 0) N = intFinSum (f T) N)
    (horth : ∀ t, t < T → intFinSum (fun x => f t x * (f (t + 1) x - f t x)) N = 0)
    (hnnT : ∀ x, x < N → 0 <= f T x)
    (hbudget : p * (D * D) < (T : Int) * q * (δ * δ)) :
    (∃ x0, x0 < N ∧ (q + p) * intFinSum (f T) N < q * (N : Int) * f T x0) ∨
    (∃ t0, t0 < T ∧ (D * D) * (N : Int) * intFinSum (fun x => (f (t0 + 1) x - f t0 x) * (f (t0 + 1) x - f t0 x)) N <
      (δ * δ) * (intFinSum (f T) N * intFinSum (f T) N)) := by
  by_cases hcap : ∀ x, x < N → q * (N : Int) * f T x <= (q + p) * intFinSum (f T) N
  · right
    by_cases hreg : ∃ t0, t0 < T ∧ (D * D) * (N : Int) * intFinSum (fun x => (f (t0 + 1) x - f t0 x) * (f (t0 + 1) x - f t0 x)) N <
        (δ * δ) * (intFinSum (f T) N * intFinSum (f T) N)
    · exact hreg
    · exfalso
      have hall : ∀ t, t < T → (δ * δ) * (intFinSum (f T) N * intFinSum (f T) N) <=
          (D * D) * (N : Int) * intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N := by
        intro t ht
        by_cases hlt : (D * D) * (N : Int) * intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) N <
            (δ * δ) * (intFinSum (f T) N * intFinSum (f T) N)
        · exact absurd ⟨t, ht, hlt⟩ hreg
        · omega
      have hTle := (m03_pythagorean_capped_regularity_ceiling N T p q D δ hq f hmean0 horth hnnT hcap).2 hS_pos hall
      omega
  · left
    by_cases hex : ∃ x0, x0 < N ∧ (q + p) * intFinSum (f T) N < q * (N : Int) * f T x0
    · exact hex
    · exfalso
      apply hcap
      intro x hx
      by_cases hgt : (q + p) * intFinSum (f T) N < q * (N : Int) * f T x
      · exact absurd ⟨x, hx, hgt⟩ hex
      · omega

/-- Non-vacuity and energy-ceiling sharpness witness for `m03_pythagorean_capped_regularity_ceiling`
    at the exact `1.20x` cap (`p = 1, q = 5`, `N = 6, T = 1, D = 5, δ = 2`). -/
theorem nonvacuity_m03_pythagorean_capped_regularity_ceiling :
    let f : Nat → Nat → Int := fun t x => if t = 0 then 5 else if x < 5 then 6 else 0
    (0 : Int) <= 5 ∧
    0 < intFinSum (f 1) 6 ∧
    intFinSum (f 0) 6 = intFinSum (f 1) 6 ∧
    (∀ t, t < 1 → intFinSum (fun x => f t x * (f (t + 1) x - f t x)) 6 = 0) ∧
    (∀ x, x < 6 → 0 <= f 1 x) ∧
    (∀ x, x < 6 → (5 : Int) * (6 : Int) * f 1 x <= (5 + 1) * intFinSum (f 1) 6) ∧
    (∀ t, t < 1 → ((2 : Int) * 2) * (intFinSum (f 1) 6 * intFinSum (f 1) 6) <=
      ((5 : Int) * 5) * (6 : Int) * intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 6) ∧
    (5 : Int) * (6 : Int) * intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 6) 1 =
      (1 : Int) * (intFinSum (f 1) 6 * intFinSum (f 1) 6) := by
  intro f
  have hS0 : intFinSum (f 0) 6 = 30 := by decide
  have hS1 : intFinSum (f 1) 6 = 30 := by decide
  have horth0 : intFinSum (fun x => f 0 x * (f 1 x - f 0 x)) 6 = 0 := by decide
  have hdiff0 : intFinSum (fun x => (f 1 x - f 0 x) * (f 1 x - f 0 x)) 6 = 30 := by decide
  have hsum_diff : intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 6) 1 = 30 := by decide
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact horth0
  · intro x hx
    dsimp [f]
    split <;> omega
  · intro x hx
    rw [hS1]
    dsimp [f]
    split <;> omega
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [hS1, hdiff0]
    omega
  · rw [hsum_diff, hS1]
    omega

/-- Simultaneous sharpness witness for BOTH inequalities in `m03_pythagorean_capped_regularity_ceiling`
    (`N = 5, T = 1, p = 1, q = 4, D = 2, δ = 1`, attaining equality `400 = 400` and `4 = 4`). -/
theorem sharpness_m03_pythagorean_halting_bound :
    let f : Nat → Nat → Int := fun t x => if t = 0 then 4 else if x < 4 then 5 else 0
    (0 : Int) <= 4 ∧
    0 < intFinSum (f 1) 5 ∧
    intFinSum (f 0) 5 = intFinSum (f 1) 5 ∧
    (∀ t, t < 1 → intFinSum (fun x => f t x * (f (t + 1) x - f t x)) 5 = 0) ∧
    (∀ x, x < 5 → 0 <= f 1 x) ∧
    (∀ x, x < 5 → (4 : Int) * (5 : Int) * f 1 x <= (4 + 1) * intFinSum (f 1) 5) ∧
    (∀ t, t < 1 → ((1 : Int) * 1) * (intFinSum (f 1) 5 * intFinSum (f 1) 5) <=
      ((2 : Int) * 2) * (5 : Int) * intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 5) ∧
    (4 : Int) * (5 : Int) * intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 5) 1 =
      (1 : Int) * (intFinSum (f 1) 5 * intFinSum (f 1) 5) ∧
    ((1 : Nat) : Int) * 4 * (1 * 1) = (1 : Int) * (2 * 2) := by
  intro f
  have hS0 : intFinSum (f 0) 5 = 20 := by decide
  have hS1 : intFinSum (f 1) 5 = 20 := by decide
  have horth0 : intFinSum (fun x => f 0 x * (f 1 x - f 0 x)) 5 = 0 := by decide
  have hdiff0 : intFinSum (fun x => (f 1 x - f 0 x) * (f 1 x - f 0 x)) 5 = 20 := by decide
  have hsum_diff : intFinSum (fun t => intFinSum (fun x => (f (t + 1) x - f t x) * (f (t + 1) x - f t x)) 5) 1 = 20 := by decide
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact horth0
  · intro x hx
    dsimp [f]
    split <;> omega
  · intro x hx
    rw [hS1]
    dsimp [f]
    split <;> omega
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [hS1, hdiff0]
    omega
  · rw [hsum_diff, hS1]
    omega

/-- Non-vacuity witness for `m03_pythagorean_regularity_or_120x_jump` showing BOTH branches of
    the `1.20x` (`p = 1, q = 5`) dichotomy are genuinely realized under `p * D^2 < T * q * δ^2`
    (`N = 2, T = 1, p = 1, q = 5, D = 2, δ = 1`, where `4 < 5`). -/
theorem nonvacuity_m03_pythagorean_regularity_or_120x_jump :
    let fJump : Nat → Nat → Int := fun t x => if t = 0 then 5 else if x = 0 then 7 else 3
    let fReg : Nat → Nat → Int := fun t x => if t = 0 then 5 else if x = 0 then 6 else 4
    ((1 : Int) * (2 * 2) < ((1 : Nat) : Int) * 5 * (1 * 1)) ∧
    (0 < intFinSum (fJump 1) 2 ∧
      intFinSum (fJump 0) 2 = intFinSum (fJump 1) 2 ∧
      (∀ t, t < 1 → intFinSum (fun x => fJump t x * (fJump (t + 1) x - fJump t x)) 2 = 0) ∧
      (∀ x, x < 2 → 0 <= fJump 1 x) ∧
      (∃ x0, x0 < 2 ∧ (5 + 1) * intFinSum (fJump 1) 2 < (5 : Int) * (2 : Int) * fJump 1 x0)) ∧
    (0 < intFinSum (fReg 1) 2 ∧
      intFinSum (fReg 0) 2 = intFinSum (fReg 1) 2 ∧
      (∀ t, t < 1 → intFinSum (fun x => fReg t x * (fReg (t + 1) x - fReg t x)) 2 = 0) ∧
      (∀ x, x < 2 → 0 <= fReg 1 x) ∧
      (∀ x, x < 2 → (5 : Int) * (2 : Int) * fReg 1 x <= (5 + 1) * intFinSum (fReg 1) 2) ∧
      (∃ t0, t0 < 1 ∧ ((2 : Int) * 2) * (2 : Int) * intFinSum (fun x => (fReg (t0 + 1) x - fReg t0 x) * (fReg (t0 + 1) x - fReg t0 x)) 2 <
        ((1 : Int) * 1) * (intFinSum (fReg 1) 2 * intFinSum (fReg 1) 2))) := by
  intro fJump fReg
  have hJ0 : intFinSum (fJump 0) 2 = 10 := by decide
  have hJ1 : intFinSum (fJump 1) 2 = 10 := by decide
  have hJo : intFinSum (fun x => fJump 0 x * (fJump 1 x - fJump 0 x)) 2 = 0 := by decide
  have hR0 : intFinSum (fReg 0) 2 = 10 := by decide
  have hR1 : intFinSum (fReg 1) 2 = 10 := by decide
  have hRo : intFinSum (fun x => fReg 0 x * (fReg 1 x - fReg 0 x)) 2 = 0 := by decide
  have hRd : intFinSum (fun x => (fReg 1 x - fReg 0 x) * (fReg 1 x - fReg 0 x)) 2 = 2 := by decide
  refine ⟨by omega, ?_, ?_⟩
  · refine ⟨by omega, by omega, ?_, ?_, ⟨0, by omega, ?_⟩⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact hJo
    · intro x hx
      dsimp [fJump]
      split <;> omega
    · rw [hJ1]
      dsimp [fJump]
      omega
  · refine ⟨by omega, by omega, ?_, ?_, ?_, ⟨0, by omega, ?_⟩⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact hRo
    · intro x hx
      dsimp [fReg]
      split <;> omega
    · intro x hx
      rw [hR1]
      dsimp [fReg]
      split <;> omega
    · rw [hRd, hR1]
      omega

/-! ### Part 3: Exact Constant-1 Relative `U^3` GvN on `F_5^n` -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Mul2 (n x : Nat) : Nat := f5Add n x x

def f5Mul3 (n x : Nat) : Nat := f5Add n (f5Add n x x) x

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Mul2_add (n a b : Nat) : f5Mul2 n (f5Add n a b) = f5Add n (f5Mul2 n a) (f5Mul2 n b) := by
  unfold f5Mul2
  rw [f5Add_assoc, ← f5Add_assoc n b a b, f5Add_comm n b a, f5Add_assoc n a b b, ← f5Add_assoc]

theorem f5Mul3_add (n a b : Nat) : f5Mul3 n (f5Add n a b) = f5Add n (f5Mul3 n a) (f5Mul3 n b) := by
  unfold f5Mul3
  have h2 := f5Mul2_add n a b
  unfold f5Mul2 at h2
  rw [h2]
  rw [f5Add_assoc, ← f5Add_assoc n (f5Add n b b) a b, f5Add_comm n (f5Add n b b) a,
      f5Add_assoc n a (f5Add n b b) b, ← f5Add_assoc]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        change ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ => simp [intFinSum]; omega
      | ⟨2, _⟩ => simp [intFinSum]; omega
      | ⟨3, _⟩ => simp [intFinSum]; omega
      | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

theorem intFinSum_f5_scale2 (f : Nat → Int) :
    ∀ n, intFinSum (fun x => f (f5Mul2 n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0 => by simp [intFinSum, f5Mul2, f5Add]
  | n + 1 => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Mul2 (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((r + r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Mul2 (n + 1) (r + 5 * q) = (r + r) % 5 + 5 * f5Mul2 n q := by
        intro q _
        change ((r + 5 * q) % 5 + (r + 5 * q) % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) ((r + 5 * q) / 5) =
          (r + r) % 5 + 5 * f5Add n q q
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_scale2 (fun u => f ((r + r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]
    simp [intFinSum]
    omega

theorem intFinSum_f5_scale3 (f : Nat → Int) :
    ∀ n, intFinSum (fun x => f (f5Mul3 n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0 => by simp [intFinSum, f5Mul3, f5Add]
  | n + 1 => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Mul3 (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f (((r + r) % 5 + r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Mul3 (n + 1) (r + 5 * q) = ((r + r) % 5 + r) % 5 + 5 * f5Mul3 n q := by
        intro q _
        have h2 : f5Add (n + 1) (r + 5 * q) (r + 5 * q) = (r + r) % 5 + 5 * f5Add n q q := by
          change ((r + 5 * q) % 5 + (r + 5 * q) % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) ((r + 5 * q) / 5) = _
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
              Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
        unfold f5Mul3
        rw [h2]
        change (((r + r) % 5 + 5 * f5Add n q q) % 5 + (r + 5 * q) % 5) % 5 +
          5 * f5Add n (((r + r) % 5 + 5 * f5Add n q q) / 5) ((r + 5 * q) / 5) = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_scale3 (fun u => f (((r + r) % 5 + r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]
    simp [intFinSum]
    omega

def indA (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0

def cardA (n : Nat) (A : Nat → Bool) : Int := intFinSum (indA A) (5 ^ n)

def T4_rel (n : Nat) (A : Nat → Bool) (h : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    indA A x * indA A (f5Add n x d) * indA A (f5Add n x (f5Mul2 n d)) * h (f5Add n x (f5Mul3 n d))) (5 ^ n)) (5 ^ n)

def U2_f5 (n : Nat) (g : Nat → Int) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun x =>
    g x * g (f5Add n x h1) * g (f5Add n x h2) * g (f5Add n (f5Add n x h1) h2)) (5 ^ n)) (5 ^ n)) (5 ^ n)

def U3_f5 (n : Nat) (g : Nat → Int) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 =>
    let s := intFinSum (fun w => g w * g (f5Add n w h1) * g (f5Add n w h2) * g (f5Add n (f5Add n w h1) h2)) (5 ^ n)
    s * s) (5 ^ n)) (5 ^ n)

/-- **MAIN THEOREM 3 (Exact Constant-1 Unbounded Relative `U^3` GvN on `F_5^n`):**
    For every `n : Nat`, every subset `A : Nat → Bool`, and every `h : Nat → Int`:
      `(T4_rel n A h)^8 <= 5^n * |A|^8 * U2_f5 n (indA A) * U3_f5 n h`. -/
theorem m03_relative_u3_gvn_sharp_const1 (n : Nat) (A : Nat → Bool) (h : Nat → Int) :
    let T := T4_rel n A h
    let a := cardA n A
    let N : Int := ((5 ^ n : Nat) : Int)
    (T * T * T * T) * (T * T * T * T) <=
    N * ((a * a * a * a) * (a * a * a * a)) * U2_f5 n (indA A) * U3_f5 n h := by
  intro T a N
  have hsqA : ∀ x, indA A x * indA A x = indA A x := fun x => by
    unfold indA
    cases A x <;> simp
  have ha_nn : 0 <= a := intFinSum_nonneg (5 ^ n) (fun x _ => by
    unfold indA
    cases A x <;> simp)
  -- Step 1: 1D CS in `x`, expand `D(x)^2`, translate `d' = d + h1`, then translate `u = x + d`.
  let I1 : Int := intFinSum (fun h1 => intFinSum (fun u => intFinSum (fun d =>
    (indA A u * indA A (f5Add n u h1)) *
    (indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1))) *
    (h (f5Add n u (f5Mul2 n d)) * h (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n h1)))) (5 ^ n)) (5 ^ n)) (5 ^ n)
  have hstep1_pair : T * T <= a * I1 ∧ 0 <= I1 := by
    let D : Nat → Int := fun x => intFinSum (fun d =>
      indA A (f5Add n x d) * indA A (f5Add n x (f5Mul2 n d)) * h (f5Add n x (f5Mul3 n d))) (5 ^ n)
    have hT_eq : T = intFinSum (fun x => indA A x * D x) (5 ^ n) := by
      unfold T T4_rel D
      apply intFinSum_congr (5 ^ n)
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d _
      grind
    have hcs1 := int_cs_1d (indA A) D (5 ^ n)
    rw [← hT_eq, intFinSum_congr (5 ^ n) (fun x _ => hsqA x)] at hcs1
    have hD2_eq : intFinSum (fun x => D x * D x) (5 ^ n) = I1 := by
      have hexp : ∀ x, D x * D x = intFinSum (fun h1 => intFinSum (fun d =>
          (indA A (f5Add n x d) * indA A (f5Add n (f5Add n x d) h1)) *
          (indA A (f5Add n (f5Add n x d) d) * indA A (f5Add n (f5Add n (f5Add n x d) d) (f5Mul2 n h1))) *
          (h (f5Add n (f5Add n x d) (f5Mul2 n d)) * h (f5Add n (f5Add n (f5Add n x d) (f5Mul2 n d)) (f5Mul3 n h1)))) (5 ^ n)) (5 ^ n) := by
        intro x
        unfold D
        rw [← intFinSum_mul_right]
        have h1 : ∀ d, d < 5 ^ n →
            (indA A (f5Add n x d) * indA A (f5Add n x (f5Mul2 n d)) * h (f5Add n x (f5Mul3 n d))) *
            intFinSum (fun d' => indA A (f5Add n x d') * indA A (f5Add n x (f5Mul2 n d')) * h (f5Add n x (f5Mul3 n d'))) (5 ^ n) =
            intFinSum (fun h1 =>
              (indA A (f5Add n x d) * indA A (f5Add n (f5Add n x d) h1)) *
              (indA A (f5Add n (f5Add n x d) d) * indA A (f5Add n (f5Add n (f5Add n x d) d) (f5Mul2 n h1))) *
              (h (f5Add n (f5Add n x d) (f5Mul2 n d)) * h (f5Add n (f5Add n (f5Add n x d) (f5Mul2 n d)) (f5Mul3 n h1)))) (5 ^ n) := by
          intro d _
          rw [← intFinSum_mul_left, ← intFinSum_f5_translate _ n d]
          apply intFinSum_congr (5 ^ n)
          intro h1 _
          have e1 : f5Add n x (f5Add n h1 d) = f5Add n (f5Add n x d) h1 := by
            rw [f5Add_comm n h1 d, f5Add_assoc]
          have e2 : f5Add n x (f5Mul2 n d) = f5Add n (f5Add n x d) d := by
            unfold f5Mul2
            rw [f5Add_assoc]
          have e3 : f5Add n x (f5Mul2 n (f5Add n h1 d)) = f5Add n (f5Add n (f5Add n x d) d) (f5Mul2 n h1) := by
            rw [f5Add_comm n h1 d, f5Mul2_add, ← f5Add_assoc, e2]
          have e4 : f5Add n x (f5Mul3 n d) = f5Add n (f5Add n x d) (f5Mul2 n d) := by
            unfold f5Mul3 f5Mul2
            rw [f5Add_assoc, f5Add_assoc]
          have e5 : f5Add n x (f5Mul3 n (f5Add n h1 d)) = f5Add n (f5Add n (f5Add n x d) (f5Mul2 n d)) (f5Mul3 n h1) := by
            rw [f5Add_comm n h1 d, f5Mul3_add, ← f5Add_assoc, e4]
          rw [e1, e2, e3, e4, e5]
          grind
        rw [intFinSum_congr (5 ^ n) h1, intFinSum_swap]
      rw [intFinSum_congr (5 ^ n) (fun x _ => hexp x), intFinSum_swap]
      unfold I1
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      rw [intFinSum_swap]
      conv => rhs; rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro d _
      exact intFinSum_f5_translate (fun u =>
        (indA A u * indA A (f5Add n u h1)) *
        (indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1))) *
        (h (f5Add n u (f5Mul2 n d)) * h (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n h1)))) n d
    have hI1_nn' : 0 <= I1 := by
      rw [← hD2_eq]
      exact intFinSum_nonneg (5 ^ n) (fun x _ => int_sq_nonneg (D x))
    rw [hD2_eq] at hcs1
    exact ⟨hcs1, hI1_nn'⟩
  have hstep1 : T * T <= a * I1 := hstep1_pair.1
  have hI1_nn : 0 <= I1 := hstep1_pair.2
  -- Step 2: 2D CS in `(h1, u)`, re-index `d' = d + h2` and `v = u + d`.
  let I2 : Int := intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun v => intFinSum (fun d =>
    (indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v h2) (f5Mul2 n h1))) *
    (h (f5Add n v d) * h (f5Add n (f5Add n v d) (f5Mul3 n h1)) *
     h (f5Add n (f5Add n v d) (f5Mul2 n h2)) * h (f5Add n (f5Add n (f5Add n v d) (f5Mul2 n h2)) (f5Mul3 n h1)))) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)
  have hstep2_pair : I1 * I1 <= (a * a) * I2 ∧ 0 <= I2 := by
    let g1 : Nat → Nat → Int := fun h1 u => indA A u * indA A (f5Add n u h1)
    let E1 : Nat → Nat → Int := fun h1 u => intFinSum (fun d =>
      (indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1))) *
      (h (f5Add n u (f5Mul2 n d)) * h (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n h1)))) (5 ^ n)
    have hI1_eq : I1 = intFinSum (fun h1 => intFinSum (fun u => g1 h1 u * E1 h1 u) (5 ^ n)) (5 ^ n) := by
      unfold I1 g1 E1
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      apply intFinSum_congr (5 ^ n)
      intro u _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d _
      grind
    have hcs2 := int_cs_2d g1 E1 (5 ^ n) (5 ^ n)
    rw [← hI1_eq] at hcs2
    have hg1_sum : intFinSum (fun h1 => intFinSum (fun u => g1 h1 u * g1 h1 u) (5 ^ n)) (5 ^ n) = a * a := by
      unfold g1
      rw [intFinSum_swap]
      have hu : ∀ u, u < 5 ^ n →
          intFinSum (fun h1 => (indA A u * indA A (f5Add n u h1)) * (indA A u * indA A (f5Add n u h1))) (5 ^ n) = indA A u * a := by
        intro u _
        rw [intFinSum_congr (5 ^ n) (fun h1 _ => by
              have s1 := hsqA u
              have s2 := hsqA (f5Add n u h1)
              grind : ∀ h1, h1 < 5 ^ n →
                (indA A u * indA A (f5Add n u h1)) * (indA A u * indA A (f5Add n u h1)) = indA A u * indA A (f5Add n u h1)),
            intFinSum_mul_left]
        congr 1
        rw [intFinSum_congr (5 ^ n) (fun h1 _ => by rw [f5Add_comm n u h1])]
        exact intFinSum_f5_translate (indA A) n u
      rw [intFinSum_congr (5 ^ n) hu, intFinSum_mul_right]
      rfl
    have hE1_sum : intFinSum (fun h1 => intFinSum (fun u => E1 h1 u * E1 h1 u) (5 ^ n)) (5 ^ n) = I2 := by
      unfold I2
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      have hexp2 : ∀ u, E1 h1 u * E1 h1 u = intFinSum (fun h2 => intFinSum (fun d =>
          (indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1)) *
           indA A (f5Add n (f5Add n u d) h2) * indA A (f5Add n (f5Add n (f5Add n u d) h2) (f5Mul2 n h1))) *
          (h (f5Add n (f5Add n u d) d) * h (f5Add n (f5Add n (f5Add n u d) d) (f5Mul3 n h1)) *
           h (f5Add n (f5Add n (f5Add n u d) d) (f5Mul2 n h2)) * h (f5Add n (f5Add n (f5Add n (f5Add n u d) d) (f5Mul2 n h2)) (f5Mul3 n h1)))) (5 ^ n)) (5 ^ n) := by
        intro u
        unfold E1
        rw [← intFinSum_mul_right]
        have h1' : ∀ d, d < 5 ^ n →
            ((indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1))) *
             (h (f5Add n u (f5Mul2 n d)) * h (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n h1)))) *
            intFinSum (fun d' => (indA A (f5Add n u d') * indA A (f5Add n (f5Add n u d') (f5Mul2 n h1))) *
             (h (f5Add n u (f5Mul2 n d')) * h (f5Add n (f5Add n u (f5Mul2 n d')) (f5Mul3 n h1)))) (5 ^ n) =
            intFinSum (fun h2 =>
              (indA A (f5Add n u d) * indA A (f5Add n (f5Add n u d) (f5Mul2 n h1)) *
               indA A (f5Add n (f5Add n u d) h2) * indA A (f5Add n (f5Add n (f5Add n u d) h2) (f5Mul2 n h1))) *
              (h (f5Add n (f5Add n u d) d) * h (f5Add n (f5Add n (f5Add n u d) d) (f5Mul3 n h1)) *
               h (f5Add n (f5Add n (f5Add n u d) d) (f5Mul2 n h2)) * h (f5Add n (f5Add n (f5Add n (f5Add n u d) d) (f5Mul2 n h2)) (f5Mul3 n h1)))) (5 ^ n) := by
          intro d _
          rw [← intFinSum_mul_left, ← intFinSum_f5_translate _ n d]
          apply intFinSum_congr (5 ^ n)
          intro h2 _
          have e1 : f5Add n u (f5Add n h2 d) = f5Add n (f5Add n u d) h2 := by
            rw [f5Add_comm n h2 d, f5Add_assoc]
          have e2 : f5Add n u (f5Mul2 n d) = f5Add n (f5Add n u d) d := by
            unfold f5Mul2
            rw [f5Add_assoc]
          have e3 : f5Add n u (f5Mul2 n (f5Add n h2 d)) = f5Add n (f5Add n (f5Add n u d) d) (f5Mul2 n h2) := by
            rw [f5Add_comm n h2 d, f5Mul2_add, ← f5Add_assoc, e2]
          rw [e1, e2, e3]
          grind
        rw [intFinSum_congr (5 ^ n) h1', intFinSum_swap]
      rw [intFinSum_congr (5 ^ n) (fun u _ => hexp2 u), intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro h2 _
      rw [intFinSum_swap]
      conv => rhs; rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro d _
      exact intFinSum_f5_translate (fun v =>
        (indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v h2) (f5Mul2 n h1))) *
        (h (f5Add n v d) * h (f5Add n (f5Add n v d) (f5Mul3 n h1)) *
         h (f5Add n (f5Add n v d) (f5Mul2 n h2)) * h (f5Add n (f5Add n (f5Add n v d) (f5Mul2 n h2)) (f5Mul3 n h1)))) n d
    have hI2_nn' : 0 <= I2 := by
      rw [← hE1_sum]
      exact intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
    rw [hg1_sum, hE1_sum] at hcs2
    exact ⟨hcs2, hI2_nn'⟩
  have hstep2 : I1 * I1 <= (a * a) * I2 := hstep2_pair.1
  have hI2_nn : 0 <= I2 := hstep2_pair.2
  -- Step 3: 3D CS in `(h1, h2, v)`.
  have hstep3 : I2 * I2 <= U2_f5 n (indA A) * (N * U3_f5 n h) := by
    let g2 : Nat → Nat → Nat → Int := fun h1 h2 v =>
      indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v h2) (f5Mul2 n h1))
    let E2 : Nat → Nat → Nat → Int := fun h1 h2 v =>
      intFinSum (fun d => h (f5Add n v d) * h (f5Add n (f5Add n v d) (f5Mul3 n h1)) *
        h (f5Add n (f5Add n v d) (f5Mul2 n h2)) * h (f5Add n (f5Add n (f5Add n v d) (f5Mul2 n h2)) (f5Mul3 n h1))) (5 ^ n)
    have hI2_eq : I2 = intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun v => g2 h1 h2 v * E2 h1 h2 v) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      unfold I2 g2 E2
      apply intFinSum_congr (5 ^ n)
      intro h1 _
      apply intFinSum_congr (5 ^ n)
      intro h2 _
      apply intFinSum_congr (5 ^ n)
      intro v _
      rw [← intFinSum_mul_left]
    have hcs3 := int_cs_3d g2 E2 (5 ^ n) (5 ^ n) (5 ^ n)
    rw [← hI2_eq] at hcs3
    -- Evaluate `∑_{h1, h2, v} g2^2 = U2_f5 n (indA A)` via `intFinSum_f5_scale2`.
    have hg2_eq : intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun v => g2 h1 h2 v * g2 h1 h2 v) (5 ^ n)) (5 ^ n)) (5 ^ n) = U2_f5 n (indA A) := by
      unfold g2 U2_f5
      have hsq : ∀ h1 h2 v,
          (indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v h2) (f5Mul2 n h1))) *
          (indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v h2) (f5Mul2 n h1))) =
          indA A v * indA A (f5Add n v (f5Mul2 n h1)) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v (f5Mul2 n h1)) h2) := by
        intro h1 h2 v
        have s0 := hsqA v
        have s1 := hsqA (f5Add n v (f5Mul2 n h1))
        have s2 := hsqA (f5Add n v h2)
        have ec : f5Add n (f5Add n v h2) (f5Mul2 n h1) = f5Add n (f5Add n v (f5Mul2 n h1)) h2 := by
          rw [f5Add_assoc, f5Add_comm n h2 (f5Mul2 n h1), ← f5Add_assoc]
        rw [ec]
        have s3 := hsqA (f5Add n (f5Add n v (f5Mul2 n h1)) h2)
        grind
      rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun h2 _ => intFinSum_congr (5 ^ n) (fun v _ => hsq h1 h2 v)))]
      exact intFinSum_f5_scale2 (fun k1 => intFinSum (fun h2 => intFinSum (fun v =>
        indA A v * indA A (f5Add n v k1) * indA A (f5Add n v h2) * indA A (f5Add n (f5Add n v k1) h2)) (5 ^ n)) (5 ^ n)) n
    -- Evaluate `∑_{h1, h2, v} E2(h1, h2, v)^2 = N * U3_f5 n h` via `w = v + d`, `scale3`, and `scale2`.
    have hE2_eq : intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun v => E2 h1 h2 v * E2 h1 h2 v) (5 ^ n)) (5 ^ n)) (5 ^ n) = N * U3_f5 n h := by
      have hE2_indep : ∀ h1 h2 v,
          E2 h1 h2 v = intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w (f5Mul2 n h2)) *
            h (f5Add n (f5Add n w (f5Mul3 n h1)) (f5Mul2 n h2))) (5 ^ n) := by
        intro h1 h2 v
        unfold E2
        have hcomm : ∀ d, f5Add n (f5Add n (f5Add n v d) (f5Mul2 n h2)) (f5Mul3 n h1) =
            f5Add n (f5Add n (f5Add n v d) (f5Mul3 n h1)) (f5Mul2 n h2) := fun d => by
          rw [f5Add_assoc, f5Add_comm n (f5Mul2 n h2) (f5Mul3 n h1), ← f5Add_assoc]
        rw [intFinSum_congr (5 ^ n) (fun d _ => by rw [hcomm d, f5Add_comm n v d])]
        exact intFinSum_f5_translate (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w (f5Mul2 n h2)) *
          h (f5Add n (f5Add n w (f5Mul3 n h1)) (f5Mul2 n h2))) n v
      rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun h2 _ => by
        rw [intFinSum_congr (5 ^ n) (fun v _ => by rw [hE2_indep h1 h2 v]), intFinSum_const]))]
      rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_left N _ (5 ^ n)), intFinSum_mul_left]
      congr 1
      unfold U3_f5
      have hsc2 : ∀ h1, h1 < 5 ^ n →
          intFinSum (fun h2 =>
            (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w (f5Mul2 n h2)) *
              h (f5Add n (f5Add n w (f5Mul3 n h1)) (f5Mul2 n h2))) (5 ^ n)) *
            (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w (f5Mul2 n h2)) *
              h (f5Add n (f5Add n w (f5Mul3 n h1)) (f5Mul2 n h2))) (5 ^ n))) (5 ^ n) =
          intFinSum (fun k2 =>
            (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w k2) *
              h (f5Add n (f5Add n w (f5Mul3 n h1)) k2)) (5 ^ n)) *
            (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w k2) *
              h (f5Add n (f5Add n w (f5Mul3 n h1)) k2)) (5 ^ n))) (5 ^ n) := fun h1 _ =>
        intFinSum_f5_scale2 (fun k2 =>
          (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w k2) *
            h (f5Add n (f5Add n w (f5Mul3 n h1)) k2)) (5 ^ n)) *
          (intFinSum (fun w => h w * h (f5Add n w (f5Mul3 n h1)) * h (f5Add n w k2) *
            h (f5Add n (f5Add n w (f5Mul3 n h1)) k2)) (5 ^ n))) n
      rw [intFinSum_congr (5 ^ n) hsc2]
      exact intFinSum_f5_scale3 (fun k1 => intFinSum (fun k2 =>
        (intFinSum (fun w => h w * h (f5Add n w k1) * h (f5Add n w k2) * h (f5Add n (f5Add n w k1) k2)) (5 ^ n)) *
        (intFinSum (fun w => h w * h (f5Add n w k1) * h (f5Add n w k2) * h (f5Add n (f5Add n w k1) k2)) (5 ^ n))) (5 ^ n)) n
    rw [hg2_eq, hE2_eq] at hcs3
    exact hcs3
  -- Combine Steps 1, 2, 3.
  have hp4 : (T * T) * (T * T) <= (a * a) * (I1 * I1) := by
    have h1 := Int.mul_le_mul hstep1 hstep1 (int_sq_nonneg T) (Int.mul_nonneg ha_nn hI1_nn)
    grind
  have hp4' : (T * T) * (T * T) <= (a * a * a * a) * I2 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg a)
    grind
  have ha4_nn : 0 <= a * a * a * a := Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg a) ha_nn) ha_nn
  have hp8 : ((T * T) * (T * T)) * ((T * T) * (T * T)) <= ((a * a * a * a) * (a * a * a * a)) * (I2 * I2) := by
    have h1 := Int.mul_le_mul hp4' hp4' (int_sq_nonneg (T * T)) (Int.mul_nonneg ha4_nn hI2_nn)
    grind
  have hfin := Int.le_trans hp8 (Int.mul_le_mul_of_nonneg_left hstep3 (int_sq_nonneg (a * a * a * a)))
  grind

/-- **MAIN THEOREM 4 (`U^2`-Pseudorandom `α^{3/2}` Amplification Corollary):**
    If `A ⊆ F_5^n` satisfies `5^n * U2_f5 n (indA A) <= 2 * |A|^4`, then
      `(T4_rel n A h)^8 <= 2 * |A|^{12} * U3_f5 n h`. -/
theorem m03_u2_pseudorandom_relative_u3_corollary (n : Nat) (A : Nat → Bool) (h : Nat → Int)
    (hu2 : ((5 ^ n : Nat) : Int) * U2_f5 n (indA A) <=
           2 * (cardA n A * cardA n A * cardA n A * cardA n A)) :
    let T := T4_rel n A h
    let a := cardA n A
    (T * T * T * T) * (T * T * T * T) <=
    2 * ((a * a * a * a) * (a * a * a * a) * (a * a * a * a)) * U3_f5 n h := by
  intro T a
  have h3 := m03_relative_u3_gvn_sharp_const1 n A h
  have hU3_nn : 0 <= U3_f5 n h := intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have ha8_nn : 0 <= (a * a * a * a) * (a * a * a * a) := int_sq_nonneg (a * a * a * a)
  have hm := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hu2 ha8_nn) hU3_nn
  grind

/-- All-dimension sharpness of the constant `1` in `m03_relative_u3_gvn_sharp_const1`:
    for every `n : Nat`, taking `A = fun _ => true` and `h = fun _ => 1` achieves exact equality. -/
theorem sharpness_m03_relative_u3_gvn_all_dim (n : Nat) :
    let A : Nat → Bool := fun _ => true
    let h : Nat → Int := fun _ => 1
    let T := T4_rel n A h
    let a := cardA n A
    let N : Int := ((5 ^ n : Nat) : Int)
    a = N ∧
    T = N * N ∧
    U2_f5 n (indA A) = N * N * N ∧
    U3_f5 n h = (N * N) * (N * N) ∧
    (T * T * T * T) * (T * T * T * T) =
      N * ((a * a * a * a) * (a * a * a * a)) * U2_f5 n (indA A) * U3_f5 n h := by
  intro A h T a N
  have ha : a = N := by
    unfold a cardA A indA
    simp [intFinSum_const, N]
  have hT : T = N * N := by
    unfold T T4_rel A h indA
    simp [intFinSum_const, N]
  have hU2 : U2_f5 n (indA A) = N * N * N := by
    unfold U2_f5 A indA
    simp only [ite_true, Int.mul_one, intFinSum_const]
    grind
  have hU3 : U3_f5 n h = (N * N) * (N * N) := by
    unfold U3_f5 h
    simp only [Int.mul_one, intFinSum_const]
    grind
  refine ⟨ha, hT, hU2, hU3, ?_⟩
  rw [ha, hT, hU2, hU3]
  grind

/-- All-dimension non-vacuity of the `U^2`-pseudorandomness hypothesis in
    `m03_u2_pseudorandom_relative_u3_corollary`. -/
theorem nonvacuity_m03_u2_pseudorandom_all_dim (n : Nat) :
    let A : Nat → Bool := fun _ => true
    ((5 ^ n : Nat) : Int) * U2_f5 n (indA A) <=
      2 * (cardA n A * cardA n A * cardA n A * cardA n A) := by
  intro A
  have hsharp := sharpness_m03_relative_u3_gvn_all_dim n
  have ha : cardA n A = ((5 ^ n : Nat) : Int) := hsharp.1
  have hU2 : U2_f5 n (indA A) = ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) := hsharp.2.2.1
  rw [ha, hU2]
  have hN4 : 0 <= (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) :=
    int_sq_nonneg _
  grind

/-- Nontrivial proper-subset non-vacuity witness on `F_5` (`n = 1`):
    `A = {0, 1, 3} ⊂ F_5` has `|A| = 3`, `U2_f5 1 (indA A) = 19`, and `5 * 19 = 95 <= 162 = 2 * 3^4`. -/
theorem nonvacuity_m03_u2_pseudorandom_proper_f5 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    cardA 1 A = 3 ∧
    U2_f5 1 (indA A) = 19 ∧
    ((5 ^ 1 : Nat) : Int) * U2_f5 1 (indA A) <=
      2 * (cardA 1 A * cardA 1 A * cardA 1 A * cardA 1 A) := by
  intro A
  have hcard : cardA 1 A = 3 := by decide
  have hU2 : U2_f5 1 (indA A) = 19 := by decide
  refine ⟨hcard, hU2, ?_⟩
  rw [hcard, hU2]
  decide

end Erdos142.M03PythagoreanCappedRelU3
