set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M055
  ===================================================================
  Original draft filename: `Z_NilBohr_B03_CountingCore.lean`
  Namespace:               `Erdos142.ZNilBohrB03Counting`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of exact rank-`(d1, d2)` quadratic (2-step) nil-Bohr set
    polarized step closure, localized interior 4-AP/5-AP counting, telescoping
    monotone shell pigeonhole, and weighted fiber averaging on `Z / N Z`:
      1. Finite `Nat` sums (`natFinSum` and linearity/monotonicity lemmas) and
         exact circular (Lee) distance `circDist N u = min(u % N, N - u % N)`
         with its exact triangle inequality (`circDist_add_le`) and scalar
         homogeneity bound (`circDist_mul_le`).
      2. Rank-`(d1, d2)` quadratic nil-Bohr sets `nilBohr2`, localized
         bilinear step fibers `nilBohrFiber`, modular invariance
         (`nilBohr2_mod`), radius monotonicity (`nilBohr2_mono`), and exact
         polarized quadratic step closure (`nilBohr_quad_step_closure`):
         `(x + t * h) % N ∈ B_2(r1 + t * del1, r2 + t * eta2 + t^2 * del2)`.
      3. Exact interior 4-AP and 5-AP nil-Bohr counting bounds
         (`nilBohr_4ap_interior_counting`, `nilBohr_5ap_interior_counting`),
         bounding the sum of localized fiber cardinalities over the interior
         set `B_2(r1, r2)` by `ap4CountZ` / `ap5CountZ` on the outer set
         `B_2(rho1, rho2)` whenever `r1 + (k-1)*del1 <= rho1` and
         `r2 + (k-1)*eta2 + (k-1)^2*del2 <= rho2` (`k = 4, 5`). Both `fiberCard`
         and `ap4CountZ`/`ap5CountZ` include the degenerate step `h = 0`; the
         audited supplementary theorem `nilBohr_4ap_nontrivial_counting`
         verifies that the exact same bound holds when restricted strictly to
         nontrivial steps `0 < h < N`.
      4. Exact minimum-vs-average pigeonhole (`natFinSum_exists_le_avg`),
         telescoping one-step additive shell regularity for monotone sequences
         (`nilBohr_regular_radius_exists`, specialized to nested nil-Bohr
         cardinality sequences in `nilBohr_shell_regular_radius_exists`), and
         exact weighted fiber density extraction
         (`nilBohr_fiber_density_increment`).
      5. Concrete nontrivial non-vacuity witnesses on `Z / 37 Z`, `Z / 24 Z`,
         and `Z / 16 Z` (`nonvacuity_nilBohr_counting`,
         `nonvacuity_nilBohr_fiber_density_increment`) confirming joint
         satisfiability with strict proper outer nil-Bohr sets, strictly
         positive linear/quadratic/bilinear radii, nontrivial steps `h != 0`,
         and nontrivial density extraction.
  - What is NOT proved: despite overstated inline headings in the raw draft
    ("CLOSES B03 & OP-15B"), this module does NOT prove quantitative
    cardinality lower bounds for `B_2(r1, r2)` or `fiberCard`, does NOT prove
    multiplicative doubling or two-sided Bourgain/Green–Tao nil-Bohr
    regularity, does NOT derive an average fiber density increment from a
    `4`-AP-free or `5`-AP-free hypothesis, and does NOT resolve Erdős #142.
  - Forensic audit result: zero mathematical defects were found in any of the
    20 original theorem statements; all 20 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed
    solely due to syntax/tactic drift (`subst heq` eliminating `k` in
    `natFinSum_lt_of_le_exists_lt`, unreduced `let` bindings before `split`
    and bidirectional `rw [he]` in `circDist_add_le`, redundant `Nat.mod_mod`
    rewrite in `nilBohr2_mod`, and `Nat.add_mul` splitting `k + 2` as `k + 2`
    rather than `(k + 1) + 1` in `natFinSum_exists_le_avg`).
-/

namespace Erdos142.ZNilBohrB03Counting

/-! ### Part 1: Finite Sums & Exact Circular Distance on `Z/NZ` -/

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

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_lt_of_le_exists_lt {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → (∃ i0, i0 < k ∧ f i0 < g i0) → natFinSum f k < natFinSum g k
  | 0, _, ⟨_, hi0, _⟩ => absurd hi0 (Nat.not_lt_zero _)
  | k + 1, hle, ⟨i0, hi0, hlt⟩ => by
    simp only [natFinSum]
    by_cases heq : i0 = k
    · rw [heq] at hlt
      have h1 := natFinSum_mono k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := natFinSum_lt_of_le_exists_lt k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
        ⟨i0, by omega, hlt⟩
      have h2 := hle k (Nat.lt_succ_self k)
      omega

def circDist (N u : Nat) : Nat :=
  let r := u % N
  if r <= N - r then r else N - r

theorem circDist_mod (N u : Nat) : circDist N (u % N) = circDist N u := by
  unfold circDist
  simp

theorem circDist_zero (N : Nat) : circDist N 0 = 0 := by
  unfold circDist
  simp

theorem circDist_add_le (N : Nat) (hN : 0 < N) (u v : Nat) :
    circDist N (u + v) <= circDist N u + circDist N v := by
  unfold circDist
  dsimp only
  have hru : u % N < N := Nat.mod_lt u hN
  have hrv : v % N < N := Nat.mod_lt v hN
  have hmod : (u + v) % N = (u % N + v % N) % N := Nat.add_mod u v N
  rw [hmod]
  by_cases hsum : u % N + v % N < N
  · rw [Nat.mod_eq_of_lt hsum]
    split <;> split <;> split <;> omega
  · have hlt2 : u % N + v % N - N < N := by omega
    have hwrap : (u % N + v % N) % N = u % N + v % N - N := by
      have he : u % N + v % N = (u % N + v % N - N) + N := by omega
      calc (u % N + v % N) % N
          = ((u % N + v % N - N) + N) % N := congrArg (· % N) he
        _ = (u % N + v % N - N) % N := Nat.add_mod_right _ N
        _ = u % N + v % N - N := Nat.mod_eq_of_lt hlt2
    rw [hwrap]
    split <;> split <;> split <;> omega

theorem circDist_mul_le (N : Nat) (hN : 0 < N) (u : Nat) :
    ∀ k, circDist N (k * u) <= k * circDist N u
  | 0 => by simp [circDist_zero]
  | k + 1 => by
    have ih := circDist_mul_le N hN u k
    have he : (k + 1) * u = k * u + u := by rw [Nat.add_mul, Nat.one_mul]
    rw [he, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (circDist_add_le N hN (k * u) u) (Nat.add_le_add_right ih _)

/-! ### Part 2: Rank-`(d1, d2)` Quadratic / 2-Step Nil-Bohr Sets & Localized Bilinear Fibers on `Z/NZ` -/

def nilBohr2 (N d1 d2 : Nat) (a b : Nat → Nat) (rho1 rho2 x : Nat) : Bool :=
  (List.range d1).all (fun i => decide (circDist N (a i * x) <= rho1)) &&
  (List.range d2).all (fun j => decide (circDist N (b j * (x * x)) <= rho2))

def nilBohrFiber (N d1 d2 : Nat) (a b : Nat → Nat) (x del1 del2 eta2 h : Nat) : Bool :=
  nilBohr2 N d1 d2 a b del1 del2 h &&
  (List.range d2).all (fun j => decide (circDist N (2 * b j * x * h) <= eta2))

theorem nilBohr2_iff (N d1 d2 : Nat) (a b : Nat → Nat) (rho1 rho2 x : Nat) :
    nilBohr2 N d1 d2 a b rho1 rho2 x = true ↔
      (∀ i, i < d1 → circDist N (a i * x) <= rho1) ∧
      (∀ j, j < d2 → circDist N (b j * (x * x)) <= rho2) := by
  unfold nilBohr2
  simp [Bool.and_eq_true, List.all_eq_true, List.mem_range]

theorem nilBohrFiber_iff (N d1 d2 : Nat) (a b : Nat → Nat) (x del1 del2 eta2 h : Nat) :
    nilBohrFiber N d1 d2 a b x del1 del2 eta2 h = true ↔
      (∀ i, i < d1 → circDist N (a i * h) <= del1) ∧
      (∀ j, j < d2 → circDist N (b j * (h * h)) <= del2) ∧
      (∀ j, j < d2 → circDist N (2 * b j * x * h) <= eta2) := by
  unfold nilBohrFiber
  rw [Bool.and_eq_true, nilBohr2_iff]
  simp [List.all_eq_true, List.mem_range, and_assoc]

theorem nilBohr2_mod (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a b : Nat → Nat) (rho1 rho2 x : Nat) :
    nilBohr2 N d1 d2 a b rho1 rho2 (x % N) = nilBohr2 N d1 d2 a b rho1 rho2 x := by
  have _ := hN
  have h1 : ∀ i, circDist N (a i * (x % N)) = circDist N (a i * x) := fun i => by
    rw [← circDist_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, circDist_mod]
  have h2 : ∀ j, circDist N (b j * ((x % N) * (x % N))) = circDist N (b j * (x * x)) := fun j => by
    have hsq : ((x % N) * (x % N)) % N = (x * x) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← circDist_mod, Nat.mul_mod (b j), hsq, ← Nat.mul_mod (b j), circDist_mod]
  unfold nilBohr2
  have ha : (List.range d1).all (fun i => decide (circDist N (a i * (x % N)) <= rho1)) =
            (List.range d1).all (fun i => decide (circDist N (a i * x) <= rho1)) := by
    congr 1
    funext i
    rw [h1 i]
  have hb : (List.range d2).all (fun j => decide (circDist N (b j * ((x % N) * (x % N))) <= rho2)) =
            (List.range d2).all (fun j => decide (circDist N (b j * (x * x)) <= rho2)) := by
    congr 1
    funext j
    rw [h2 j]
  rw [ha, hb]

/-- **Exact Quadratic Nil-Bohr Polarized Step Closure**:
    For every `x ∈ B_2(r1, r2)`, every `h ∈ F_x(del1, del2, eta2)`, and every step `t : Nat`:
    `(x + t * h) % N ∈ B_2(r1 + t * del1, r2 + t * eta2 + t^2 * del2)`. -/
theorem nilBohr_quad_step_closure (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a b : Nat → Nat)
    (r1 r2 del1 del2 eta2 x h t : Nat)
    (hx : nilBohr2 N d1 d2 a b r1 r2 x = true)
    (hh : nilBohrFiber N d1 d2 a b x del1 del2 eta2 h = true) :
    nilBohr2 N d1 d2 a b (r1 + t * del1) (r2 + t * eta2 + (t * t) * del2) ((x + t * h) % N) = true := by
  rw [nilBohr2_mod N hN, nilBohr2_iff]
  have hx' := (nilBohr2_iff N d1 d2 a b r1 r2 x).mp hx
  have hh' := (nilBohrFiber_iff N d1 d2 a b x del1 del2 eta2 h).mp hh
  constructor
  · intro i hi
    have hlin : a i * (x + t * h) = a i * x + t * (a i * h) := by grind
    rw [hlin]
    have htri := circDist_add_le N hN (a i * x) (t * (a i * h))
    have hmul := circDist_mul_le N hN (a i * h) t
    have h1 := hx'.1 i hi
    have h2 := Nat.mul_le_mul_left t (hh'.1 i hi)
    omega
  · intro j hj
    have hquad : b j * ((x + t * h) * (x + t * h)) =
                 b j * (x * x) + (t * (2 * b j * x * h) + (t * t) * (b j * (h * h))) := by grind
    rw [hquad]
    have htri1 := circDist_add_le N hN (b j * (x * x))
      (t * (2 * b j * x * h) + (t * t) * (b j * (h * h)))
    have htri2 := circDist_add_le N hN (t * (2 * b j * x * h)) ((t * t) * (b j * (h * h)))
    have hmul1 := circDist_mul_le N hN (2 * b j * x * h) t
    have hmul2 := circDist_mul_le N hN (b j * (h * h)) (t * t)
    have hx2 := hx'.2 j hj
    have heta := Nat.mul_le_mul_left t (hh'.2.2 j hj)
    have hdel := Nat.mul_le_mul_left (t * t) (hh'.2.1 j hj)
    omega

theorem nilBohr2_mono (N d1 d2 : Nat) (a b : Nat → Nat) (r1 r2 s1 s2 x : Nat)
    (h1 : r1 <= s1) (h2 : r2 <= s2) (hx : nilBohr2 N d1 d2 a b r1 r2 x = true) :
    nilBohr2 N d1 d2 a b s1 s2 x = true := by
  rw [nilBohr2_iff] at hx ⊢
  exact ⟨fun i hi => Nat.le_trans (hx.1 i hi) h1, fun j hj => Nat.le_trans (hx.2 j hj) h2⟩

def ap4CountZ (N : Nat) (S : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun h =>
    if S x && S ((x + h) % N) && S ((x + 2 * h) % N) && S ((x + 3 * h) % N) then 1 else 0) N) N

def ap5CountZ (N : Nat) (S : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun h =>
    if S x && S ((x + h) % N) && S ((x + 2 * h) % N) && S ((x + 3 * h) % N) && S ((x + 4 * h) % N) then 1 else 0) N) N

def fiberCard (N d1 d2 : Nat) (a b : Nat → Nat) (x del1 del2 eta2 : Nat) : Nat :=
  natFinSum (fun h => if nilBohrFiber N d1 d2 a b x del1 del2 eta2 h then 1 else 0) N

/-- **Exact 4-AP Nil-Bohr Interior Counting Lemma on `Z/NZ`** (includes `h = 0`;
    see `nilBohr_4ap_nontrivial_counting` for the nontrivial `0 < h < N` version). -/
theorem nilBohr_4ap_interior_counting (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a b : Nat → Nat)
    (r1 r2 rho1 rho2 del1 del2 eta2 : Nat)
    (hr1 : r1 + 3 * del1 <= rho1) (hr2 : r2 + 3 * eta2 + 9 * del2 <= rho2) :
    natFinSum (fun x => if nilBohr2 N d1 d2 a b r1 r2 x then fiberCard N d1 d2 a b x del1 del2 eta2 else 0) N <=
      ap4CountZ N (nilBohr2 N d1 d2 a b rho1 rho2) := by
  unfold ap4CountZ fiberCard
  apply natFinSum_mono N
  intro x hx
  cases hBx : nilBohr2 N d1 d2 a b r1 r2 x
  · simp
  · simp only [ite_true]
    apply natFinSum_mono N
    intro h _
    cases hFh : nilBohrFiber N d1 d2 a b x del1 del2 eta2 h
    · simp
    · simp only [ite_true]
      have hstep : ∀ t, t <= 3 → nilBohr2 N d1 d2 a b rho1 rho2 ((x + t * h) % N) = true := by
        intro t ht
        have hc := nilBohr_quad_step_closure N hN d1 d2 a b r1 r2 del1 del2 eta2 x h t hBx hFh
        have ht1 : r1 + t * del1 <= rho1 := by
          have := Nat.mul_le_mul_right del1 ht
          omega
        have ht2 : r2 + t * eta2 + (t * t) * del2 <= rho2 := by
          have := Nat.mul_le_mul_right eta2 ht
          have hsq : t * t <= 9 := by
            have := Nat.mul_le_mul ht ht
            omega
          have := Nat.mul_le_mul_right del2 hsq
          omega
        exact nilBohr2_mono N d1 d2 a b _ _ rho1 rho2 _ ht1 ht2 hc
      have p0 : nilBohr2 N d1 d2 a b rho1 rho2 x = true := by
        have := hstep 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at this
        rw [Nat.mod_eq_of_lt hx] at this
        exact this
      have p1 : nilBohr2 N d1 d2 a b rho1 rho2 ((x + h) % N) = true := by
        have := hstep 1 (by omega)
        simp only [Nat.one_mul] at this
        exact this
      have p2 := hstep 2 (by omega)
      have p3 := hstep 3 (by omega)
      simp [p0, p1, p2, p3]

/-- **Exact 5-AP Nil-Bohr Interior Counting Lemma on `Z/NZ`** (includes `h = 0`). -/
theorem nilBohr_5ap_interior_counting (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a b : Nat → Nat)
    (r1 r2 rho1 rho2 del1 del2 eta2 : Nat)
    (hr1 : r1 + 4 * del1 <= rho1) (hr2 : r2 + 4 * eta2 + 16 * del2 <= rho2) :
    natFinSum (fun x => if nilBohr2 N d1 d2 a b r1 r2 x then fiberCard N d1 d2 a b x del1 del2 eta2 else 0) N <=
      ap5CountZ N (nilBohr2 N d1 d2 a b rho1 rho2) := by
  unfold ap5CountZ fiberCard
  apply natFinSum_mono N
  intro x hx
  cases hBx : nilBohr2 N d1 d2 a b r1 r2 x
  · simp
  · simp only [ite_true]
    apply natFinSum_mono N
    intro h _
    cases hFh : nilBohrFiber N d1 d2 a b x del1 del2 eta2 h
    · simp
    · simp only [ite_true]
      have hstep : ∀ t, t <= 4 → nilBohr2 N d1 d2 a b rho1 rho2 ((x + t * h) % N) = true := by
        intro t ht
        have hc := nilBohr_quad_step_closure N hN d1 d2 a b r1 r2 del1 del2 eta2 x h t hBx hFh
        have ht1 : r1 + t * del1 <= rho1 := by
          have := Nat.mul_le_mul_right del1 ht
          omega
        have ht2 : r2 + t * eta2 + (t * t) * del2 <= rho2 := by
          have := Nat.mul_le_mul_right eta2 ht
          have hsq : t * t <= 16 := by
            have := Nat.mul_le_mul ht ht
            omega
          have := Nat.mul_le_mul_right del2 hsq
          omega
        exact nilBohr2_mono N d1 d2 a b _ _ rho1 rho2 _ ht1 ht2 hc
      have p0 : nilBohr2 N d1 d2 a b rho1 rho2 x = true := by
        have := hstep 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at this
        rw [Nat.mod_eq_of_lt hx] at this
        exact this
      have p1 : nilBohr2 N d1 d2 a b rho1 rho2 ((x + h) % N) = true := by
        have := hstep 1 (by omega)
        simp only [Nat.one_mul] at this
        exact this
      have p2 := hstep 2 (by omega)
      have p3 := hstep 3 (by omega)
      have p4 := hstep 4 (by omega)
      simp [p0, p1, p2, p3, p4]

/-! ### Part 3: Exact Nil-Bohr Shell Regularity Pigeonhole & Localized Fiber Density Increment -/

theorem natFinSum_exists_le_avg (f : Nat → Nat) :
    ∀ K, 0 < K → ∃ r, r < K ∧ K * f r <= natFinSum f K
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, by omega, by simp [natFinSum]⟩
  | k + 2, _ => by
    match natFinSum_exists_le_avg f (k + 1) (by omega) with
    | ⟨r0, hr0, hle0⟩ =>
      by_cases hcmp : f (k + 1) <= f r0
      · refine ⟨k + 1, by omega, ?_⟩
        simp only [natFinSum]
        have h1 := Nat.mul_le_mul_left (k + 1) hcmp
        have h2 : (k + 1) * f (k + 1) <= natFinSum f (k + 1) := Nat.le_trans h1 hle0
        have hmul : (k + 2) * f (k + 1) = (k + 1) * f (k + 1) + f (k + 1) := by grind
        rw [hmul]
        simp only [natFinSum] at h2
        omega
      · refine ⟨r0, by omega, ?_⟩
        simp only [natFinSum]
        have hmul : (k + 2) * f r0 = (k + 1) * f r0 + f r0 := by grind
        rw [hmul]
        simp only [natFinSum] at hle0
        omega

/-- **Exact One-Step Additive Shell Regularity Pigeonhole** for any monotone sequence `c : Nat → Nat`. -/
theorem nilBohr_regular_radius_exists (c : Nat → Nat) (hmono : ∀ r, c r <= c (r + 1)) (K : Nat) (hK : 0 < K) :
    ∃ r, r < K ∧ K * (c (r + 1) - c r) <= c K - c 0 := by
  have htel : ∀ m, natFinSum (fun r => c (r + 1) - c r) m = c m - c 0 := by
    intro m
    induction m with
    | zero => simp [natFinSum]
    | succ q ih =>
      simp only [natFinSum]
      rw [ih]
      have h0q : c 0 <= c q := by
        clear ih
        induction q with
        | zero => exact Nat.le_refl _
        | succ t iht => exact Nat.le_trans iht (hmono t)
      have hq1 := hmono q
      omega
  match natFinSum_exists_le_avg (fun r => c (r + 1) - c r) K hK with
  | ⟨r, hr, hle⟩ =>
    rw [htel K] at hle
    exact ⟨r, hr, hle⟩

/-- **Exact Localized Nil-Bohr Fiber Density Increment (Weighted Averaging Extraction)**. -/
theorem nilBohr_fiber_density_increment (N : Nat) (B_in : Nat → Bool) (w num : Nat → Nat) (D N_den : Nat)
    (hdom : ∀ x, x < N → w x = 0 → num x = 0)
    (hpos : 0 < natFinSum (fun x => if B_in x then w x else 0) N)
    (havg : D * natFinSum (fun x => if B_in x then w x else 0) N <=
            N_den * natFinSum (fun x => if B_in x then num x else 0) N) :
    ∃ x0, x0 < N ∧ B_in x0 = true ∧ 0 < w x0 ∧ D * w x0 <= N_den * num x0 := by
  by_cases hex : ∃ x0, x0 < N ∧ B_in x0 = true ∧ 0 < w x0 ∧ D * w x0 <= N_den * num x0
  · exact hex
  · exfalso
    have hlt_all : ∀ x, x < N → B_in x = true → 0 < w x → N_den * num x < D * w x := by
      intro x hx hB hwx
      by_cases hle : D * w x <= N_den * num x
      · exact absurd ⟨x, hx, hB, hwx, hle⟩ hex
      · omega
    have hex1 : ∃ x1, x1 < N ∧ B_in x1 = true ∧ 0 < w x1 := by
      by_cases h1 : ∃ x1, x1 < N ∧ B_in x1 = true ∧ 0 < w x1
      · exact h1
      · exfalso
        have hz : natFinSum (fun x => if B_in x then w x else 0) N = 0 := by
          have h0 : ∀ x, x < N → (if B_in x then w x else 0) = 0 := by
            intro x hx
            cases hB : B_in x
            · simp
            · simp only [ite_true]
              by_cases hw0 : w x = 0
              · exact hw0
              · exact absurd ⟨x, hx, hB, by omega⟩ h1
          rw [natFinSum_congr N h0, natFinSum_zero]
        omega
    have hle_pt : ∀ x, x < N →
        (if B_in x then N_den * num x else 0) <= (if B_in x then D * w x else 0) := by
      intro x hx
      cases hB : B_in x
      · simp
      · simp only [ite_true]
        by_cases hw0 : w x = 0
        · rw [hw0, hdom x hx hw0]
          simp
        · exact Nat.le_of_lt (hlt_all x hx hB (by omega))
    match hex1 with
    | ⟨x1, hx1, hBx1, hwx1⟩ =>
      have hstrict := natFinSum_lt_of_le_exists_lt N hle_pt
        ⟨x1, hx1, by simp only [hBx1, ite_true]; exact hlt_all x1 hx1 hBx1 hwx1⟩
      have hL : natFinSum (fun x => if B_in x then N_den * num x else 0) N =
                N_den * natFinSum (fun x => if B_in x then num x else 0) N := by
        rw [← natFinSum_mul_left]
        apply natFinSum_congr N
        intro x _
        cases B_in x <;> simp
      have hR : natFinSum (fun x => if B_in x then D * w x else 0) N =
                D * natFinSum (fun x => if B_in x then w x else 0) N := by
        rw [← natFinSum_mul_left]
        apply natFinSum_congr N
        intro x _
        cases B_in x <;> simp
      rw [hL, hR] at hstrict
      omega

/-! ### Part 4: Audited Nontrivial-Step Verification & Non-Vacuity Witnesses -/

/-- Nontrivial-step (`0 < h < N`) 4-AP nil-Bohr interior counting bound, confirming that
    `nilBohr_4ap_interior_counting` is not an artifact of including trivial `h = 0` terms. -/
theorem nilBohr_4ap_nontrivial_counting (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a b : Nat → Nat)
    (r1 r2 rho1 rho2 del1 del2 eta2 : Nat)
    (hr1 : r1 + 3 * del1 <= rho1) (hr2 : r2 + 3 * eta2 + 9 * del2 <= rho2) :
    natFinSum (fun x =>
      if nilBohr2 N d1 d2 a b r1 r2 x then
        natFinSum (fun h => if decide (0 < h) && nilBohrFiber N d1 d2 a b x del1 del2 eta2 h then 1 else 0) N
      else 0) N <=
    natFinSum (fun x => natFinSum (fun h =>
      let S := nilBohr2 N d1 d2 a b rho1 rho2
      if decide (0 < h) && S x && S ((x + h) % N) && S ((x + 2 * h) % N) && S ((x + 3 * h) % N) then 1 else 0) N) N := by
  apply natFinSum_mono N
  intro x hx
  cases hBx : nilBohr2 N d1 d2 a b r1 r2 x
  · simp
  · simp only [ite_true]
    apply natFinSum_mono N
    intro h _
    cases hpos : decide (0 < h)
    · simp
    · simp only [Bool.true_and]
      cases hFh : nilBohrFiber N d1 d2 a b x del1 del2 eta2 h
      · simp
      · simp only [ite_true]
        have hstep : ∀ t, t <= 3 → nilBohr2 N d1 d2 a b rho1 rho2 ((x + t * h) % N) = true := by
          intro t ht
          have hc := nilBohr_quad_step_closure N hN d1 d2 a b r1 r2 del1 del2 eta2 x h t hBx hFh
          have ht1 : r1 + t * del1 <= rho1 := by
            have := Nat.mul_le_mul_right del1 ht
            omega
          have ht2 : r2 + t * eta2 + (t * t) * del2 <= rho2 := by
            have := Nat.mul_le_mul_right eta2 ht
            have hsq : t * t <= 9 := by
              have := Nat.mul_le_mul ht ht
              omega
            have := Nat.mul_le_mul_right del2 hsq
            omega
          exact nilBohr2_mono N d1 d2 a b _ _ rho1 rho2 _ ht1 ht2 hc
        have p0 : nilBohr2 N d1 d2 a b rho1 rho2 x = true := by
          have := hstep 0 (by omega)
          simp only [Nat.zero_mul, Nat.add_zero] at this
          rw [Nat.mod_eq_of_lt hx] at this
          exact this
        have p1 : nilBohr2 N d1 d2 a b rho1 rho2 ((x + h) % N) = true := by
          have := hstep 1 (by omega)
          simp only [Nat.one_mul] at this
          exact this
        have p2 := hstep 2 (by omega)
        have p3 := hstep 3 (by omega)
        simp [p0, p1, p2, p3]

/-- Instantiation of `nilBohr_regular_radius_exists` on any nested rank-`(d1, d2)` quadratic
    nil-Bohr cardinality sequence `c r = |B_2(r1 + r * s1, r2 + r * s2)|`. -/
theorem nilBohr_shell_regular_radius_exists (N d1 d2 : Nat) (a b : Nat → Nat)
    (r1 r2 s1 s2 K : Nat) (hK : 0 < K) :
    let c := fun r => natFinSum (fun x => if nilBohr2 N d1 d2 a b (r1 + r * s1) (r2 + r * s2) x then 1 else 0) N
    ∃ r, r < K ∧ K * (c (r + 1) - c r) <= c K - c 0 := by
  exact nilBohr_regular_radius_exists
    (fun r => natFinSum (fun x => if nilBohr2 N d1 d2 a b (r1 + r * s1) (r2 + r * s2) x then 1 else 0) N)
    (fun r => by
      apply natFinSum_mono N
      intro x _
      cases hx : nilBohr2 N d1 d2 a b (r1 + r * s1) (r2 + r * s2) x
      · simp
      · have hnext : nilBohr2 N d1 d2 a b (r1 + (r + 1) * s1) (r2 + (r + 1) * s2) x = true := by
          apply nilBohr2_mono N d1 d2 a b (r1 + r * s1) (r2 + r * s2)
            (r1 + (r + 1) * s1) (r2 + (r + 1) * s2) x
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · exact hx
        simp [hnext])
    K hK

/-- Concrete non-vacuity witnesses for `nilBohr_quad_step_closure`,
    `nilBohr_4ap_interior_counting`, `nilBohr_5ap_interior_counting`, and
    `nilBohr_4ap_nontrivial_counting`:
    (1) On `Z / 37 Z` with strictly positive radii `(r1, r2, del1, del2, eta2) = (1, 1, 1, 1, 2)`
        and outer radii `(4, 16)`, `1 ∈ B_in`, `1 ∈ F_1` (`h = 1 != 0`), `10 ∉ B_out` (both
        linear and quadratic outer constraints are strict), and all 4 points `(1, 2, 3, 4)`
        lie in `B_out`.
    (2) On `Z / 24 Z` with `a_0 = 1, b_0 = 6`, interior `(2, 0)`, fiber `(2, 0, 0)`, and
        strict proper outer set `B_out = B_2(10, 0)` (violated linearly by `12 ∉ B_out` and
        quadratically by `1 ∉ B_out`), the interior fiber sum is `9`, the nontrivial-step
        (`0 < h`) interior fiber sum is `6 > 0`, and both `9 <= ap4CountZ 24 B_out` and
        `9 <= ap5CountZ 24 B_out` hold. -/
theorem nonvacuity_nilBohr_counting :
    (let a : Nat → Nat := fun _ => 1
     let b : Nat → Nat := fun _ => 1
     nilBohr2 37 1 1 a b 1 1 1 = true ∧
     nilBohrFiber 37 1 1 a b 1 1 1 2 1 = true ∧
     nilBohr2 37 1 1 a b 4 16 10 = false ∧
     (∀ t, t <= 3 → nilBohr2 37 1 1 a b 4 16 ((1 + t * 1) % 37) = true)) ∧
    (let a : Nat → Nat := fun _ => 1
     let b : Nat → Nat := fun _ => 6
     nilBohr2 24 1 1 a b 10 0 1 = false ∧
     nilBohr2 24 1 1 a b 10 0 12 = false ∧
     natFinSum (fun x => if nilBohr2 24 1 1 a b 2 0 x then fiberCard 24 1 1 a b x 2 0 0 else 0) 24 = 9 ∧
     natFinSum (fun x => if nilBohr2 24 1 1 a b 2 0 x then
       natFinSum (fun h => if decide (0 < h) && nilBohrFiber 24 1 1 a b x 2 0 0 h then 1 else 0) 24
       else 0) 24 = 6 ∧
     9 <= ap4CountZ 24 (nilBohr2 24 1 1 a b 10 0) ∧
     9 <= ap5CountZ 24 (nilBohr2 24 1 1 a b 10 0)) := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro t ht
    have hc := nilBohr_quad_step_closure 37 (by omega) 1 1 (fun _ => 1) (fun _ => 1)
      1 1 1 1 2 1 1 t (by decide) (by decide)
    apply nilBohr2_mono 37 1 1 (fun _ => 1) (fun _ => 1) _ _ 4 16 _ _ _ hc
    · omega
    · have hsq : t * t <= 9 := by
        have := Nat.mul_le_mul ht ht
        omega
      omega
  · have hsum : natFinSum (fun x => if nilBohr2 24 1 1 (fun _ => 1) (fun _ => 6) 2 0 x then
        fiberCard 24 1 1 (fun _ => 1) (fun _ => 6) x 2 0 0 else 0) 24 = 9 := by decide
    have h4 := nilBohr_4ap_interior_counting 24 (by omega) 1 1 (fun _ => 1) (fun _ => 6)
      2 0 10 0 2 0 0 (by omega) (by omega)
    have h5 := nilBohr_5ap_interior_counting 24 (by omega) 1 1 (fun _ => 1) (fun _ => 6)
      2 0 10 0 2 0 0 (by omega) (by omega)
    rw [hsum] at h4 h5
    exact ⟨by decide, by decide, hsum, by decide, h4, h5⟩

/-- Concrete nontrivial non-vacuity witness for `nilBohr_fiber_density_increment` on `Z / 16 Z`:
    with `B_in = B_2(2, 0) = {0, 2, 14}`, `w x = fiberCard ... = 3` on `B_in`, and
    `A = {0, 2, 4, 14}` giving average fiber density `8 / 9` (while `x = 14` attains only
    `2 / 3 < 8 / 9`), all three hypotheses hold and `nilBohr_fiber_density_increment` extracts
    a genuine interior point `x0 < 16` achieving `8 * w x0 <= 9 * num x0`. -/
theorem nonvacuity_nilBohr_fiber_density_increment :
    let a : Nat → Nat := fun _ => 1
    let b : Nat → Nat := fun _ => 4
    let B_in : Nat → Bool := nilBohr2 16 1 1 a b 2 0
    let w : Nat → Nat := fun x => fiberCard 16 1 1 a b x 2 0 0
    let A : Nat → Bool := fun y => decide (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 14)
    let num : Nat → Nat := fun x =>
      natFinSum (fun h => if nilBohrFiber 16 1 1 a b x 2 0 0 h && A ((x + h) % 16) then 1 else 0) 16
    (B_in 14 = true ∧ 9 * num 14 < 8 * w 14) ∧
    (∃ x0, x0 < 16 ∧ B_in x0 = true ∧ 0 < w x0 ∧ 8 * w x0 <= 9 * num x0) := by
  dsimp only
  constructor
  · decide
  · apply nilBohr_fiber_density_increment 16
    · intro x _ hw0
      have hle : natFinSum (fun h =>
          if nilBohrFiber 16 1 1 (fun _ => 1) (fun _ => 4) x 2 0 0 h &&
             decide ((x + h) % 16 = 0 ∨ (x + h) % 16 = 2 ∨ (x + h) % 16 = 4 ∨ (x + h) % 16 = 14)
          then 1 else 0) 16 <= fiberCard 16 1 1 (fun _ => 1) (fun _ => 4) x 2 0 0 := by
        unfold fiberCard
        apply natFinSum_mono 16
        intro h _
        cases nilBohrFiber 16 1 1 (fun _ => 1) (fun _ => 4) x 2 0 0 h
        · simp
        · simp only [Bool.true_and, ite_true]
          split <;> omega
      omega
    · decide
    · decide

end Erdos142.ZNilBohrB03Counting
