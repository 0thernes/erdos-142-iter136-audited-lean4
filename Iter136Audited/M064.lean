set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M064 — Exact Green–Tao (2017) Bilinear Bohr Closure & Weighted Quadratic-Factor Density Increment

- **Original atlas filename:** `Z_GT17_BilinearBohr_Increment.lean`
- **Namespace:** `Erdos142.ZGT17BilinearBohr`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic and elaboration errors (`subst heq` eliminating `k` in
`intFinSum_lt_of_le_exists_lt`, unreduced `let` bindings before `split` and an ambiguous
`rw [he]` in `circDist_add_le`, a `Nat.mul_mod` rewrite mismatch in `quadFactorAtom_mod`,
and unresolved metavariables, `let`-opaque `omega` goals, and single-line `by omega;`
tactic parsing in `gt17_quad_factor_weighted_increment`). No mathematical defects were
found in any of the 22 original theorem statements. All 22 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
three concrete nonvacuity theorems (`nonvacuity_gt17_bilinear_4ap_interior_counting`,
`nonvacuity_gt17_quad_factor_weighted_increment`, and
`nonvacuity_gt17_l2_discrepancy_to_weighted_increment`) showing that the hypotheses of
the main theorems are jointly satisfiable by nontrivial witnesses.

**Exact formal boundary:** This module machine-checks (1) finite-sum algebra and the
exact circular-distance triangle and scaling inequalities on `Z/NZ` (`N > 0`);
(2) exact step closure `x + t*h (mod N)` for rank-`(d1, d2)` quadratic-factor Bohr
atoms `Q_atom(a, M, L; r1, r2)` under localized bilinear Bohr step sets
`B_x(del1, del2, eta2)`, yielding an exact lower bound on the total modular 4-AP count
`ap4CountZ` (counting all `(x, h) ∈ {0, ..., N-1}^2`, including trivial `h = 0`);
and (3) the exact zero-sum positive-part half-`L^1` identity together with cleared-denominator
weighted `L^1` and `L^2`-to-weighted cell density-increment theorems (sharp constant `2`,
zero division) over arbitrary finite integer partitions. It does not formalize Bohr-set
cardinality lower bounds, quadratic-factor regularity, the Gowers `U^3` inverse theorem,
multi-round density-increment iteration, or any asymptotic bound on `r_4(N)` or `r_k(N)`.
-/

namespace Erdos142.ZGT17BilinearBohr

/-! ### Part 1: Finite Sums & Exact Circular Distance on `Z/NZ` -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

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

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_sub f g k]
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

theorem intFinSum_lt_of_le_exists_lt {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → (∃ i0, i0 < k ∧ f i0 < g i0) → intFinSum f k < intFinSum g k
  | 0, _, ⟨_, hi0, _⟩ => absurd hi0 (Nat.not_lt_zero _)
  | k + 1, hle, ⟨i0, hi0, hlt⟩ => by
    simp only [intFinSum]
    by_cases heq : i0 = k
    · have hlt_k : f k < g k := heq ▸ hlt
      have h1 := intFinSum_mono k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := intFinSum_lt_of_le_exists_lt k (fun i hi => hle i (Nat.lt_succ_of_lt hi)) ⟨i0, by omega, hlt⟩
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
  dsimp only [circDist]
  have hru : u % N < N := Nat.mod_lt u hN
  have hrv : v % N < N := Nat.mod_lt v hN
  rw [Nat.add_mod u v N]
  by_cases hsum : u % N + v % N < N
  · rw [Nat.mod_eq_of_lt hsum]
    split <;> split <;> split <;> omega
  · have hlt2 : u % N + v % N - N < N := by omega
    have hwrap : (u % N + v % N) % N = u % N + v % N - N := by
      calc (u % N + v % N) % N
          = ((u % N + v % N - N) + N) % N := by congr 1; omega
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

/-! ### Part 2: Green–Tao (2017) Bilinear Bohr Sets & 4-AP Quadratic-Factor Closure on `Z/NZ` -/

/-- Rank-`(d1, d2)` Quadratic-Factor Atom on `Z/NZ`:
    `Q_atom(a, M, L; r1, r2) = {x : ∀ i<d1, ||a_i x|| <= r1 ∧ ∀ j<d2, ||M_j x^2 + L_j x|| <= r2}`. -/
def quadFactorAtom (N d1 d2 : Nat) (a M L : Nat → Nat) (r1 r2 x : Nat) : Bool :=
  (List.range d1).all (fun i => decide (circDist N (a i * x) <= r1)) &&
  (List.range d2).all (fun j => decide (circDist N (M j * (x * x) + L j * x) <= r2))

/-- Localized Green–Tao Bilinear Bohr Step Set at basepoint `x`:
    `B_x(del1, del2, eta2) = {h : ∀ i<d1, ||a_i h|| <= del1 ∧ ∀ j<d2, ||M_j h^2|| <= del2 ∧ ||2 M_j x h + L_j h|| <= eta2}`. -/
def bilinStepSet (N d1 d2 : Nat) (a M L : Nat → Nat) (x del1 del2 eta2 h : Nat) : Bool :=
  (List.range d1).all (fun i => decide (circDist N (a i * h) <= del1)) &&
  (List.range d2).all (fun j => decide (circDist N (M j * (h * h)) <= del2)) &&
  (List.range d2).all (fun j => decide (circDist N (2 * M j * x * h + L j * h) <= eta2))

theorem quadFactorAtom_iff (N d1 d2 : Nat) (a M L : Nat → Nat) (r1 r2 x : Nat) :
    quadFactorAtom N d1 d2 a M L r1 r2 x = true ↔
      (∀ i, i < d1 → circDist N (a i * x) <= r1) ∧
      (∀ j, j < d2 → circDist N (M j * (x * x) + L j * x) <= r2) := by
  unfold quadFactorAtom
  simp [Bool.and_eq_true, List.all_eq_true, List.mem_range]

theorem bilinStepSet_iff (N d1 d2 : Nat) (a M L : Nat → Nat) (x del1 del2 eta2 h : Nat) :
    bilinStepSet N d1 d2 a M L x del1 del2 eta2 h = true ↔
      (∀ i, i < d1 → circDist N (a i * h) <= del1) ∧
      (∀ j, j < d2 → circDist N (M j * (h * h)) <= del2) ∧
      (∀ j, j < d2 → circDist N (2 * M j * x * h + L j * h) <= eta2) := by
  unfold bilinStepSet
  simp [Bool.and_eq_true, List.all_eq_true, List.mem_range, and_assoc]

theorem quadFactorAtom_mod (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a M L : Nat → Nat) (r1 r2 x : Nat) :
    quadFactorAtom N d1 d2 a M L r1 r2 (x % N) = quadFactorAtom N d1 d2 a M L r1 r2 x := by
  let _ := hN
  have h1 : ∀ i, circDist N (a i * (x % N)) = circDist N (a i * x) := fun i => by
    have hmod : (a i * (x % N)) % N = (a i * x) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← circDist_mod, hmod, circDist_mod]
  have h2 : ∀ j, circDist N (M j * ((x % N) * (x % N)) + L j * (x % N)) =
      circDist N (M j * (x * x) + L j * x) := fun j => by
    have hsq : ((x % N) * (x % N)) % N = (x * x) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm1 : (M j * ((x % N) * (x % N))) % N = (M j * (x * x)) % N := by
      rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
    have hm2 : (L j * (x % N)) % N = (L j * x) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hsum : (M j * ((x % N) * (x % N)) + L j * (x % N)) % N =
        (M j * (x * x) + L j * x) % N := by
      rw [Nat.add_mod, hm1, hm2, ← Nat.add_mod]
    rw [← circDist_mod, hsum, circDist_mod]
  unfold quadFactorAtom
  have ha : (List.range d1).all (fun i => decide (circDist N (a i * (x % N)) <= r1)) =
            (List.range d1).all (fun i => decide (circDist N (a i * x) <= r1)) := by
    congr 1
    funext i
    rw [h1 i]
  have hb : (List.range d2).all (fun j => decide (circDist N (M j * ((x % N) * (x % N)) + L j * (x % N)) <= r2)) =
            (List.range d2).all (fun j => decide (circDist N (M j * (x * x) + L j * x) <= r2)) := by
    congr 1
    funext j
    rw [h2 j]
  rw [ha, hb]

theorem quadFactorAtom_mono (N d1 d2 : Nat) (a M L : Nat → Nat) (r1 r2 s1 s2 x : Nat)
    (h1 : r1 <= s1) (h2 : r2 <= s2) (hx : quadFactorAtom N d1 d2 a M L r1 r2 x = true) :
    quadFactorAtom N d1 d2 a M L s1 s2 x = true := by
  rw [quadFactorAtom_iff] at hx ⊢
  exact ⟨fun i hi => Nat.le_trans (hx.1 i hi) h1, fun j hj => Nat.le_trans (hx.2 j hj) h2⟩

/-- **MAIN OP-12 THEOREM 1A (EXACT GREEN–TAO 2017 BILINEAR BOHR STEP CLOSURE)**: -/
theorem gt17_bilinear_bohr_step_closure (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a M L : Nat → Nat)
    (r1 r2 del1 del2 eta2 x h t : Nat)
    (hx : quadFactorAtom N d1 d2 a M L r1 r2 x = true)
    (hh : bilinStepSet N d1 d2 a M L x del1 del2 eta2 h = true) :
    quadFactorAtom N d1 d2 a M L (r1 + t * del1) (r2 + t * eta2 + (t * t) * del2) ((x + t * h) % N) = true := by
  rw [quadFactorAtom_mod N hN, quadFactorAtom_iff]
  have hx' := (quadFactorAtom_iff N d1 d2 a M L r1 r2 x).mp hx
  have hh' := (bilinStepSet_iff N d1 d2 a M L x del1 del2 eta2 h).mp hh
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
    have hq : M j * ((x + t * h) * (x + t * h)) + L j * (x + t * h) =
              (M j * (x * x) + L j * x) + (t * (2 * M j * x * h + L j * h) + (t * t) * (M j * (h * h))) := by
      grind
    rw [hq]
    have htri1 := circDist_add_le N hN (M j * (x * x) + L j * x)
      (t * (2 * M j * x * h + L j * h) + (t * t) * (M j * (h * h)))
    have htri2 := circDist_add_le N hN (t * (2 * M j * x * h + L j * h)) ((t * t) * (M j * (h * h)))
    have hmul1 := circDist_mul_le N hN (2 * M j * x * h + L j * h) t
    have hmul2 := circDist_mul_le N hN (M j * (h * h)) (t * t)
    have hx2 := hx'.2 j hj
    have heta := Nat.mul_le_mul_left t (hh'.2.2 j hj)
    have hdel := Nat.mul_le_mul_left (t * t) (hh'.2.1 j hj)
    omega

def ap4CountZ (N : Nat) (S : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun h =>
    if S x && S ((x + h) % N) && S ((x + 2 * h) % N) && S ((x + 3 * h) % N) then 1 else 0) N) N

def bilinStepCard (N d1 d2 : Nat) (a M L : Nat → Nat) (x del1 del2 eta2 : Nat) : Nat :=
  natFinSum (fun h => if bilinStepSet N d1 d2 a M L x del1 del2 eta2 h then 1 else 0) N

/-- **MAIN OP-12 THEOREM 1B (EXACT GREEN–TAO 2017 BILINEAR BOHR 4-AP INTERIOR COUNTING)**: -/
theorem gt17_bilinear_4ap_interior_counting (N : Nat) (hN : 0 < N) (d1 d2 : Nat) (a M L : Nat → Nat)
    (r1 r2 rho1 rho2 del1 del2 eta2 : Nat)
    (hr1 : r1 + 3 * del1 <= rho1) (hr2 : r2 + 3 * eta2 + 9 * del2 <= rho2) :
    natFinSum (fun x => if quadFactorAtom N d1 d2 a M L r1 r2 x then bilinStepCard N d1 d2 a M L x del1 del2 eta2 else 0) N <=
      ap4CountZ N (quadFactorAtom N d1 d2 a M L rho1 rho2) := by
  unfold ap4CountZ bilinStepCard
  apply natFinSum_mono N
  intro x hx
  cases hQx : quadFactorAtom N d1 d2 a M L r1 r2 x
  · simp
  · simp only [ite_true]
    apply natFinSum_mono N
    intro h _
    cases hBh : bilinStepSet N d1 d2 a M L x del1 del2 eta2 h
    · simp
    · simp only [ite_true]
      have hstep : ∀ t, t <= 3 → quadFactorAtom N d1 d2 a M L rho1 rho2 ((x + t * h) % N) = true := by
        intro t ht
        have hc := gt17_bilinear_bohr_step_closure N hN d1 d2 a M L r1 r2 del1 del2 eta2 x h t hQx hBh
        have ht1 : r1 + t * del1 <= rho1 := by
          have hm := Nat.mul_le_mul_right del1 ht
          omega
        have ht2 : r2 + t * eta2 + (t * t) * del2 <= rho2 := by
          have hm1 := Nat.mul_le_mul_right eta2 ht
          have hsq : t * t <= 9 := by
            have hm2 := Nat.mul_le_mul ht ht
            omega
          have hm3 := Nat.mul_le_mul_right del2 hsq
          omega
        exact quadFactorAtom_mono N d1 d2 a M L _ _ rho1 rho2 _ ht1 ht2 hc
      have p0 : quadFactorAtom N d1 d2 a M L rho1 rho2 x = true := by
        have h0 := hstep 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0
        rw [Nat.mod_eq_of_lt hx] at h0
        exact h0
      have p1 : quadFactorAtom N d1 d2 a M L rho1 rho2 ((x + h) % N) = true := by
        have h1 := hstep 1 (by omega)
        simp only [Nat.one_mul] at h1
        exact h1
      have p2 := hstep 2 (by omega)
      have p3 := hstep 3 (by omega)
      simp [p0, p1, p2, p3]

/-! ### Part 3: Exact Weighted Green–Tao (2017) Quadratic-Factor Density Increment (`Const 2`, Zero Division!) -/

def intPos (x : Int) : Int := if 0 <= x then x else 0

def intAbs (x : Int) : Int := if 0 <= x then x else -x

theorem intPos_add_abs (x : Int) : 2 * intPos x = intAbs x + x := by
  unfold intPos intAbs
  split <;> omega

/-- **MAIN OP-12 THEOREM 2A (EXACT ZERO-SUM POSITIVE-PART HALF-`L^1` IDENTITY)**:
    Whenever `∑_{c < K} Δ_c = 0`, `2 * ∑_{c < K} max(Δ_c, 0) = ∑_{c < K} |Δ_c|`. -/
theorem gt17_zero_sum_pos_part_eq_half_l1 (K : Nat) (Δ : Nat → Int) (hsum0 : intFinSum Δ K = 0) :
    2 * intFinSum (fun c => intPos (Δ c)) K = intFinSum (fun c => intAbs (Δ c)) K := by
  rw [← intFinSum_mul_left]
  rw [intFinSum_congr K (fun c _ => intPos_add_abs (Δ c)), intFinSum_add, hsum0, Int.add_zero]

/-- **MAIN OP-12 THEOREM 2B (EXACT WEIGHTED GREEN–TAO 2017 QUADRATIC-FACTOR DENSITY INCREMENT)**:
    For ANY partition of `B` into `K` quadratic-factor cells of sizes `sz(c) >= 0` (`∑ sz = |B| > 0`)
    and intersection counts `inter(c)` (`0 <= inter(c) <= sz(c)`, `∑ inter = |A|`), letting
    `Δ_c = |B| * inter(c) - |A| * sz(c)`:
    if `∑_{c < K} |Δ_c| >= D`, then there EXISTS a nonempty cell `c* < K` (`0 < sz c*`) with:
      `2 * |B| * (|B| * inter c* - |A| * sz c*) >= D * sz c*`
    (equivalently, `|A ∩ C_{c*}| / |C_{c*}| >= |A| / |B| + D / (2 * |B|^2)`). -/
theorem gt17_quad_factor_weighted_increment (K : Nat) (sz inter : Nat → Int) (D : Int)
    (hsz_nn : ∀ c, c < K → 0 <= sz c)
    (hinter_le : ∀ c, c < K → 0 <= inter c ∧ inter c <= sz c)
    (hB_pos : 0 < intFinSum sz K)
    (hL1 : D <= intFinSum (fun c => intAbs (intFinSum sz K * inter c - intFinSum inter K * sz c)) K) :
    ∃ c0, c0 < K ∧ 0 < sz c0 ∧
      D * sz c0 <= 2 * intFinSum sz K * (intFinSum sz K * inter c0 - intFinSum inter K * sz c0) := by
  let B := intFinSum sz K
  let A := intFinSum inter K
  let Δ : Nat → Int := fun c => B * inter c - A * sz c
  have hB_pos' : 0 < B := hB_pos
  have hL1' : D <= intFinSum (fun c => intAbs (Δ c)) K := hL1
  have hsum0 : intFinSum Δ K = 0 := by
    unfold Δ
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_mul_left]
    unfold A B
    grind
  have hpos_eq : 2 * intFinSum (fun c => intPos (Δ c)) K = intFinSum (fun c => intAbs (Δ c)) K :=
    gt17_zero_sum_pos_part_eq_half_l1 K Δ hsum0
  by_cases hex : ∃ c0, c0 < K ∧ 0 < sz c0 ∧ D * sz c0 <= 2 * B * Δ c0
  · exact hex
  · exfalso
    have hlt_pos : ∀ c, c < K → 0 < sz c → 2 * B * Δ c < D * sz c := by
      intro c hc hsz
      by_cases hle : D * sz c <= 2 * B * Δ c
      · exact absurd ⟨c, hc, hsz, hle⟩ hex
      · omega
    have hex1 : ∃ c1, c1 < K ∧ 0 < sz c1 := by
      by_cases h1 : ∃ c1, c1 < K ∧ 0 < sz c1
      · exact h1
      · exfalso
        have h0 : intFinSum sz K = 0 := by
          calc intFinSum sz K
              = intFinSum (fun _ => (0 : Int)) K := intFinSum_congr K (fun c hc => by
                  have hnn := hsz_nn c hc
                  by_cases hp : 0 < sz c
                  · exact absurd ⟨c, hc, hp⟩ h1
                  · omega)
            _ = 0 := intFinSum_zero K
        omega
    by_cases hD_pos : 0 < D
    · have hle_pt : ∀ c, c < K → 2 * B * intPos (Δ c) <= D * sz c := by
        intro c hc
        have hsz := hsz_nn c hc
        by_cases hsz0 : sz c = 0
        · have hi0 : inter c = 0 := by
            have hi := hinter_le c hc
            omega
          have hd0 : Δ c = 0 := by
            unfold Δ
            rw [hsz0, hi0]
            simp
          rw [hsz0, hd0]
          unfold intPos
          simp
        · have hpos_c : 0 < sz c := by omega
          have hlt := hlt_pos c hc hpos_c
          unfold intPos
          split
          · omega
          · have hmul : 0 < D * sz c := Int.mul_pos hD_pos hpos_c
            omega
      match hex1 with
      | ⟨c1, hc1, hsz1⟩ =>
        have hstrict_c1 : 2 * B * intPos (Δ c1) < D * sz c1 := by
          have hlt := hlt_pos c1 hc1 hsz1
          unfold intPos
          split
          · exact hlt
          · have hmul : 0 < D * sz c1 := Int.mul_pos hD_pos hsz1
            omega
        have hsum_lt := intFinSum_lt_of_le_exists_lt K hle_pt ⟨c1, hc1, hstrict_c1⟩
        rw [intFinSum_mul_left, intFinSum_mul_left] at hsum_lt
        have hsum_lt' : 2 * B * intFinSum (fun c => intPos (Δ c)) K < D * B := hsum_lt
        have hge : D * B <= 2 * B * intFinSum (fun c => intPos (Δ c)) K := by
          have h1 := Int.mul_le_mul_of_nonneg_right hL1' (Int.le_of_lt hB_pos')
          have h2 : 2 * B * intFinSum (fun c => intPos (Δ c)) K =
              intFinSum (fun c => intAbs (Δ c)) K * B := by
            grind
          omega
        omega
    · have hle_pt : ∀ c, c < K → 2 * B * Δ c <= 0 := by
        intro c hc
        have hsz := hsz_nn c hc
        by_cases hsz0 : sz c = 0
        · have hi0 : inter c = 0 := by
            have hi := hinter_le c hc
            omega
          unfold Δ
          rw [hsz0, hi0]
          simp
        · have hlt := hlt_pos c hc (by omega)
          have hDsz : D * sz c <= 0 := by
            have hn : 0 <= -D := by omega
            have hmul := Int.mul_nonneg hn hsz
            grind
          omega
      match hex1 with
      | ⟨c1, hc1, hsz1⟩ =>
        have hstrict_c1 : 2 * B * Δ c1 < 0 := by
          have hlt := hlt_pos c1 hc1 hsz1
          have hDsz : D * sz c1 <= 0 := by
            have hn : 0 <= -D := by omega
            have hmul := Int.mul_nonneg hn (Int.le_of_lt hsz1)
            grind
          omega
        have hsum_lt := intFinSum_lt_of_le_exists_lt K hle_pt ⟨c1, hc1, hstrict_c1⟩
        rw [intFinSum_mul_left, hsum0, intFinSum_zero] at hsum_lt
        omega

/-- **MAIN OP-12 THEOREM 3 (EXACT `L^2`-TO-WEIGHTED QUADRATIC-FACTOR INCREMENT BRIDGE)**:
    If `∑_{c < K} Δ_c^2 >= E` and `∀ c < K, |Δ_c| <= M_max` (`0 < M_max`), then there EXISTS
    a nonempty quadratic-factor cell `c* < K` achieving:
      `2 * |B| * M_max * (|B| * inter c* - |A| * sz c*) >= E * sz c*`. -/
theorem gt17_l2_discrepancy_to_weighted_increment (K : Nat) (sz inter : Nat → Int) (E M_max : Int)
    (hsz_nn : ∀ c, c < K → 0 <= sz c)
    (hinter_le : ∀ c, c < K → 0 <= inter c ∧ inter c <= sz c)
    (hB_pos : 0 < intFinSum sz K) (hM_pos : 0 < M_max)
    (hmax : ∀ c, c < K → intAbs (intFinSum sz K * inter c - intFinSum inter K * sz c) <= M_max)
    (hL2 : E <= intFinSum (fun c => (intFinSum sz K * inter c - intFinSum inter K * sz c) *
                                    (intFinSum sz K * inter c - intFinSum inter K * sz c)) K) :
    ∃ c0, c0 < K ∧ 0 < sz c0 ∧
      E * sz c0 <= 2 * intFinSum sz K * M_max * (intFinSum sz K * inter c0 - intFinSum inter K * sz c0) := by
  let B := intFinSum sz K
  let A := intFinSum inter K
  let Δ : Nat → Int := fun c => B * inter c - A * sz c
  let D := intFinSum (fun c => intAbs (Δ c)) K
  have hE_le_MD : E <= M_max * D := by
    have hpt : ∀ c, c < K → Δ c * Δ c <= M_max * intAbs (Δ c) := by
      intro c hc
      have habs_sq : Δ c * Δ c = intAbs (Δ c) * intAbs (Δ c) := by
        unfold intAbs
        split <;> grind
      have habs_nn : 0 <= intAbs (Δ c) := by
        unfold intAbs
        split <;> omega
      rw [habs_sq]
      exact Int.mul_le_mul_of_nonneg_right (hmax c hc) habs_nn
    have hs := intFinSum_mono K hpt
    rw [intFinSum_mul_left] at hs
    exact Int.le_trans hL2 hs
  match gt17_quad_factor_weighted_increment K sz inter D hsz_nn hinter_le hB_pos (Int.le_refl D) with
  | ⟨c0, hc0, hsz0, hinc⟩ =>
    refine ⟨c0, hc0, hsz0, ?_⟩
    have hm1 := Int.mul_le_mul_of_nonneg_right hE_le_MD (Int.le_of_lt hsz0)
    have hm2 := Int.mul_le_mul_of_nonneg_left hinc (Int.le_of_lt hM_pos)
    have hr1 : M_max * D * sz c0 = M_max * (D * sz c0) := by grind
    have hr2 : M_max * (2 * B * Δ c0) = 2 * B * M_max * Δ c0 := by grind
    rw [hr1] at hm1
    rw [hr2] at hm2
    exact Int.le_trans hm1 hm2

/-! ### Part 4: Nontrivial Nonvacuity Witnesses -/

/-- Nontrivial witness for `gt17_bilinear_bohr_step_closure` and `gt17_bilinear_4ap_interior_counting`:
    on `Z/53Z` with `d1 = d2 = 1`, `a = M = L = 1`, `(r1, r2) = (1, 2)`, `(del1, del2, eta2) = (1, 1, 3)`,
    `(rho1, rho2) = (4, 20)`, the outer atom is a proper subset of `Z/53Z` (excluding `x = 10`)
    and contains the nontrivial 4-AP `(1, 2, 3, 4)` generated by `(x, h) = (1, 1)`. -/
theorem nonvacuity_gt17_bilinear_4ap_interior_counting :
    ∃ (N d1 d2 : Nat) (a M L : Nat → Nat) (r1 r2 rho1 rho2 del1 del2 eta2 x h : Nat),
      0 < N ∧ r1 + 3 * del1 <= rho1 ∧ r2 + 3 * eta2 + 9 * del2 <= rho2 ∧
      x < N ∧ 0 < h ∧ h < N ∧
      quadFactorAtom N d1 d2 a M L r1 r2 x = true ∧
      bilinStepSet N d1 d2 a M L x del1 del2 eta2 h = true ∧
      quadFactorAtom N d1 d2 a M L rho1 rho2 10 = false := by
  refine ⟨53, 1, 1, (fun _ => 1), (fun _ => 1), (fun _ => 1), 1, 2, 4, 20, 1, 1, 3, 1, 1, ?_⟩
  decide

/-- Nontrivial witness for `gt17_quad_factor_weighted_increment` with `D = 8 > 0`, `K = 2`,
    `sz = [2, 2]`, `inter = [2, 0]`, giving strictly positive weighted discrepancy. -/
theorem nonvacuity_gt17_quad_factor_weighted_increment :
    ∃ (K : Nat) (sz inter : Nat → Int) (D : Int),
      0 < D ∧
      (∀ c, c < K → 0 <= sz c) ∧
      (∀ c, c < K → 0 <= inter c ∧ inter c <= sz c) ∧
      0 < intFinSum sz K ∧
      D <= intFinSum (fun c => intAbs (intFinSum sz K * inter c - intFinSum inter K * sz c)) K := by
  refine ⟨2, (fun _ => 2), (fun c => if c = 0 then 2 else 0), 8, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro c _
    dsimp only
    omega
  · intro c _
    dsimp only
    split <;> omega
  · decide
  · decide

/-- Nontrivial witness for `gt17_l2_discrepancy_to_weighted_increment` with `E = 32 > 0`,
    `M_max = 4 > 0`, `K = 2`, `sz = [2, 2]`, `inter = [2, 0]`. -/
theorem nonvacuity_gt17_l2_discrepancy_to_weighted_increment :
    ∃ (K : Nat) (sz inter : Nat → Int) (E M_max : Int),
      0 < E ∧
      (∀ c, c < K → 0 <= sz c) ∧
      (∀ c, c < K → 0 <= inter c ∧ inter c <= sz c) ∧
      0 < intFinSum sz K ∧
      0 < M_max ∧
      (∀ c, c < K → intAbs (intFinSum sz K * inter c - intFinSum inter K * sz c) <= M_max) ∧
      E <= intFinSum (fun c => (intFinSum sz K * inter c - intFinSum inter K * sz c) *
                               (intFinSum sz K * inter c - intFinSum inter K * sz c)) K := by
  refine ⟨2, (fun _ => 2), (fun c => if c = 0 then 2 else 0), 32, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro c _
    dsimp only
    omega
  · intro c _
    dsimp only
    split <;> omega
  · decide
  · omega
  · intro c hc
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · decide

end Erdos142.ZGT17BilinearBohr
