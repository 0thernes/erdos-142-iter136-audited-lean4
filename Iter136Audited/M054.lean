set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M054 — Universal Base-`b` No-Carry Digit-Lift, Rankin `m`-Sphere `(2m+1)`-AP-Freeness, and Behrend Sphere Pigeonhole Bound

- **Original atlas filename:** `Rankin_HigherK_LowerCore.lean`
- **Namespace:** `Erdos142.RankinHigherKLower`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic/API mismatches (`natFinSum_swap` base case, one-line
`by omega; ...` tactic scoping, `Nat.pow_succ` multiplication order in
`Nat.div_lt_iff_lt_mul`, `ite` decidable-instance rewriting in `baseLiftMem_card`,
`Int.le_total 1 x` edge case at `x = 1` in `int_sq_pos_of_ne_zero`, `List.filter`
simplification and `match hL :` substitution in `list_pigeonhole_3hit`, and
right-scalar factoring in `rankin_m_sphere_union_kAP_free`). No mathematical defects
were found in any of the 29 original theorem statements. All 29 original theorems are
proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core,
accompanied by `intFinSum_mul_right` (right-scalar distributivity helper) and
`sharpness_rankin_m_sphere_2m_ap` (universal sharpness check showing that `m`
Euclidean spheres in `Z^1` can contain a nontrivial `2*m`-AP for every `m : Nat`).

**Exact formal boundary:** This module machine-checks four classical discrete
lower-bound ingredients:
1. Universal base-`b` no-carry `k`-AP-free digit-lift (`base_b_nocarry_kAP_free_lift`)
   and exact cardinality (`baseLiftMem_card`) for all `k >= 3` whenever `2 * M < b`;
2. Strict parabola 2-hit bound (`strict_parabola_at_most_2_hits`), pure-list 3-hit
   pigeonhole (`list_pigeonhole_3hit`), and `(2*m + 1)`-AP-freeness of any union of
   `<= m` Euclidean spheres in `Z^d` (`rankin_m_sphere_union_kAP_free`, with `m = 1`
   Behrend sphere corollary `behrend_sphere_3ap_free` and universal `2*m`-AP sharpness
   `sharpness_rankin_m_sphere_2m_ap`);
3. Exact Behrend sphere pigeonhole counting bound (`behrend_sphere_pigeonhole_lb`)
   `(M + 1)^d <= (d * M^2 + 1) * sphereCard d M R` for some `R <= d * M^2`; and
4. Explicit Cantor/base-5 digit-lift lower-bound families (`b05_explicit_cantor_3ap_free`
   giving size `2^m` in `[0, 3^m)` and `b05_explicit_base5_4ap_free` giving size `3^m`
   in `[0, 5^m)`).
It does not formalize the base-`(2*M + 1)` embedding of the Behrend box sphere into
`[0, N)`, the recursive Rankin nested-sphere construction, or asymptotic `r_k(N)`
estimates.
-/

namespace Erdos142.RankinHigherKLower

/-! ### Part 1: Universal Base-`b` No-Carry `k`-AP-Free Digit-Lift Theorem (`∀ k >= 3`) -/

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

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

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

/-- Exact Pigeonhole Maximum Principle on `Nat`: `∀ M > 0, ∃ R < M, ∑_{i < M} f i <= M * f R`! -/
theorem natFinSum_exists_ge_avg (f : Nat → Nat) :
    ∀ M, 0 < M → ∃ R, R < M ∧ natFinSum f M <= M * f R
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, by omega, by simp [natFinSum]⟩
  | k + 2, _ => by
    match natFinSum_exists_ge_avg f (k + 1) (by omega) with
    | ⟨R0, hR0, hle0⟩ =>
      by_cases hcmp : f R0 <= f (k + 1)
      · refine ⟨k + 1, by omega, ?_⟩
        have h1 := Nat.mul_le_mul_left (k + 1) hcmp
        have h2 : natFinSum f (k + 1) <= (k + 1) * f (k + 1) := Nat.le_trans hle0 h1
        change natFinSum f (k + 1) + f (k + 1) <= (k + 1 + 1) * f (k + 1)
        rw [Nat.succ_mul]
        omega
      · refine ⟨R0, by omega, ?_⟩
        change natFinSum f (k + 1) + f (k + 1) <= (k + 1 + 1) * f R0
        rw [Nat.succ_mul]
        omega

def baseLiftMem (b : Nat) (D : Nat → Bool) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | m + 1, x => D (x % b) && baseLiftMem b D m (x / b)

def getDig (b x i : Nat) : Nat := (x / b ^ i) % b

theorem baseLiftMem_iff (b : Nat) (hb : 0 < b) (D : Nat → Bool) :
    ∀ m x, baseLiftMem b D m x = true ↔ x < b ^ m ∧ ∀ i, i < m → D (getDig b x i) = true
  | 0, x => by
    simp only [baseLiftMem, Nat.pow_zero, decide_eq_true_eq]
    constructor
    · intro h0
      subst h0
      exact ⟨by omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro ⟨hlt, _⟩
      omega
  | m + 1, x => by
    simp only [baseLiftMem, Bool.and_eq_true]
    rw [baseLiftMem_iff b hb D m (x / b)]
    have hsh : ∀ i, getDig b x (i + 1) = getDig b (x / b) i := fun i => by
      unfold getDig
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hdiv_lt : x / b < b ^ m ↔ x < b ^ (m + 1) := by
      rw [Nat.pow_succ]
      exact Nat.div_lt_iff_lt_mul hb
    constructor
    · intro ⟨h0, hlt, hall⟩
      refine ⟨hdiv_lt.mp hlt, fun i hi => ?_⟩
      cases i with
      | zero =>
        unfold getDig
        simp only [Nat.pow_zero, Nat.div_one]
        exact h0
      | succ r =>
        rw [hsh r]
        exact hall r (by omega)
    · intro ⟨hlt, hall⟩
      refine ⟨?_, hdiv_lt.mpr hlt, fun i hi => ?_⟩
      · have h0 := hall 0 (Nat.zero_lt_succ m)
        unfold getDig at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        exact h0
      · rw [← hsh i]
        exact hall (i + 1) (by omega)

/-- Exact Cardinality of the `m`-Digit Base-`b` Lift: `|A_m(D)| = |D|^m`! -/
theorem baseLiftMem_card (b : Nat) (hb : 0 < b) (D : Nat → Bool) :
    ∀ m, natFinSum (fun x => if baseLiftMem b D m x then 1 else 0) (b ^ m) =
         (natFinSum (fun r => if D r then 1 else 0) b) ^ m
  | 0 => by simp [natFinSum, baseLiftMem]
  | m + 1 => by
    have ih := baseLiftMem_card b hb D m
    rw [Nat.pow_succ, Nat.mul_comm (b ^ m) b, natFinSum_base_split b hb]
    have h1 : ∀ r, r < b →
        natFinSum (fun q => if baseLiftMem b D (m + 1) (r + b * q) then 1 else 0) (b ^ m) =
        (if D r then 1 else 0) * natFinSum (fun q => if baseLiftMem b D m q then 1 else 0) (b ^ m) := by
      intro r hr
      have hcon : ∀ q, q < b ^ m → (if baseLiftMem b D (m + 1) (r + b * q) then 1 else 0) =
                                   (if D r then 1 else 0) * (if baseLiftMem b D m q then 1 else 0) := by
        intro q _
        have hm : (r + b * q) % b = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + b * q) / b = q := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
        simp only [baseLiftMem, hm, hd]
        cases D r <;> cases baseLiftMem b D m q <;> rfl
      rw [natFinSum_congr (b ^ m) hcon, natFinSum_mul_left]
    rw [natFinSum_congr b h1, natFinSum_mul_right, ih, Nat.pow_succ, Nat.mul_comm]

/-- Zero-Carry Midpoint Linearity Lemma (`2 * M < b`). -/
theorem base_b_nocarry_mid_eq (b M : Nat) (h2M : 2 * M < b) :
    ∀ m u v w,
      (∀ i, i < m → getDig b u i <= M ∧ getDig b v i <= M ∧ getDig b w i <= M) →
      u < b ^ m → v < b ^ m → w < b ^ m → u + w = 2 * v →
      ∀ i, i < m → getDig b u i + getDig b w i = 2 * getDig b v i
  | 0, _, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, u, v, w, hbd, hu, hv, hw, heq, i, hi => by
    have hb : 0 < b := by omega
    have h0 := hbd 0 (Nat.zero_lt_succ m)
    unfold getDig at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hmod_eq : u % b + w % b = 2 * (v % b) := by
      have h1 : (u + w) % b = (2 * v) % b := congrArg (· % b) heq
      rw [Nat.add_mod, Nat.mul_mod] at h1
      have hlt1 : u % b + w % b < b := by omega
      have hlt2 : 2 * (v % b) < b := by omega
      rw [Nat.mod_eq_of_lt hlt1] at h1
      by_cases hM0 : M = 0
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 < b), Nat.mod_eq_of_lt hlt2] at h1
        exact h1
    have hdiv_eq : u / b + w / b = 2 * (v / b) := by
      have du := Nat.div_add_mod u b
      have dv := Nat.div_add_mod v b
      have dw := Nat.div_add_mod w b
      have hmul : b * (u / b + w / b) = b * (2 * (v / b)) := by grind
      exact Nat.eq_of_mul_eq_mul_left hb hmul
    cases i with
    | zero =>
      unfold getDig
      simp only [Nat.pow_zero, Nat.div_one]
      exact hmod_eq
    | succ r =>
      have hsh : ∀ z j, getDig b z (j + 1) = getDig b (z / b) j := fun z j => by
        unfold getDig
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hsh u r, hsh v r, hsh w r]
      have hdiv_lt : ∀ z, z < b ^ (m + 1) → z / b < b ^ m := fun z hz => by
        rw [Nat.pow_succ] at hz
        exact (Nat.div_lt_iff_lt_mul hb).mpr hz
      exact base_b_nocarry_mid_eq b M h2M m (u / b) (v / b) (w / b)
        (fun j hj => by
          rw [← hsh u j, ← hsh v j, ← hsh w j]
          exact hbd (j + 1) (by omega))
        (hdiv_lt u hu) (hdiv_lt v hv) (hdiv_lt w hw) hdiv_eq r (by omega)

def IsKAPFreeNat (k : Nat) (S : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → (∀ j, j < k → S (x + j * d) = true) → False

/-- **MAIN B06 THEOREM 1 (UNIVERSAL BASE-`b` NO-CARRY `k`-AP-FREE DIGIT-LIFT FOR ALL `k >= 3`)**: -/
theorem base_b_nocarry_kAP_free_lift (k b M m : Nat) (hk : 3 <= k) (h2M : 2 * M < b)
    (D : Nat → Bool) (hD_bd : ∀ r, D r = true → r <= M) (hD_free : IsKAPFreeNat k D) :
    IsKAPFreeNat k (baseLiftMem b D m) := by
  have hb : 0 < b := by omega
  intro x d hd hall
  have hmem : ∀ j, j < k → x + j * d < b ^ m ∧ ∀ i, i < m → D (getDig b (x + j * d) i) = true :=
    fun j hj => (baseLiftMem_iff b hb D m (x + j * d)).mp (hall j hj)
  have hdiff_dig : ∃ i0, i0 < m ∧ getDig b x i0 ≠ getDig b (x + d) i0 := by
    by_cases hex : ∃ i0, i0 < m ∧ getDig b x i0 ≠ getDig b (x + d) i0
    · exact hex
    · exfalso
      have heq_all : ∀ i, i < m → getDig b x i = getDig b (x + d) i := fun i hi =>
        if he : getDig b x i = getDig b (x + d) i then he else absurd ⟨i, hi, he⟩ hex
      have hext : ∀ q a c, a < b ^ q → c < b ^ q → (∀ i, i < q → getDig b a i = getDig b c i) → a = c := by
        intro q
        induction q with
        | zero =>
          intro a c ha hc _
          simp at ha hc
          omega
        | succ r ihr =>
          intro a c ha hc hdig
          have h0 := hdig 0 (Nat.zero_lt_succ r)
          unfold getDig at h0
          simp only [Nat.pow_zero, Nat.div_one] at h0
          have hsh : ∀ z j, getDig b z (j + 1) = getDig b (z / b) j := fun z j => by
            unfold getDig
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hlt_d : ∀ z, z < b ^ (r + 1) → z / b < b ^ r := fun z hz => by
            rw [Nat.pow_succ] at hz
            exact (Nat.div_lt_iff_lt_mul hb).mpr hz
          have hdiv := ihr (a / b) (c / b) (hlt_d a ha) (hlt_d c hc)
            (fun j hj => by
              rw [← hsh a j, ← hsh c j]
              exact hdig (j + 1) (by omega))
          have da := Nat.div_add_mod a b
          have dc := Nat.div_add_mod c b
          rw [hdiv, h0] at da
          omega
      have hx0 := (hmem 0 (by omega)).1
      simp only [Nat.zero_mul, Nat.add_zero] at hx0
      have hx1 := (hmem 1 (by omega)).1
      simp only [Nat.one_mul] at hx1
      have hxeq := hext m x (x + d) hx0 hx1 heq_all
      omega
  match hdiff_dig with
  | ⟨i0, hi0, hne⟩ =>
    let g : Nat → Nat := fun j => getDig b (x + j * d) i0
    have hmid : ∀ j, j + 2 < k → g j + g (j + 2) = 2 * g (j + 1) := by
      intro j hj
      have hm0 := hmem j (by omega)
      have hm1 := hmem (j + 1) (by omega)
      have hm2 := hmem (j + 2) (by omega)
      exact base_b_nocarry_mid_eq b M h2M m (x + j * d) (x + (j + 1) * d) (x + (j + 2) * d)
        (fun i hi => ⟨hD_bd _ (hm0.2 i hi), hD_bd _ (hm1.2 i hi), hD_bd _ (hm2.2 i hi)⟩)
        hm0.1 hm1.1 hm2.1 (by grind) i0 hi0
    have hg0 : g 0 = getDig b x i0 := by unfold g; simp
    have hg1 : g 1 = getDig b (x + d) i0 := by unfold g; simp
    have hD_g : ∀ j, j < k → D (g j) = true := fun j hj => (hmem j hj).2 i0 hi0
    by_cases hlt : g 0 < g 1
    · let step := g 1 - g 0
      have hdiff_const : ∀ t, t + 1 < k → g (t + 1) = g t + step := by
        intro t
        induction t with
        | zero =>
          intro _
          change g 1 = g 0 + (g 1 - g 0)
          omega
        | succ u ihu =>
          intro hu
          have h1 := ihu (by omega)
          have h2 := hmid u (by omega)
          change g (u + 2) = g (u + 1) + step
          omega
      have hlin : ∀ j, j < k → g j = g 0 + j * step := by
        intro j
        induction j with
        | zero =>
          intro _
          simp
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := hdiff_const r (by omega)
          rw [h2, h1]
          grind
      exact hD_free (g 0) step (by omega) (fun j hj => by rw [← hlin j hj]; exact hD_g j hj)
    · have hgt : g 1 < g 0 := by omega
      let step := g 0 - g 1
      have hdiff_const : ∀ t, t + 1 < k → g t = g (t + 1) + step := by
        intro t
        induction t with
        | zero =>
          intro _
          change g 0 = g 1 + (g 0 - g 1)
          omega
        | succ u ihu =>
          intro hu
          have h1 := ihu (by omega)
          have h2 := hmid u (by omega)
          change g (u + 1) = g (u + 2) + step
          omega
      have hrev : ∀ j, j < k → g (k - 1 - j) = g (k - 1) + j * step := by
        intro j
        induction j with
        | zero =>
          intro _
          simp
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have hstep := hdiff_const (k - 1 - (r + 1)) (by omega)
          have hidx : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
          rw [hidx] at hstep
          rw [hstep, h1]
          grind
      exact hD_free (g (k - 1)) step (by omega)
        (fun j hj => by rw [← hrev j hj]; exact hD_g (k - 1 - j) (by omega))

/-! ### Part 2: Universal Rankin `m`-Sphere `(2*m + 1)`-AP-Free Theorem (`∀ m >= 1, ∀ d >= 1`) -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  match Int.le_total 0 x with
  | Or.inl h =>
    have h1 : 1 <= x := by omega
    have hmul := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  | Or.inr h =>
    have hn : 1 <= -x := by omega
    have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
    have hre : (-x) * (-x) = x * x := by grind
    omega

def normSqZ (d : Nat) (v : Nat → Int) : Int := intFinSum (fun i => v i * v i) d

theorem normSqZ_pos_of_nonzero (d : Nat) (h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0) :
    0 < normSqZ d h := by
  unfold normSqZ
  induction d with
  | zero => omega
  | succ q ih =>
    simp only [intFinSum]
    by_cases heq : i0 = q
    · subst heq
      have hnn : 0 <= intFinSum (fun i => h i * h i) i0 := by
        clear hnz hi0 ih
        induction i0 with
        | zero => simp [intFinSum]
        | succ r ihr =>
          simp only [intFinSum]
          have hsq := int_sq_nonneg (h r)
          omega
      have hpos := int_sq_pos_of_ne_zero hnz
      omega
    · have hih := ih (by omega)
      have hsq := int_sq_nonneg (h q)
      omega

/-- **STRICT PARABOLA 2-HIT LEMMA (PURE-INT PROOF)**: -/
theorem strict_parabola_at_most_2_hits (c b s j1 j2 j3 : Int) (hs : 0 < s)
    (h12 : j1 < j2) (h23 : j2 < j3)
    (heq1 : c + b * j1 + s * (j1 * j1) = c + b * j2 + s * (j2 * j2))
    (heq2 : c + b * j2 + s * (j2 * j2) = c + b * j3 + s * (j3 * j3)) : False := by
  have hd1 : (j2 - j1) * (b + s * (j1 + j2)) = 0 := by grind
  have hd2 : (j3 - j2) * (b + s * (j2 + j3)) = 0 := by grind
  have hlin1 : b + s * (j1 + j2) = 0 := by
    by_cases h0 : b + s * (j1 + j2) = 0
    · exact h0
    · exfalso
      match Int.lt_or_gt_of_ne h0 with
      | Or.inl hneg =>
        have hlt := Int.mul_neg_of_pos_of_neg (by omega : 0 < j2 - j1) hneg
        omega
      | Or.inr hpos =>
        have hgt := Int.mul_pos (by omega : 0 < j2 - j1) hpos
        omega
  have hlin2 : b + s * (j2 + j3) = 0 := by
    by_cases h0 : b + s * (j2 + j3) = 0
    · exact h0
    · exfalso
      match Int.lt_or_gt_of_ne h0 with
      | Or.inl hneg =>
        have hlt := Int.mul_neg_of_pos_of_neg (by omega : 0 < j3 - j2) hneg
        omega
      | Or.inr hpos =>
        have hgt := Int.mul_pos (by omega : 0 < j3 - j2) hpos
        omega
  have hsub : s * (j3 - j1) = 0 := by grind
  have hpos := Int.mul_pos hs (by omega : 0 < j3 - j1)
  omega

/-- Pure-List Pigeonhole 3-Hit Lemma (with `L.Nodup`):
    mapping `>= 2 * |S| + 1` distinct indices into `S` hits some value `r ∈ S` at 3 distinct indices! -/
theorem list_pigeonhole_3hit (f : Nat → Int) :
    ∀ (S : List Int) (L : List Nat),
      L.Nodup → (∀ j ∈ L, f j ∈ S) → 2 * S.length + 1 <= L.length →
      ∃ j1 j2 j3, j1 ∈ L ∧ j2 ∈ L ∧ j3 ∈ L ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 ∧ f j1 = f j2 ∧ f j2 = f j3 := by
  intro S
  induction S with
  | nil =>
    intro L _ hmem hlen
    cases L with
    | nil => simp at hlen
    | cons x xs =>
      have hx := hmem x (List.mem_cons_self ..)
      simp at hx
  | cons r rs ih =>
    intro L hnd hmem hlen
    let Lhit  := L.filter (fun j => decide (f j = r))
    let Lrest := L.filter (fun j => decide (f j ≠ r))
    have hpart : Lhit.length + Lrest.length = L.length := by
      clear hnd hmem hlen ih
      induction L with
      | nil => simp [Lhit, Lrest]
      | cons hd tl iht =>
        dsimp only [Lhit, Lrest] at iht ⊢
        rw [List.filter_cons, List.filter_cons]
        by_cases heq : f hd = r
        · have ht : decide (f hd = r) = true := decide_eq_true heq
          have hf : decide (f hd ≠ r) = false := decide_eq_false (fun h => h heq)
          rw [ht, hf]
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
          omega
        · have hf : decide (f hd = r) = false := decide_eq_false heq
          have ht : decide (f hd ≠ r) = true := decide_eq_true heq
          rw [hf, ht]
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
          omega
    by_cases h3 : 3 <= Lhit.length
    · have hnd_hit : Lhit.Nodup := hnd.filter _
      match hL : Lhit with
      | a :: b :: c :: _ =>
        have hnd1 := List.nodup_cons.mp hnd_hit
        have hnd2 := List.nodup_cons.mp hnd1.2
        have hmem_a : a ∈ Lhit := by rw [hL]; exact List.mem_cons_self ..
        have hmem_b : b ∈ Lhit := by rw [hL]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
        have hmem_c : c ∈ Lhit := by rw [hL]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..))
        have pa := List.mem_filter.mp hmem_a
        have pb := List.mem_filter.mp hmem_b
        have pc := List.mem_filter.mp hmem_c
        have hab : a ≠ b := fun h => hnd1.1 (h ▸ List.mem_cons_self ..)
        have hac : a ≠ c := fun h => hnd1.1 (h ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
        have hbc : b ≠ c := fun h => hnd2.1 (h ▸ List.mem_cons_self ..)
        have hfa : f a = r := of_decide_eq_true pa.2
        have hfb : f b = r := of_decide_eq_true pb.2
        have hfc : f c = r := of_decide_eq_true pc.2
        exact ⟨a, b, c, pa.1, pb.1, pc.1, hab, hac, hbc, by rw [hfa, hfb], by rw [hfb, hfc]⟩
      | [] => simp at h3
      | [_] => simp at h3
      | [_, _] => simp at h3
    · have hrest_len : 2 * rs.length + 1 <= Lrest.length := by
        simp only [List.length_cons] at hlen
        omega
      have hrest_mem : ∀ j ∈ Lrest, f j ∈ rs := by
        intro j hj
        have hp := List.mem_filter.mp hj
        have hne : f j ≠ r := of_decide_eq_true hp.2
        match List.mem_cons.mp (hmem j hp.1) with
        | Or.inl heq => exact absurd heq hne
        | Or.inr hin => exact hin
      match ih Lrest (hnd.filter _) hrest_mem hrest_len with
      | ⟨j1, j2, j3, m1, m2, m3, n12, n13, n23, e1, e2⟩ =>
        exact ⟨j1, j2, j3, (List.mem_filter.mp m1).1, (List.mem_filter.mp m2).1,
          (List.mem_filter.mp m3).1, n12, n13, n23, e1, e2⟩

/-- **MAIN B06 THEOREM 2 (UNIVERSAL RANKIN `m`-SPHERE `(2*m + 1)`-AP-FREE THEOREM FOR ALL `m >= 1, d >= 1`)**:
    For EVERY `m >= 1`, EVERY dimension `d >= 1`, and EVERY list `S : List Int` of length `<= m`,
    the union of `m` Euclidean spheres `{v ∈ Z^d : ||v||_2^2 ∈ S}` contains ZERO nontrivial `(2*m + 1)`-APs! -/
theorem rankin_m_sphere_union_kAP_free (d m : Nat) (S : List Int) (hS : S.length <= m)
    (x h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0)
    (hall : ∀ j : Nat, j < 2 * m + 1 → normSqZ d (fun i => x i + (j : Int) * h i) ∈ S) : False := by
  let q : Nat → Int := fun j => normSqZ d (fun i => x i + (j : Int) * h i)
  have hquad : ∀ j : Nat, q j = normSqZ d x + (2 * intFinSum (fun i => x i * h i) d) * (j : Int) +
      normSqZ d h * ((j : Int) * (j : Int)) := by
    intro j
    unfold q normSqZ
    rw [← intFinSum_mul_left, ← intFinSum_mul_right, ← intFinSum_mul_right, ← intFinSum_add, ← intFinSum_add]
    apply intFinSum_congr d
    intro i _
    grind
  have hmem : ∀ j ∈ List.range (2 * m + 1), q j ∈ S := fun j hj => hall j (List.mem_range.mp hj)
  have hlen : 2 * S.length + 1 <= (List.range (2 * m + 1)).length := by
    simp
    omega
  match list_pigeonhole_3hit q S (List.range (2 * m + 1)) List.nodup_range hmem hlen with
  | ⟨a, b, c, _, _, _, nab, nac, nbc, e1, e2⟩ =>
    have hs := normSqZ_pos_of_nonzero d h i0 hi0 hnz
    have hcontra : ∀ u v w : Nat, u < v → v < w → q u = q v → q v = q w → False := by
      intro u v w huv hvw eq1 eq2
      rw [hquad u, hquad v] at eq1
      rw [hquad v, hquad w] at eq2
      exact strict_parabola_at_most_2_hits (normSqZ d x) (2 * intFinSum (fun i => x i * h i) d)
        (normSqZ d h) (u : Int) (v : Int) (w : Int) hs (by omega) (by omega) eq1 eq2
    by_cases hab : a < b
    · by_cases hbc : b < c
      · exact hcontra a b c hab hbc e1 e2
      · by_cases hac : a < c
        · exact hcontra a c b hac (by omega) (by rw [e1, e2]) e2.symm
        · exact hcontra c a b (by omega) hab (by rw [← e2, ← e1]) e1
    · by_cases hac : a < c
      · exact hcontra b a c (by omega) hac e1.symm (by rw [e1, e2])
      · by_cases hbc : b < c
        · exact hcontra b c a hbc (by omega) e2 (by rw [← e2, ← e1])
        · exact hcontra c b a (by omega) (by omega) e2.symm e1.symm

/-- Special case `m = 1`: Every Euclidean sphere `{v ∈ Z^d : ||v||_2^2 = R}` is 3-AP-free! -/
theorem behrend_sphere_3ap_free (d : Nat) (R : Int) (x h : Nat → Int) (i0 : Nat) (hi0 : i0 < d) (hnz : h i0 ≠ 0)
    (h0 : normSqZ d (fun i => x i + (0 : Int) * h i) = R)
    (h1 : normSqZ d (fun i => x i + (1 : Int) * h i) = R)
    (h2 : normSqZ d (fun i => x i + (2 : Int) * h i) = R) : False := by
  apply rankin_m_sphere_union_kAP_free d 1 [R] (by simp) x h i0 hi0 hnz
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  match hcases with
  | Or.inl h =>
    subst h
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    exact List.mem_singleton.mpr h0
  | Or.inr (Or.inl h) =>
    subst h
    rw [show ((1 : Nat) : Int) = 1 from rfl]
    exact List.mem_singleton.mpr h1
  | Or.inr (Or.inr h) =>
    subst h
    rw [show ((2 : Nat) : Int) = 2 from rfl]
    exact List.mem_singleton.mpr h2

/-- Universal sharpness check: for every `m : Nat`, `m` spheres in `Z^1` can contain a
    nontrivial `(2 * m)`-AP (`-(2m-1), -(2m-3), ..., 2m-1`), so `2 * m + 1` in
    `rankin_m_sphere_union_kAP_free` cannot be reduced to `2 * m`. -/
theorem sharpness_rankin_m_sphere_2m_ap (m : Nat) :
    ∃ (S : List Int) (x h : Nat → Int),
      S.length = m ∧ h 0 ≠ 0 ∧
      ∀ j : Nat, j < 2 * m → normSqZ 1 (fun i => x i + (j : Int) * h i) ∈ S := by
  let S : List Int := (List.range m).map (fun t : Nat => (2 * (t : Int) + 1) * (2 * (t : Int) + 1))
  let x : Nat → Int := fun _ => 1 - 2 * (m : Int)
  let h : Nat → Int := fun _ => 2
  refine ⟨S, x, h, by simp [S], by dsimp [h]; omega, ?_⟩
  intro j hj
  have hnorm : normSqZ 1 (fun i => x i + (j : Int) * h i) =
      (1 - 2 * (m : Int) + (j : Int) * 2) * (1 - 2 * (m : Int) + (j : Int) * 2) := by
    simp [normSqZ, intFinSum, x, h]
  rw [hnorm]
  by_cases hlt : j < m
  · refine List.mem_map.mpr ⟨m - 1 - j, List.mem_range.mpr (by omega), ?_⟩
    have hcast : ((m - 1 - j : Nat) : Int) = (m : Int) - 1 - (j : Int) := by omega
    rw [hcast]
    grind
  · refine List.mem_map.mpr ⟨j - m, List.mem_range.mpr (by omega), ?_⟩
    have hcast : ((j - m : Nat) : Int) = (j : Int) - (m : Int) := by omega
    rw [hcast]
    grind

/-! ### Part 3: Exact Behrend Sphere Pigeonhole Density Lower Bound & Explicit `B05` Effective Families -/

/-- Base-`(M + 1)` encoding of `{0..M}^d`: squared Euclidean norm `boxNormSq d M v <= d * M^2`. -/
def boxNormSq (M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, v => (v % (M + 1)) * (v % (M + 1)) + boxNormSq M d (v / (M + 1))

theorem boxNormSq_le (M : Nat) : ∀ d v, boxNormSq M d v <= d * (M * M)
  | 0, _ => by simp [boxNormSq]
  | d + 1, v => by
    simp only [boxNormSq]
    have hm : v % (M + 1) <= M := by
      have hlt := Nat.mod_lt v (by omega : 0 < M + 1)
      omega
    have hsq : (v % (M + 1)) * (v % (M + 1)) <= M * M := Nat.mul_le_mul hm hm
    have ih := boxNormSq_le M d (v / (M + 1))
    rw [Nat.add_mul, Nat.one_mul]
    omega

def sphereCard (d M R : Nat) : Nat :=
  natFinSum (fun v => if boxNormSq M d v = R then 1 else 0) ((M + 1) ^ d)

/-- **MAIN B06 THEOREM 3 (EXACT BEHREND SPHERE PIGEONHOLE LOWER BOUND)**:
    For EVERY `d, M : Nat`, there exists a radius `R <= d * M^2` whose sphere in `{0..M}^d`
    satisfies `(M + 1)^d <= (d * M^2 + 1) * sphereCard d M R`! -/
theorem behrend_sphere_pigeonhole_lb (d M : Nat) :
    ∃ R, R <= d * (M * M) ∧ (M + 1) ^ d <= (d * (M * M) + 1) * sphereCard d M R := by
  have hsum : natFinSum (sphereCard d M) (d * (M * M) + 1) = (M + 1) ^ d := by
    unfold sphereCard
    rw [natFinSum_swap]
    have hv : ∀ v, v < (M + 1) ^ d →
        natFinSum (fun R => if boxNormSq M d v = R then 1 else 0) (d * (M * M) + 1) = 1 := by
      intro v _
      have hle : boxNormSq M d v < d * (M * M) + 1 := Nat.lt_succ_of_le (boxNormSq_le M d v)
      have hc : ∀ R, R < d * (M * M) + 1 →
          (if boxNormSq M d v = R then 1 else 0) = if R = boxNormSq M d v then 1 else 0 := by
        intro R _
        by_cases heq : R = boxNormSq M d v
        · subst heq; simp
        · have hne : boxNormSq M d v ≠ R := fun h => heq h.symm
          simp [heq, hne]
      rw [natFinSum_congr (d * (M * M) + 1) hc,
          natFinSum_indicator (fun _ => 1) (boxNormSq M d v) (d * (M * M) + 1) hle]
    rw [natFinSum_congr ((M + 1) ^ d) hv, natFinSum_const, Nat.mul_one]
  match natFinSum_exists_ge_avg (sphereCard d M) (d * (M * M) + 1) (Nat.zero_lt_succ _) with
  | ⟨R, hR, hle⟩ =>
    rw [hsum] at hle
    exact ⟨R, by omega, hle⟩

/-! ### Part 4: Concrete Explicit `B05` Lower-Bound Families (`r_3(3^m) >= 2^m`, `r_4(5^m) >= 3^m`) -/

def cantorD : Nat → Bool := fun r => decide (r = 0 ∨ r = 1)
def base5D4 : Nat → Bool := fun r => decide (r = 0 ∨ r = 1 ∨ r = 2)

theorem b05_explicit_cantor_3ap_free (m : Nat) :
    natFinSum (fun x => if baseLiftMem 3 cantorD m x then 1 else 0) (3 ^ m) = 2 ^ m ∧
    IsKAPFreeNat 3 (baseLiftMem 3 cantorD m) := by
  constructor
  · rw [baseLiftMem_card 3 (by omega) cantorD m]
    congr 1
  · apply base_b_nocarry_kAP_free_lift 3 3 1 m (by omega) (by omega) cantorD
    · intro r hr
      unfold cantorD at hr
      simp only [decide_eq_true_eq] at hr
      omega
    · intro x d hd hall
      have h0 := hall 0 (by omega)
      have h1 := hall 1 (by omega)
      have h2 := hall 2 (by omega)
      unfold cantorD at h0 h1 h2
      simp only [decide_eq_true_eq] at h0 h1 h2
      omega

theorem b05_explicit_base5_4ap_free (m : Nat) :
    natFinSum (fun x => if baseLiftMem 5 base5D4 m x then 1 else 0) (5 ^ m) = 3 ^ m ∧
    IsKAPFreeNat 4 (baseLiftMem 5 base5D4 m) := by
  constructor
  · rw [baseLiftMem_card 5 (by omega) base5D4 m]
    congr 1
  · apply base_b_nocarry_kAP_free_lift 4 5 2 m (by omega) (by omega) base5D4
    · intro r hr
      unfold base5D4 at hr
      simp only [decide_eq_true_eq] at hr
      omega
    · intro x d hd hall
      have h0 := hall 0 (by omega)
      have h3 := hall 3 (by omega)
      unfold base5D4 at h0 h3
      simp only [decide_eq_true_eq] at h0 h3
      omega

end Erdos142.RankinHigherKLower
