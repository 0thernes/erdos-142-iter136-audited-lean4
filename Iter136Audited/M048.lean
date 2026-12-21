set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M048: 3D Gowers Box Norm (`□^3`) Corner von Neumann & Quantitative Varnavides Supersaturation

- **Original extract:** `Box3_Corners_VarnavidesCore.lean` (Iteration 1–136 corpus, Module 48)
- **Namespace:** `Erdos142.Box3CornersVarnavides`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Honest Scope & Verification Boundary

- **Erdős Problem #142 remains OPEN.** Nothing in this module claims a new asymptotic
  bound on `r_k(N)` or resolves Erdős Problem #142.
- **What IS proved here (machine-checked in standalone zero-Mathlib Lean 4.36.0 Core):**
  1. Finite signed-sum algebra (`intFinSum`), modular shift invariance on `Z / N Z`,
     1D Cauchy–Schwarz (`int_cs_1d`), and inductive Cauchy–Schwarz lifting (`int_cs_lift`).
  2. **3D-Corner Hyperplane Decoupling (`T_corner3_eq_hyperplane`):** exact change of
     variables `s = (x + y + z + d) % M` decoupling the 3D corner count `T_corner3` on
     `(Z / M Z)^3`.
  3. **Sharp Constant-1 3D-Corner `□^3` Generalized von Neumann (`corner3_gvn_box3`):**
     for every `M > 0` and all `f0, f1, f2, f3 : Nat → Nat → Nat → Int` with
     `-1 ≤ f1, f2, f3 ≤ 1` on `{0, ..., M - 1}^3`,
     `(T_corner3 M f0 f1 f2 f3) ^ 8 ≤ (M : Int) ^ 26 * box3 M f0`, together with
     constant-1 sharpness (`corner3_gvn_box3_sharp`).
  4. **Subset Deletion Surplus Lemma (`varnavides_interval_surplus`):** for all `k ≥ 1`
     and `L, r : Nat`, if every subset of `{0, ..., L - 1}` with zero nontrivial increasing
     `k`-APs has cardinality `≤ r`, then every `S` satisfies `|S| ≤ r + #kAP_L(S)`.
  5. **Quantitative Varnavides Supersaturation on `Z / p Z` (`varnavides_supersaturation_prime`):**
     for all `p, k, L, r` with `1 ≤ k`, `L ≤ p`, modular inverses on `{1, ..., p - 1}`,
     and interval `k`-AP-free bound `r`, every `A ⊆ Z / p Z` satisfies
     `(p - 1) * (L * |A| - r * p) ≤ C_AP k L * orderedKAPCountZ p k A`, together with
     a concrete nonvacuity and exact-tightness witness at `(p, k, L, r) = (5, 3, 3, 2)`
     (`nonvacuity_varnavides_supersaturation_prime`).
- **Audit findings:** Zero mathematical defects were found in any of the 25 original
  theorem statements; all 25 original statements are proved verbatim without weakening.
  Repairs were strictly at the proof-script level for Lean 4.36.0 Core compatibility
  (handling the `p = 0` boundary case in `varnavides_supersaturation_prime`, recording
  `step < L` in the extraction step of `varnavides_interval_surplus` for `k = 1`,
  fixing semicolon scoping, `let`/`set` unification, `Nat`-to-`Int` casts, and
  replacing deprecated `Int.ofNat_nonneg` with `Int.natCast_nonneg`).
-/

namespace Erdos142.Box3CornersVarnavides

/-! ### Part 1: Finite Sums, Multi-Dimensional Cauchy-Schwarz & Modular Shift Invariance -/

def indInt (b : Bool) : Int := if b then 1 else 0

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

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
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
    ∀ k, (∀ i, i < k → f i ≤ g i) → intFinSum f k ≤ intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ intFinSum f k := by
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
            = intFinSum (fun _ => (0 : Int)) M :=
                intFinSum_congr M (fun i hi => by
                  have hne : i ≠ M := by omega
                  simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha)
    (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sq_le_one {x : Int} (hlo : -1 ≤ x) (hhi : x ≤ 1) : x * x ≤ 1 := by
  have h1 : 0 ≤ (1 - x) * (1 + x) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) ≤
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 ≤ A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 ≤ B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 ≤ (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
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
      · have hsq : 1 ≤ S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 ≤ S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 ≤ -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 ≤ (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S ≤ A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S ≤ A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_lift (SA_i SB_i SAB_i : Nat → Int) (m : Nat)
    (hdom : ∀ i, i < m → 0 ≤ SA_i i ∧ 0 ≤ SB_i i ∧ SAB_i i * SAB_i i ≤ SA_i i * SB_i i) :
    (intFinSum SAB_i m) * (intFinSum SAB_i m) ≤ (intFinSum SA_i m) * (intFinSum SB_i m) := by
  have hstep : ∀ SA SB SAB sa sb sab : Int,
      0 ≤ SA → 0 ≤ SB → 0 ≤ sa → 0 ≤ sb →
      SAB * SAB ≤ SA * SB → sab * sab ≤ sa * sb →
      (SAB + sab) * (SAB + sab) ≤ (SA + sa) * (SB + sb) := by
    intro SA SB SAB sa sb sab hSA hSB hsa hsb h1 h2
    have hcr : 2 * SAB * sab ≤ SA * sb + sa * SB := by
      have hsum_nn : 0 ≤ SA * sb + sa * SB :=
        Int.add_nonneg (Int.mul_nonneg hSA hsb) (Int.mul_nonneg hsa hSB)
      by_cases hneg : 2 * SAB * sab ≤ 0
      · omega
      · have hsq_le : (2 * SAB * sab) * (2 * SAB * sab) ≤
            (SA * sb + sa * SB) * (SA * sb + sa * SB) := by
          have hprod := Int.mul_le_mul h1 h2 (int_sq_nonneg _) (Int.mul_nonneg hSA hSB)
          have hdiff := int_sq_nonneg (SA * sb - sa * SB)
          have hid :
              (SA * sb + sa * SB) * (SA * sb + sa * SB) -
                (2 * SAB * sab) * (2 * SAB * sab) =
              (SA * sb - sa * SB) * (SA * sb - sa * SB) +
                4 * ((SA * SB) * (sa * sb) - (SAB * SAB) * (sab * sab)) := by
            grind
          omega
        by_cases hgt : SA * sb + sa * SB < 2 * SAB * sab
        · exfalso
          have hlt1 := Int.mul_lt_mul_of_pos_left hgt (by omega : 0 < 2 * SAB * sab)
          have hlt2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) hsum_nn
          omega
        · omega
    have hre : (SA + sa) * (SB + sb) - (SAB + sab) * (SAB + sab) =
               (SA * SB - SAB * SAB) + (sa * sb - sab * sab) +
                 (SA * sb + sa * SB - 2 * SAB * sab) := by
      grind
    omega
  induction m with
  | zero => simp [intFinSum]
  | succ q ihq =>
    simp only [intFinSum]
    have ih := ihq (fun i hi => hdom i (Nat.lt_succ_of_lt hi))
    have hq := hdom q (Nat.lt_succ_self q)
    have hSA := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).1)
    have hSB := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).2.1)
    exact hstep _ _ _ _ _ _ hSA hSB hq.1 hq.2.1 ih hq.2.2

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
  have hsplit : N = a + r := by omega
  have hsplit2 : N = r + a := by omega
  have hL : intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    conv => lhs; arg 2; rw [hsplit]
    exact intFinSum_split (fun x => f ((x + r) % N)) a r
  have hR : intFinSum f N = intFinSum f r + intFinSum (fun x => f (r + x)) a := by
    conv => lhs; arg 2; rw [hsplit2]
    exact intFinSum_split f r a
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [hL, hR, h1, h2, Int.add_comm]

/-! ### Part 2: Exact 3D Gowers Box Norm `□^3` & Sharp Constant-1 3D-Corner Generalized von Neumann -/

def zSub (M a b : Nat) : Nat := (a + (M - b % M)) % M

/-- Exact 3D corner count on `(Z / M Z)^3`:
    `∑_{x, y, z, d < M} f0(x, y, z) f1(x + d, y, z) f2(x, y + d, z) f3(x, y, z + d)`. -/
def T_corner3 (M : Nat) (f0 f1 f2 f3 : Nat → Nat → Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun y => intFinSum (fun z => intFinSum (fun d =>
    f0 x y z * f1 ((x + d) % M) y z * f2 x ((y + d) % M) z * f3 x y ((z + d) % M)) M) M) M) M

/-- Exact unnormalized degree-3 Gowers box norm `□^3(f)^8` on `(Z / M Z)^3`:
    `∑_{x0, x1, y0, y1 < M} (∑_{z < M} f(x0, y0, z) f(x1, y0, z) f(x0, y1, z) f(x1, y1, z))^2 ≥ 0`. -/
def box3 (M : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 =>
    let s := intFinSum (fun z => f x0 y0 z * f x1 y0 z * f x0 y1 z * f x1 y1 z) M
    s * s) M) M) M) M

theorem box3_nonneg (M : Nat) (f : Nat → Nat → Nat → Int) : 0 ≤ box3 M f :=
  intFinSum_nonneg M (fun _ _ =>
    intFinSum_nonneg M (fun _ _ =>
      intFinSum_nonneg M (fun _ _ =>
        intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))))

/-- Exact hyperplane change-of-variables `s = (x + y + z + d) % M`, decoupling all 3 coordinates. -/
theorem T_corner3_eq_hyperplane (M : Nat) (hM : 0 < M) (f0 f1 f2 f3 : Nat → Nat → Nat → Int) :
    let g1 := fun s y z => f1 (zSub M s (y + z)) y z
    let g2 := fun s x z => f2 x (zSub M s (x + z)) z
    let g3 := fun s x y => f3 x y (zSub M s (x + y))
    T_corner3 M f0 f1 f2 f3 =
      intFinSum (fun s => intFinSum (fun y => intFinSum (fun z =>
        g1 s y z * intFinSum (fun x => f0 x y z * g2 s x z * g3 s x y) M) M) M) M := by
  dsimp only
  let g1 := fun s y z => f1 (zSub M s (y + z)) y z
  let g2 := fun s x z => f2 x (zSub M s (x + z)) z
  let g3 := fun s x y => f3 x y (zSub M s (x + y))
  have hz_cancel : ∀ x y z d, zSub M ((d + (x + y + z)) % M) (y + z) = (x + d) % M := by
    intro x y z d
    unfold zSub
    have hlt := Nat.mod_lt (y + z) hM
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have he : d + (x + y + z) + (M - (y + z) % M) = (x + d) + ((y + z) / M + 1) * M := by
      have := Nat.div_add_mod (y + z) M
      grind
    rw [he, Nat.add_mul_mod_self_right]
  have hinner : ∀ x y z, x < M → y < M → z < M →
      intFinSum (fun d => f0 x y z * f1 ((x + d) % M) y z * f2 x ((y + d) % M) z * f3 x y ((z + d) % M)) M =
      intFinSum (fun s => f0 x y z * g1 s y z * g2 s x z * g3 s x y) M := by
    intro x y z _ _ _
    rw [← intFinSum_mod_add_eq M hM (fun s => f0 x y z * g1 s y z * g2 s x z * g3 s x y) (x + y + z)]
    apply intFinSum_congr M
    intro d _
    dsimp only [g1, g2, g3]
    have e1 : zSub M ((d + (x + y + z)) % M) (y + z) = (x + d) % M := hz_cancel x y z d
    have e2 : zSub M ((d + (x + y + z)) % M) (x + z) = (y + d) % M := by
      have hre : d + (x + y + z) = d + (y + x + z) := by omega
      rw [hre]
      exact hz_cancel y x z d
    have e3 : zSub M ((d + (x + y + z)) % M) (x + y) = (z + d) % M := by
      have hre : d + (x + y + z) = d + (z + x + y) := by omega
      rw [hre]
      exact hz_cancel z x y d
    rw [e1, e2, e3]
  unfold T_corner3
  rw [intFinSum_congr M (fun x hx =>
        intFinSum_congr M (fun y hy =>
          intFinSum_congr M (fun z hz => hinner x y z hx hy hz)))]
  have h1 : ∀ x, x < M →
      intFinSum (fun y => intFinSum (fun z => intFinSum (fun s => f0 x y z * g1 s y z * g2 s x z * g3 s x y) M) M) M =
      intFinSum (fun s => intFinSum (fun y => intFinSum (fun z => f0 x y z * g1 s y z * g2 s x z * g3 s x y) M) M) M := by
    intro x _
    have h2 : ∀ y, y < M →
        intFinSum (fun z => intFinSum (fun s => f0 x y z * g1 s y z * g2 s x z * g3 s x y) M) M =
        intFinSum (fun s => intFinSum (fun z => f0 x y z * g1 s y z * g2 s x z * g3 s x y) M) M :=
      fun y _ => intFinSum_swap _ M M
    rw [intFinSum_congr M h2, intFinSum_swap]
  rw [intFinSum_congr M h1, intFinSum_swap]
  apply intFinSum_congr M
  intro s _
  rw [intFinSum_swap]
  apply intFinSum_congr M
  intro y _
  rw [intFinSum_swap]
  apply intFinSum_congr M
  intro z _
  rw [← intFinSum_mul_left]
  apply intFinSum_congr M
  intro x _
  grind

/-- Sharp constant-1 3D-corner `□^3` Generalized von Neumann inequality:
    for every `M > 0` and every `f0, f1, f2, f3 : (Z / M Z)^3 → Int` with `-1 ≤ f1, f2, f3 ≤ 1`,
      `(T_corner3 M f0 f1 f2 f3) ^ 8 ≤ (M : Int) ^ 26 * box3 M f0`.
    Achieves exact equality `M^32 = M^32` at `f0 = f1 = f2 = f3 ≡ 1`. -/
theorem corner3_gvn_box3 (M : Nat) (hM : 0 < M) (f0 f1 f2 f3 : Nat → Nat → Nat → Int)
    (hb1 : ∀ x y z, x < M → y < M → z < M → -1 ≤ f1 x y z ∧ f1 x y z ≤ 1)
    (hb2 : ∀ x y z, x < M → y < M → z < M → -1 ≤ f2 x y z ∧ f2 x y z ≤ 1)
    (hb3 : ∀ x y z, x < M → y < M → z < M → -1 ≤ f3 x y z ∧ f3 x y z ≤ 1) :
    (T_corner3 M f0 f1 f2 f3) ^ 8 ≤ (M : Int) ^ 26 * box3 M f0 := by
  let g1 := fun s y z => f1 (zSub M s (y + z)) y z
  let g2 := fun s x z => f2 x (zSub M s (x + z)) z
  let g3 := fun s x y => f3 x y (zSub M s (x + y))
  have hg1_sq : ∀ s y z, s < M → y < M → z < M → g1 s y z * g1 s y z ≤ 1 := fun s y z _ hy hz =>
    int_sq_le_one (hb1 _ y z (Nat.mod_lt _ hM) hy hz).1 (hb1 _ y z (Nat.mod_lt _ hM) hy hz).2
  have hg2_sq : ∀ s x z, s < M → x < M → z < M → g2 s x z * g2 s x z ≤ 1 := fun s x z _ hx hz =>
    int_sq_le_one (hb2 x _ z hx (Nat.mod_lt _ hM) hz).1 (hb2 x _ z hx (Nat.mod_lt _ hM) hz).2
  have hg3_sq : ∀ s x y, s < M → x < M → y < M → g3 s x y * g3 s x y ≤ 1 := fun s x y _ hx hy =>
    int_sq_le_one (hb3 x y _ hx hy (Nat.mod_lt _ hM)).1 (hb3 x y _ hx hy (Nat.mod_lt _ hM)).2
  -- Step 1: 3D Cauchy-Schwarz over `(s, y, z)` eliminating `g1`.
  let S1 : Int := intFinSum (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z =>
    (g2 s x0 z * g2 s x1 z) *
    intFinSum (fun y => (f0 x0 y z * f0 x1 y z) * (g3 s x0 y * g3 s x1 y)) M) M) M) M) M
  have hstep1 : T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3 ≤ (M : Int) ^ 3 * S1 := by
    rw [T_corner3_eq_hyperplane M hM f0 f1 f2 f3]
    let B1 := fun s y z => intFinSum (fun x => f0 x y z * g2 s x z * g3 s x y) M
    have hcs := int_cs_lift
      (fun s => intFinSum (fun y => intFinSum (fun z => g1 s y z * g1 s y z) M) M)
      (fun s => intFinSum (fun y => intFinSum (fun z => B1 s y z * B1 s y z) M) M)
      (fun s => intFinSum (fun y => intFinSum (fun z => g1 s y z * B1 s y z) M) M) M
      (fun s _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                   int_cs_lift
                     (fun y => intFinSum (fun z => g1 s y z * g1 s y z) M)
                     (fun y => intFinSum (fun z => B1 s y z * B1 s y z) M)
                     (fun y => intFinSum (fun z => g1 s y z * B1 s y z) M) M
                     (fun y _ => ⟨intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                  intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                  int_cs_1d (g1 s y) (B1 s y) M⟩)⟩)
    have hA1_le :
        intFinSum (fun s => intFinSum (fun y => intFinSum (fun z => g1 s y z * g1 s y z) M) M) M ≤
        (M : Int) ^ 3 := by
      have hm := intFinSum_mono M (fun s hs =>
        intFinSum_mono M (fun y hy => intFinSum_mono M (fun z hz => hg1_sq s y z hs hy hz)))
      simp only [intFinSum_const, Int.mul_one] at hm
      have hp : (M : Int) * ((M : Int) * (M : Int)) = (M : Int) ^ 3 := by grind
      rw [← hp]
      exact hm
    have hB1_eq :
        intFinSum (fun s => intFinSum (fun y => intFinSum (fun z => B1 s y z * B1 s y z) M) M) M = S1 := by
      dsimp only [S1]
      apply intFinSum_congr M
      intro s _
      have hyz : ∀ y z, y < M → z < M → B1 s y z * B1 s y z =
          intFinSum (fun x0 => intFinSum (fun x1 =>
            (g2 s x0 z * g2 s x1 z) * ((f0 x0 y z * f0 x1 y z) * (g3 s x0 y * g3 s x1 y))) M) M := by
        intro y z _ _
        dsimp only [B1]
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro x0 _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr M
        intro x1 _
        grind
      rw [intFinSum_congr M (fun y hy => intFinSum_congr M (fun z hz => hyz y z hy hz)), intFinSum_swap]
      have hsw1 : ∀ z, z < M →
          intFinSum (fun y => intFinSum (fun x0 => intFinSum (fun x1 =>
            (g2 s x0 z * g2 s x1 z) * ((f0 x0 y z * f0 x1 y z) * (g3 s x0 y * g3 s x1 y))) M) M) M =
          intFinSum (fun x0 => intFinSum (fun x1 => (g2 s x0 z * g2 s x1 z) * intFinSum (fun y =>
            (f0 x0 y z * f0 x1 y z) * (g3 s x0 y * g3 s x1 y)) M) M) M := by
        intro z _
        rw [intFinSum_swap]
        apply intFinSum_congr M
        intro x0 _
        rw [intFinSum_swap]
        apply intFinSum_congr M
        intro x1 _
        rw [intFinSum_mul_left]
      rw [intFinSum_congr M hsw1, intFinSum_swap]
      apply intFinSum_congr M
      intro x0 _
      rw [intFinSum_swap]
    have hB1_nn : 0 ≤ S1 := by
      rw [← hB1_eq]
      exact intFinSum_nonneg M (fun _ _ =>
        intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)))
    rw [hB1_eq] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hA1_le hB1_nn)
  -- Step 2: 4D Cauchy-Schwarz over `(s, x0, x1, z)` eliminating `g2(s, x0, z) * g2(s, x1, z)`.
  let S2 : Int := intFinSum (fun s => intFinSum (fun x0 => intFinSum (fun x1 =>
    intFinSum (fun y0 => intFinSum (fun y1 =>
      (g3 s x0 y0 * g3 s x1 y0 * g3 s x0 y1 * g3 s x1 y1) *
      intFinSum (fun z => f0 x0 y0 z * f0 x1 y0 z * f0 x0 y1 z * f0 x1 y1 z) M) M) M) M) M) M
  have hstep2 : S1 * S1 ≤ (M : Int) ^ 4 * S2 := by
    let A2 := fun s x0 x1 z => g2 s x0 z * g2 s x1 z
    let B2 := fun s x0 x1 z => intFinSum (fun y => (f0 x0 y z * f0 x1 y z) * (g3 s x0 y * g3 s x1 y)) M
    have hcs := int_cs_lift
      (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z => A2 s x0 x1 z * A2 s x0 x1 z) M) M) M)
      (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z => B2 s x0 x1 z * B2 s x0 x1 z) M) M) M)
      (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z => A2 s x0 x1 z * B2 s x0 x1 z) M) M) M) M
      (fun s _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                   int_cs_lift
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun z => A2 s x0 x1 z * A2 s x0 x1 z) M) M)
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun z => B2 s x0 x1 z * B2 s x0 x1 z) M) M)
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun z => A2 s x0 x1 z * B2 s x0 x1 z) M) M) M
                     (fun x0 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                   int_cs_lift
                                     (fun x1 => intFinSum (fun z => A2 s x0 x1 z * A2 s x0 x1 z) M)
                                     (fun x1 => intFinSum (fun z => B2 s x0 x1 z * B2 s x0 x1 z) M)
                                     (fun x1 => intFinSum (fun z => A2 s x0 x1 z * B2 s x0 x1 z) M) M
                                     (fun x1 _ => ⟨intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                                   intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                                   int_cs_1d (A2 s x0 x1) (B2 s x0 x1) M⟩)⟩)⟩)
    have hA2_le :
        intFinSum (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z => A2 s x0 x1 z * A2 s x0 x1 z) M) M) M) M ≤
        (M : Int) ^ 4 := by
      have hpt : ∀ s x0 x1 z, s < M → x0 < M → x1 < M → z < M → A2 s x0 x1 z * A2 s x0 x1 z ≤ 1 := by
        intro s x0 x1 z hs hx0 hx1 hz
        dsimp only [A2]
        have hre : (g2 s x0 z * g2 s x1 z) * (g2 s x0 z * g2 s x1 z) =
                   (g2 s x0 z * g2 s x0 z) * (g2 s x1 z * g2 s x1 z) := by grind
        rw [hre]
        have hmul := Int.mul_le_mul (hg2_sq s x0 z hs hx0 hz) (hg2_sq s x1 z hs hx1 hz) (int_sq_nonneg _) (by omega)
        omega
      have hm := intFinSum_mono M (fun s hs =>
        intFinSum_mono M (fun x0 hx0 =>
          intFinSum_mono M (fun x1 hx1 =>
            intFinSum_mono M (fun z hz => hpt s x0 x1 z hs hx0 hx1 hz))))
      simp only [intFinSum_const, Int.mul_one] at hm
      have hp : (M : Int) * ((M : Int) * ((M : Int) * (M : Int))) = (M : Int) ^ 4 := by grind
      rw [← hp]
      exact hm
    have hB2_eq :
        intFinSum (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun z => B2 s x0 x1 z * B2 s x0 x1 z) M) M) M) M = S2 := by
      dsimp only [S2]
      apply intFinSum_congr M
      intro s _
      apply intFinSum_congr M
      intro x0 _
      apply intFinSum_congr M
      intro x1 _
      have hz_e : ∀ z, z < M → B2 s x0 x1 z * B2 s x0 x1 z =
          intFinSum (fun y0 => intFinSum (fun y1 =>
            (g3 s x0 y0 * g3 s x1 y0 * g3 s x0 y1 * g3 s x1 y1) *
              (f0 x0 y0 z * f0 x1 y0 z * f0 x0 y1 z * f0 x1 y1 z)) M) M := by
        intro z _
        dsimp only [B2]
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro y0 _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr M
        intro y1 _
        grind
      rw [intFinSum_congr M hz_e, intFinSum_swap]
      apply intFinSum_congr M
      intro y0 _
      rw [intFinSum_swap]
      apply intFinSum_congr M
      intro y1 _
      rw [intFinSum_mul_left]
    have hB2_nn : 0 ≤ S2 := by
      rw [← hB2_eq]
      exact intFinSum_nonneg M (fun _ _ =>
        intFinSum_nonneg M (fun _ _ =>
          intFinSum_nonneg M (fun _ _ =>
            intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))))
    rw [hB2_eq] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hA2_le hB2_nn)
  -- Step 3: 5D Cauchy-Schwarz over `(s, x0, x1, y0, y1)` eliminating `g3^4`.
  have hstep3 : S2 * S2 ≤ (M : Int) ^ 6 * box3 M f0 := by
    let A3 := fun s x0 x1 y0 y1 => g3 s x0 y0 * g3 s x1 y0 * g3 s x0 y1 * g3 s x1 y1
    let B3 := fun x0 x1 y0 y1 => intFinSum (fun z => f0 x0 y0 z * f0 x1 y0 z * f0 x0 y1 z * f0 x1 y1 z) M
    have hcs := int_cs_lift
      (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1) M) M) M) M)
      (fun _ => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => B3 x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M) M)
      (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M) M) M
      (fun s _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)))),
                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)))),
                   int_cs_lift
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1) M) M) M)
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => B3 x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M)
                     (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M) M
                     (fun x0 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                                   int_cs_lift
                                     (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1) M) M)
                                     (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => B3 x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M)
                                     (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M
                                     (fun x1 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                                   intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                                   int_cs_lift
                                                     (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1) M)
                                                     (fun y0 => intFinSum (fun y1 => B3 x0 x1 y0 y1 * B3 x0 x1 y0 y1) M)
                                                     (fun y0 => intFinSum (fun y1 => A3 s x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M
                                                     (fun y0 _ => ⟨intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                                                   intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                                                   int_cs_1d (A3 s x0 x1 y0) (B3 x0 x1 y0) M⟩)⟩)⟩)⟩)
    have hA3_le :
        intFinSum (fun s => intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 =>
          A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1) M) M) M) M) M ≤ (M : Int) ^ 5 := by
      have hpt : ∀ s x0 x1 y0 y1, s < M → x0 < M → x1 < M → y0 < M → y1 < M →
          A3 s x0 x1 y0 y1 * A3 s x0 x1 y0 y1 ≤ 1 := by
        intro s x0 x1 y0 y1 hs hx0 hx1 hy0 hy1
        dsimp only [A3]
        have p1 := hg3_sq s x0 y0 hs hx0 hy0
        have p2 := hg3_sq s x1 y0 hs hx1 hy0
        have p3 := hg3_sq s x0 y1 hs hx0 hy1
        have p4 := hg3_sq s x1 y1 hs hx1 hy1
        have m1 : (g3 s x0 y0 * g3 s x0 y0) * (g3 s x1 y0 * g3 s x1 y0) ≤ 1 := by
          have hmul := Int.mul_le_mul p1 p2 (int_sq_nonneg _) (by omega)
          omega
        have m2 : (g3 s x0 y1 * g3 s x0 y1) * (g3 s x1 y1 * g3 s x1 y1) ≤ 1 := by
          have hmul := Int.mul_le_mul p3 p4 (int_sq_nonneg _) (by omega)
          omega
        have hre :
            (g3 s x0 y0 * g3 s x1 y0 * g3 s x0 y1 * g3 s x1 y1) *
              (g3 s x0 y0 * g3 s x1 y0 * g3 s x0 y1 * g3 s x1 y1) =
            ((g3 s x0 y0 * g3 s x0 y0) * (g3 s x1 y0 * g3 s x1 y0)) *
              ((g3 s x0 y1 * g3 s x0 y1) * (g3 s x1 y1 * g3 s x1 y1)) := by grind
        rw [hre]
        have hmul := Int.mul_le_mul m1 m2 (Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (by omega)
        omega
      have hm := intFinSum_mono M (fun s hs =>
        intFinSum_mono M (fun x0 hx0 =>
          intFinSum_mono M (fun x1 hx1 =>
            intFinSum_mono M (fun y0 hy0 =>
              intFinSum_mono M (fun y1 hy1 => hpt s x0 x1 y0 y1 hs hx0 hx1 hy0 hy1)))))
      simp only [intFinSum_const, Int.mul_one] at hm
      have hp : (M : Int) * ((M : Int) * ((M : Int) * ((M : Int) * (M : Int)))) = (M : Int) ^ 5 := by grind
      rw [← hp]
      exact hm
    rw [intFinSum_const] at hcs
    have hbox_eq :
        intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun y0 => intFinSum (fun y1 =>
          B3 x0 x1 y0 y1 * B3 x0 x1 y0 y1) M) M) M) M = box3 M f0 := rfl
    rw [hbox_eq] at hcs
    have hB3_nn : 0 ≤ (M : Int) * box3 M f0 := Int.mul_nonneg (Int.natCast_nonneg M) (box3_nonneg M f0)
    have hfin := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hA3_le hB3_nn)
    have hre : (M : Int) ^ 5 * ((M : Int) * box3 M f0) = (M : Int) ^ 6 * box3 M f0 := by grind
    rw [hre] at hfin
    exact hfin
  -- Combine Steps 1, 2, 3: `T^8 ≤ (M^3)^4 * (M^4)^2 * M^6 * box3(f0) = M^26 * box3(f0)`.
  have hc1 := int_sq_le_sq (int_sq_nonneg (T_corner3 M f0 f1 f2 f3)) hstep1
  have hre1 : ((M : Int) ^ 3 * S1) * ((M : Int) ^ 3 * S1) = ((M : Int) ^ 3 * (M : Int) ^ 3) * (S1 * S1) := by
    grind
  rw [hre1] at hc1
  have hc2 := Int.le_trans hc1 (Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg _))
  have hc3 := int_sq_le_sq (int_sq_nonneg (T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3)) hc2
  have hre3 :
      (((M : Int) ^ 3 * (M : Int) ^ 3) * ((M : Int) ^ 4 * S2)) *
        (((M : Int) ^ 3 * (M : Int) ^ 3) * ((M : Int) ^ 4 * S2)) =
      (((M : Int) ^ 3 * (M : Int) ^ 3 * (M : Int) ^ 4) *
        ((M : Int) ^ 3 * (M : Int) ^ 3 * (M : Int) ^ 4)) * (S2 * S2) := by
    grind
  have hT8 :
      (T_corner3 M f0 f1 f2 f3) ^ 8 =
      (T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3) *
        (T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3) *
      ((T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3) *
        (T_corner3 M f0 f1 f2 f3 * T_corner3 M f0 f1 f2 f3)) := by
    grind
  rw [← hT8, hre3] at hc3
  have hfin := Int.le_trans hc3 (Int.mul_le_mul_of_nonneg_left hstep3 (int_sq_nonneg _))
  have hM26 :
      (((M : Int) ^ 3 * (M : Int) ^ 3 * (M : Int) ^ 4) *
        ((M : Int) ^ 3 * (M : Int) ^ 3 * (M : Int) ^ 4)) * ((M : Int) ^ 6 * box3 M f0) =
      (M : Int) ^ 26 * box3 M f0 := by
    grind
  rw [hM26] at hfin
  exact hfin

/-- Sharpness and nonvacuity witness for `corner3_gvn_box3`: at `f0 = f1 = f2 = f3 ≡ 1`,
    both sides equal `(M : Int) ^ 32` for every `M : Nat`. -/
theorem corner3_gvn_box3_sharp (M : Nat) :
    (T_corner3 M (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1)) ^ 8 =
      (M : Int) ^ 26 * box3 M (fun _ _ _ => 1) := by
  have hT : T_corner3 M (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1) =
      (M : Int) ^ 4 := by
    unfold T_corner3
    simp only [Int.mul_one, intFinSum_const]
    grind
  have hB : box3 M (fun _ _ _ => 1) = (M : Int) ^ 6 := by
    unfold box3
    simp only [Int.mul_one, intFinSum_const]
    grind
  rw [hT, hB]
  grind

/-! ### Part 3: Exact Quantitative Varnavides Supersaturation Theorem -/

/-- Indicator that `(j0, step)` forms an increasing `k`-AP landing in `S`. -/
def isIntervalKAP (k : Nat) (S : Nat → Bool) (j0 step : Nat) : Bool :=
  (List.range k).all (fun m => S (j0 + m * step))

def intervalKAPCount (k L : Nat) (S : Nat → Bool) : Nat :=
  (List.range L).foldl (fun acc j0 =>
    acc + (List.range L).foldl (fun acc2 step =>
      if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k S j0 step = true then acc2 + 1 else acc2) 0) 0

def boolCard (L : Nat) (S : Nat → Bool) : Nat :=
  (List.range L).foldl (fun acc i => if S i then acc + 1 else acc) 0

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) :
    ∀ acc, l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + f hd), ih (f hd)]
    omega

theorem foldl_mono {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun a x => a + f x) 0 ≤ l.foldl (fun a x => a + g x) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f tl (f hd), foldl_add_shift g tl (g hd)]
    exact Nat.add_le_add (h hd (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem hd hx)))

theorem foldl_strict_add1 {α : Type} (f g : α → Nat) (l : List α) (x0 : α)
    (hmem : x0 ∈ l) (hpt : ∀ x ∈ l, f x ≤ g x) (hgt : f x0 + 1 ≤ g x0) :
    l.foldl (fun a x => a + f x) 0 + 1 ≤ l.foldl (fun a x => a + g x) 0 := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f tl (f hd), foldl_add_shift g tl (g hd)]
    match List.mem_cons.mp hmem with
    | Or.inl heq =>
      subst heq
      have htl := foldl_mono f g tl (fun x hx => hpt x (List.mem_cons_of_mem _ hx))
      omega
    | Or.inr htl_mem =>
      have h1 := hpt hd (List.mem_cons_self ..)
      have h2 := ih htl_mem (fun x hx => hpt x (List.mem_cons_of_mem _ hx))
      omega

private theorem foldl_bool_ite_eq (P : Nat → Bool) :
    ∀ (l : List Nat) (a : Nat),
      l.foldl (fun acc i => if P i = true then acc + 1 else acc) a =
      l.foldl (fun acc i => acc + (if P i = true then 1 else 0)) a
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.foldl_cons]
    cases P x <;> simp [foldl_bool_ite_eq P xs]

/-- Exact subset deletion surplus lemma:
    if every `k`-AP-free subset of `{0, ..., L - 1}` has cardinality `≤ r`, then every
    subset `S ⊆ {0, ..., L - 1}` satisfies `boolCard L S ≤ r + intervalKAPCount k L S`. -/
theorem varnavides_interval_surplus (k L r : Nat) (hk : 1 ≤ k)
    (hr : ∀ T : Nat → Bool, intervalKAPCount k L T = 0 → boolCard L T ≤ r) :
    ∀ S : Nat → Bool, boolCard L S ≤ r + intervalKAPCount k L S := by
  have haux : ∀ m (S : Nat → Bool), boolCard L S ≤ m → boolCard L S ≤ r + intervalKAPCount k L S := by
    intro m
    induction m with
    | zero => intro S h0; omega
    | succ q ih =>
      intro S hle
      by_cases h0 : intervalKAPCount k L S = 0
      · have hbd := hr S h0
        omega
      · -- Extract an existing nontrivial `k`-AP `(j0, step)` with `j0 < L, step < L` and delete `j0`.
        have hex : ∃ j0 step,
            j0 < L ∧ step < L ∧ 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k S j0 step = true := by
          by_cases hfound : ∃ j0 step,
              j0 < L ∧ step < L ∧ 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k S j0 step = true
          · exact hfound
          · exfalso
            apply h0
            unfold intervalKAPCount
            have hzero : ∀ l : List Nat, (∀ x ∈ l, x < L) →
                l.foldl (fun acc j0 => acc + (List.range L).foldl (fun acc2 step =>
                  if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k S j0 step = true then acc2 + 1 else acc2) 0) 0 = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons hd tl iht =>
                simp only [List.foldl_cons, Nat.zero_add]
                have hin0 : ∀ l2 : List Nat, (∀ s ∈ l2, s < L) →
                    l2.foldl (fun acc2 step =>
                      if 0 < step ∧ hd + (k - 1) * step < L ∧ isIntervalKAP k S hd step = true then acc2 + 1 else acc2) 0 = 0 := by
                  intro l2 hl2
                  induction l2 with
                  | nil => rfl
                  | cons s ts ihs =>
                    simp only [List.foldl_cons]
                    have hnot : ¬ (0 < s ∧ hd + (k - 1) * s < L ∧ isIntervalKAP k S hd s = true) :=
                      fun ⟨h1, h2, h3⟩ =>
                        hfound ⟨hd, s, hl hd (List.mem_cons_self ..), hl2 s (List.mem_cons_self ..), h1, h2, h3⟩
                    simp [hnot, ihs (fun y hy => hl2 y (List.mem_cons_of_mem s hy))]
                rw [hin0 (List.range L) (fun s hs => List.mem_range.mp hs)]
                exact iht (fun x hx => hl x (List.mem_cons_of_mem hd hx))
            exact hzero (List.range L) (fun x hx => List.mem_range.mp hx)
        match hex with
        | ⟨j0, step0, hj0, hst0_lt, hst0, hbd0, hkap0⟩ =>
          have hSj0 : S j0 = true := by
            unfold isIntervalKAP at hkap0
            rw [List.all_eq_true] at hkap0
            have hmem0 := hkap0 0 (List.mem_range.mpr (by omega))
            simp at hmem0
            exact hmem0
          let S' : Nat → Bool := fun x => if x = j0 then false else S x
          have hcard_eq : boolCard L S' + 1 = boolCard L S := by
            unfold boolCard
            have hgen : ∀ l : List Nat, l.Nodup → j0 ∈ l →
                l.foldl (fun acc i => if S' i then acc + 1 else acc) 0 + 1 =
                l.foldl (fun acc i => if S i then acc + 1 else acc) 0 := by
              intro l hnd hmem
              induction l with
              | nil => simp at hmem
              | cons hd tl iht =>
                have hnd_p := List.nodup_cons.mp hnd
                have hsh : ∀ (P : Nat → Bool) (init : Nat),
                    tl.foldl (fun acc i => if P i then acc + 1 else acc) init =
                    init + tl.foldl (fun acc i => if P i then acc + 1 else acc) 0 := by
                  intro P init
                  rw [foldl_bool_ite_eq P tl init, foldl_bool_ite_eq P tl 0]
                  exact foldl_add_shift (fun i => if P i = true then 1 else 0) tl init
                simp only [List.foldl_cons]
                match List.mem_cons.mp hmem with
                | Or.inl heq =>
                  subst heq
                  have hS'j0 : S' j0 = false := by simp [S']
                  rw [hS'j0, hSj0]
                  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
                  rw [hsh S 1]
                  have heq_tl :
                      tl.foldl (fun acc i => if S' i then acc + 1 else acc) 0 =
                      tl.foldl (fun acc i => if S i then acc + 1 else acc) 0 := by
                    have hcon : ∀ (l2 : List Nat), (∀ x ∈ l2, x ≠ j0) → ∀ (a : Nat),
                        l2.foldl (fun acc i => if S' i then acc + 1 else acc) a =
                        l2.foldl (fun acc i => if S i then acc + 1 else acc) a := by
                      intro l2 hl2
                      induction l2 with
                      | nil => intro _; rfl
                      | cons x xs ihx =>
                        intro a
                        simp only [List.foldl_cons]
                        have hne : x ≠ j0 := hl2 x (List.mem_cons_self ..)
                        have hS'x : S' x = S x := by simp [S', hne]
                        rw [hS'x]
                        exact ihx (fun y hy => hl2 y (List.mem_cons_of_mem x hy)) _
                    exact hcon tl (fun x hx h => hnd_p.1 (h ▸ hx)) 0
                  rw [heq_tl]
                  omega
                | Or.inr htl_m =>
                  have hne : hd ≠ j0 := fun h => hnd_p.1 (h ▸ htl_m)
                  have hS'hd : S' hd = S hd := by simp [S', hne]
                  rw [hS'hd, hsh S' _, hsh S _]
                  have hrec := iht hnd_p.2 htl_m
                  omega
            exact hgen (List.range L) List.nodup_range (List.mem_range.mpr hj0)
          have hkap_lt : intervalKAPCount k L S' + 1 ≤ intervalKAPCount k L S := by
            unfold intervalKAPCount
            let row : (Nat → Bool) → Nat → Nat := fun T j =>
              (List.range L).foldl (fun acc2 s =>
                if 0 < s ∧ j + (k - 1) * s < L ∧ isIntervalKAP k T j s = true then acc2 + 1 else acc2) 0
            have hrow_eq : ∀ T j, row T j =
                (List.range L).foldl (fun acc2 s =>
                  acc2 + (if 0 < s ∧ j + (k - 1) * s < L ∧ isIntervalKAP k T j s = true then 1 else 0)) 0 := by
              intro T j
              dsimp only [row]
              have hcon : ∀ (l : List Nat) (a : Nat),
                  l.foldl (fun acc2 s =>
                    if 0 < s ∧ j + (k - 1) * s < L ∧ isIntervalKAP k T j s = true then acc2 + 1 else acc2) a =
                  l.foldl (fun acc2 s =>
                    acc2 + (if 0 < s ∧ j + (k - 1) * s < L ∧ isIntervalKAP k T j s = true then 1 else 0)) a := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons x xs ihx =>
                  intro a
                  simp only [List.foldl_cons]
                  split <;> simp [ihx]
              exact hcon (List.range L) 0
            have hmono_pt : ∀ j s, isIntervalKAP k S' j s = true → isIntervalKAP k S j s = true := by
              intro j s h'
              unfold isIntervalKAP at h' ⊢
              rw [List.all_eq_true] at h' ⊢
              intro m hm
              have h1 := h' m hm
              dsimp only [S'] at h1
              by_cases heq : j + m * s = j0 <;> simp_all
            have hrow_le : ∀ j ∈ List.range L, row S' j ≤ row S j := by
              intro j _
              rw [hrow_eq S' j, hrow_eq S j]
              apply foldl_mono
              intro s _
              by_cases h' : 0 < s ∧ j + (k - 1) * s < L ∧ isIntervalKAP k S' j s = true
              · simp [h'.1, h'.2.1, h'.2.2, hmono_pt j s h'.2.2]
              · simp [h']
            have hrow_gt : row S' j0 + 1 ≤ row S j0 := by
              rw [hrow_eq S' j0, hrow_eq S j0]
              apply foldl_strict_add1 _ _ (List.range L) step0 (List.mem_range.mpr hst0_lt)
              · intro s _
                by_cases h' : 0 < s ∧ j0 + (k - 1) * s < L ∧ isIntervalKAP k S' j0 s = true
                · simp [h'.1, h'.2.1, h'.2.2, hmono_pt j0 s h'.2.2]
                · simp [h']
              · have hfalse : isIntervalKAP k S' j0 step0 = false := by
                  unfold isIntervalKAP
                  cases h : (List.range k).all (fun m => S' (j0 + m * step0))
                  · rfl
                  · exfalso
                    rw [List.all_eq_true] at h
                    have h0m := h 0 (List.mem_range.mpr (by omega))
                    simp [S'] at h0m
                simp [hst0, hbd0, hkap0, hfalse]
            exact foldl_strict_add1 (row S') (row S) (List.range L) j0 (List.mem_range.mpr hj0) hrow_le hrow_gt
          have hih := ih S' (by omega)
          omega
  intro S
  exact haux (boolCard L S) S (Nat.le_refl _)

def C_AP (k L : Nat) : Int :=
  intFinSum (fun j0 => intFinSum (fun step => if 0 < step ∧ j0 + (k - 1) * step < L then 1 else 0) L) L

def orderedKAPCountZ (p k : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    if 0 < d ∧ (List.range k).all (fun m => A ((x + m * d) % p)) = true then 1 else 0) p) p

/-- Exact quantitative Varnavides supersaturation on `Z / p Z`:
    for every `p, k, L, r` with `1 ≤ k`, `L ≤ p`, modular inverses `inv` on `{1, ..., p - 1}`,
    every `k`-AP-free bound `r` on `{0, ..., L - 1}`, and every `A ⊆ Z / p Z`:
      `(p - 1) * (L * |A| - r * p) ≤ C_AP k L * orderedKAPCountZ p k A`. -/
theorem varnavides_supersaturation_prime (p k L r : Nat) (inv : Nat → Nat)
    (hk : 1 ≤ k) (hLp : L ≤ p) (hinv : ∀ s, 0 < s → s < p → (s * inv s) % p = 1)
    (hr : ∀ T : Nat → Bool, intervalKAPCount k L T = 0 → boolCard L T ≤ r)
    (A : Nat → Bool) :
    let cardA : Int := intFinSum (fun x => indInt (A x)) p
    ((p - 1 : Nat) : Int) * ((L : Int) * cardA - (r : Int) * (p : Int)) ≤
      C_AP k L * orderedKAPCountZ p k A := by
  dsimp only
  by_cases hp0 : p = 0
  · subst hp0
    have hL0 : L = 0 := by omega
    subst hL0
    simp [C_AP, orderedKAPCountZ, intFinSum]
  · have hp_pos : 0 < p := by omega
    let P_ab : Nat → Nat → Nat → Bool := fun a b j => A ((a + j * b) % p)
    -- Bridge `boolCard L T` and `intervalKAPCount k L T` to `intFinSum`.
    have hcard_int : ∀ T : Nat → Bool, (boolCard L T : Int) = intFinSum (fun j => indInt (T j)) L := by
      intro T
      unfold boolCard
      have haux : ∀ m, (((List.range m).foldl (fun acc i => if T i then acc + 1 else acc) 0 : Nat) : Int) =
          intFinSum (fun j => indInt (T j)) m := by
        intro m
        induction m with
        | zero => simp [intFinSum]
        | succ q ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, intFinSum]
          cases T q <;> simp [indInt, ih]
      exact haux L
    have hkap_int : ∀ T : Nat → Bool, (intervalKAPCount k L T : Int) =
        intFinSum (fun j0 => intFinSum (fun step =>
          if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k T j0 step = true then 1 else 0) L) L := by
      intro T
      unfold intervalKAPCount
      have haux2 : ∀ j0 m,
          (((List.range m).foldl (fun acc2 step =>
            if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k T j0 step = true then acc2 + 1 else acc2) 0 : Nat) : Int) =
          intFinSum (fun step =>
            if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k T j0 step = true then 1 else 0) m := by
        intro j0 m
        induction m with
        | zero => simp [intFinSum]
        | succ q ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, intFinSum]
          split <;> simp [ih]
      have haux1 : ∀ m,
          (((List.range m).foldl (fun acc j0 =>
            acc + (List.range L).foldl (fun acc2 step =>
              if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k T j0 step = true then acc2 + 1 else acc2) 0) 0 : Nat) : Int) =
          intFinSum (fun j0 => intFinSum (fun step =>
            if 0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k T j0 step = true then 1 else 0) L) m := by
        intro m
        induction m with
        | zero => simp [intFinSum]
        | succ q ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, intFinSum]
          rw [Int.natCast_add, ih, haux2 q L]
      exact haux1 L
    -- Sum `boolCard L (P_ab a b) - r ≤ intervalKAPCount k L (P_ab a b)` over `a < p, 1 ≤ b < p`.
    have hsum_ineq :
        intFinSum (fun b => if 0 < b then intFinSum (fun a => (boolCard L (P_ab a b) : Int) - (r : Int)) p else 0) p ≤
        intFinSum (fun b => if 0 < b then intFinSum (fun a => (intervalKAPCount k L (P_ab a b) : Int)) p else 0) p := by
      apply intFinSum_mono p
      intro b _
      by_cases hb : 0 < b
      · simp only [hb, ite_true]
        apply intFinSum_mono p
        intro a _
        have hs := varnavides_interval_surplus k L r hk hr (P_ab a b)
        omega
      · simp [hb]
    -- Evaluate LHS = `(p - 1) * (L * |A| - r * p)`.
    have hLHS :
        intFinSum (fun b => if 0 < b then intFinSum (fun a => (boolCard L (P_ab a b) : Int) - (r : Int)) p else 0) p =
        ((p - 1 : Nat) : Int) * ((L : Int) * intFinSum (fun x => indInt (A x)) p - (r : Int) * (p : Int)) := by
      have hinner : ∀ b, b < p →
          (if 0 < b then intFinSum (fun a => (boolCard L (P_ab a b) : Int) - (r : Int)) p else 0) =
          (if 0 < b then (1 : Int) else 0) *
            ((L : Int) * intFinSum (fun x => indInt (A x)) p - (r : Int) * (p : Int)) := by
        intro b _
        by_cases hb : 0 < b
        · simp only [hb, ite_true, Int.one_mul]
          rw [intFinSum_sub, intFinSum_const, intFinSum_congr p (fun a _ => hcard_int (P_ab a b)), intFinSum_swap]
          have hj : ∀ j, j < L → intFinSum (fun a => indInt (P_ab a b j)) p = intFinSum (fun x => indInt (A x)) p :=
            fun j _ => intFinSum_mod_add_eq p hp_pos (fun x => indInt (A x)) (j * b)
          rw [intFinSum_congr L hj, intFinSum_const]
          grind
        · simp [hb]
      rw [intFinSum_congr p hinner, intFinSum_mul_right]
      congr 1
      have hcnt : ∀ n, 0 < n → intFinSum (fun b => if 0 < b then (1 : Int) else 0) n = ((n - 1 : Nat) : Int) := by
        intro n hn
        induction n with
        | zero => omega
        | succ q ih =>
          by_cases hq : q = 0
          · subst hq
            simp [intFinSum]
          · simp only [intFinSum]
            have hqpos : 0 < q := by omega
            have hrec := ih hqpos
            simp only [hqpos, ite_true]
            omega
      exact hcnt p hp_pos
    -- Evaluate RHS = `C_AP k L * orderedKAPCountZ p k A` via bijection `b ↦ (step * b) % p`.
    have hbiject : ∀ (step : Nat) (F : Nat → Int), 0 < step → step < p →
        intFinSum (fun b => if 0 < b then F ((step * b) % p) else 0) p =
        intFinSum (fun d => if 0 < d then F d else 0) p := by
      intro step F hs_pos hs_lt
      have hinv_s := hinv step hs_pos hs_lt
      have h1 :
          intFinSum (fun b => if 0 < b then F ((step * b) % p) else 0) p =
          intFinSum (fun b => intFinSum (fun d => if 0 < b ∧ 0 < d ∧ (step * b) % p = d then F d else 0) p) p := by
        apply intFinSum_congr p
        intro b hb
        by_cases hb0 : 0 < b
        · have hnz : 0 < (step * b) % p := by
            by_cases hz : (step * b) % p = 0
            · exfalso
              have hbm : (inv step * (step * b)) % p = b := by
                have hre : inv step * (step * b) = (step * inv step) * b := by grind
                rw [hre, Nat.mul_mod, hinv_s, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb]
              rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod] at hbm
              omega
            · omega
          have hpt : ∀ d, d < p →
              (if 0 < b ∧ 0 < d ∧ (step * b) % p = d then F d else 0) =
              if d = (step * b) % p then F d else 0 := by
            intro d _
            by_cases heq : d = (step * b) % p
            · subst heq
              simp [hb0, hnz]
            · simp [heq, eq_comm]
          rw [intFinSum_congr p hpt, intFinSum_indicator F ((step * b) % p) p (Nat.mod_lt _ hp_pos)]
          simp [hb0]
        · simp [hb0, intFinSum_zero]
      rw [h1, intFinSum_swap]
      apply intFinSum_congr p
      intro d hd
      by_cases hd0 : 0 < d
      · let b0 := (d * inv step) % p
        have hb0_lt : b0 < p := Nat.mod_lt _ hp_pos
        have hb0_eq : (step * b0) % p = d := by
          dsimp only [b0]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hre : step * (d * inv step) = d * (step * inv step) := by grind
          rw [hre, Nat.mul_mod, hinv_s, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hd]
        have hb0_pos : 0 < b0 := by
          by_cases hz : b0 = 0
          · rw [hz] at hb0_eq
            simp at hb0_eq
            omega
          · omega
        have huniq : ∀ b, b < p → ((step * b) % p = d ↔ b = b0) := by
          intro b hb
          constructor
          · intro heq
            have hb_calc : (inv step * ((step * b) % p)) % p = b := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              have hre : inv step * (step * b) = (step * inv step) * b := by grind
              rw [hre, Nat.mul_mod, hinv_s, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb]
            rw [← hb_calc, heq]
            dsimp only [b0]
            rw [Nat.mul_comm]
          · intro heq
            subst heq
            exact hb0_eq
        have hpt : ∀ b, b < p →
            (if 0 < b ∧ 0 < d ∧ (step * b) % p = d then F d else 0) =
            if b = b0 then F d else 0 := by
          intro b hb
          by_cases heq : b = b0
          · subst heq
            simp [hb0_pos, hd0, hb0_eq]
          · simp [heq, huniq b hb]
        rw [intFinSum_congr p hpt, intFinSum_indicator (fun _ => F d) b0 p hb0_lt]
        simp [hd0]
      · simp [hd0, intFinSum_zero]
    have hRHS :
        intFinSum (fun b => if 0 < b then intFinSum (fun a => (intervalKAPCount k L (P_ab a b) : Int)) p else 0) p =
        C_AP k L * orderedKAPCountZ p k A := by
      have h1 : ∀ b, b < p →
          (if 0 < b then intFinSum (fun a => (intervalKAPCount k L (P_ab a b) : Int)) p else 0) =
          intFinSum (fun j0 => intFinSum (fun step =>
            if 0 < step ∧ j0 + (k - 1) * step < L then
              (if 0 < b then intFinSum (fun a => if isIntervalKAP k (P_ab a b) j0 step = true then 1 else 0) p else 0)
            else 0) L) L := by
        intro b _
        by_cases hb : 0 < b
        · simp only [hb, ite_true]
          rw [intFinSum_congr p (fun a _ => hkap_int (P_ab a b)), intFinSum_swap]
          apply intFinSum_congr L
          intro j0 _
          rw [intFinSum_swap]
          apply intFinSum_congr L
          intro step _
          by_cases hc : 0 < step ∧ j0 + (k - 1) * step < L
          · simp [hc.1, hc.2]
          · have hfalse : ∀ i, ¬ (0 < step ∧ j0 + (k - 1) * step < L ∧ isIntervalKAP k (P_ab i b) j0 step = true) :=
              fun _ ⟨h1, h2, _⟩ => hc ⟨h1, h2⟩
            simp [hc, hfalse, intFinSum_zero]
        · simp [hb, intFinSum_zero]
      rw [intFinSum_congr p h1, intFinSum_swap]
      unfold C_AP
      rw [← intFinSum_mul_right]
      apply intFinSum_congr L
      intro j0 _
      rw [intFinSum_swap, ← intFinSum_mul_right]
      apply intFinSum_congr L
      intro step hstep
      by_cases hc : 0 < step ∧ j0 + (k - 1) * step < L
      · simp only [hc.1, hc.2, and_self, ite_true, Int.one_mul]
        -- Shift `x = a + j0 * b` so `a + (j0 + m * step) * b = x + m * (step * b)`.
        have hsh : ∀ b, b < p →
            intFinSum (fun a => if isIntervalKAP k (P_ab a b) j0 step = true then (1 : Int) else 0) p =
            intFinSum (fun x => if (List.range k).all (fun m => A ((x + m * ((step * b) % p)) % p)) = true then (1 : Int) else 0) p := by
          intro b _
          rw [← intFinSum_mod_add_eq p hp_pos
                (fun x => if (List.range k).all (fun m => A ((x + m * ((step * b) % p)) % p)) = true then (1 : Int) else 0)
                (j0 * b)]
          apply intFinSum_congr p
          intro a _
          dsimp only [isIntervalKAP, P_ab]
          have hlist :
              (List.range k).all (fun m => A ((a + (j0 + m * step) * b) % p)) =
              (List.range k).all (fun m => A ((((a + j0 * b) % p) + m * ((step * b) % p)) % p)) := by
            have hall : ∀ l : List Nat,
                l.all (fun m => A ((a + (j0 + m * step) * b) % p)) =
                l.all (fun m => A ((((a + j0 * b) % p) + m * ((step * b) % p)) % p)) := by
              intro l
              induction l with
              | nil => rfl
              | cons m ms ihm =>
                simp only [List.all_cons, ihm]
                congr 2
                rw [Nat.add_mod ((a + j0 * b) % p), Nat.mod_mod, Nat.mul_mod m, Nat.mod_mod,
                    ← Nat.mul_mod m, ← Nat.add_mod]
                congr 1
                grind
            exact hall (List.range k)
          simp only [hlist]
        have hrew :
            intFinSum (fun b => if 0 < b then intFinSum (fun a => if isIntervalKAP k (P_ab a b) j0 step = true then (1 : Int) else 0) p else 0) p =
            intFinSum (fun b => if 0 < b then intFinSum (fun x => if (List.range k).all (fun m => A ((x + m * ((step * b) % p)) % p)) = true then (1 : Int) else 0) p else 0) p := by
          apply intFinSum_congr p
          intro b hb
          by_cases hb0 : 0 < b
          · simp [hb0, hsh b hb]
          · simp [hb0]
        rw [hrew, hbiject step
              (fun d => intFinSum (fun x => if (List.range k).all (fun m => A ((x + m * d) % p)) = true then (1 : Int) else 0) p)
              hc.1 (by omega)]
        unfold orderedKAPCountZ
        rw [intFinSum_swap]
        apply intFinSum_congr p
        intro d _
        by_cases hd0 : 0 < d
        · simp [hd0]
        · simp [hd0, intFinSum_zero]
      · simp [hc, intFinSum_zero]
    rw [hLHS, hRHS] at hsum_ineq
    exact hsum_ineq

/-- Nonvacuity and exact tightness witness for `varnavides_supersaturation_prime` at
    `(p, k, L, r) = (5, 3, 3, 2)`: all hypotheses are jointly satisfied, and on `A = Z / 5 Z`
    both sides equal `20`. -/
theorem nonvacuity_varnavides_supersaturation_prime :
    ∃ (p k L r : Nat) (inv : Nat → Nat) (A : Nat → Bool),
      1 ≤ k ∧ L ≤ p ∧
      (∀ s, 0 < s → s < p → (s * inv s) % p = 1) ∧
      (∀ T : Nat → Bool, intervalKAPCount k L T = 0 → boolCard L T ≤ r) ∧
      ((p - 1 : Nat) : Int) * ((L : Int) * intFinSum (fun x => indInt (A x)) p - (r : Int) * (p : Int)) = 20 ∧
      C_AP k L * orderedKAPCountZ p k A = 20 := by
  let inv5 : Nat → Nat := fun s =>
    match s with
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | 4 => 4
    | _ => 0
  refine ⟨5, 3, 3, 2, inv5, fun _ => true, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro s hs1 hs2
    have hcases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    match hcases with
    | Or.inl h => subst h; simp [inv5]
    | Or.inr (Or.inl h) => subst h; simp [inv5]
    | Or.inr (Or.inr (Or.inl h)) => subst h; simp [inv5]
    | Or.inr (Or.inr (Or.inr h)) => subst h; simp [inv5]
  · intro T hT
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    unfold intervalKAPCount isIntervalKAP at hT
    unfold boolCard
    rw [hr3] at hT ⊢
    cases h0 : T 0 <;> cases h1 : T 1 <;> cases h2 : T 2 <;>
      simp [h0, h1, h2] at hT ⊢
  · decide
  · decide

end Erdos142.Box3CornersVarnavides
