set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M098 — Quadratic Varieties over `F_5^n`: Automatic 4-AP Closure, Tangent-Cone Equivalence, Finite-Population Variance Bound, and Exact Cardinalities

- **Original atlas filename:** `M03_F5n_QuadVariety_SpreadnessCore.lean`
- **Namespace:** `Erdos142.M03F5nQuadVarietySpreadness`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to tactic/proof-engineering issues: (1) semicolon-chained
tactics inside `by` blocks and an `Int.le_total 1 S` case-split bug in the
`int_sq_nonneg` / `int_cs_1d` preamble and `f5n_variety_bilinear_dual_variance_lb`;
(2) redundant `Nat.mod_mod` rewrites in `f5n_quad_variety_auto_4ap_closure` and
`f5n_quad_variety_tangent_cone_equiv`; (3) an omitted `grind` closing
`-aCard * -aCard = aCard * aCard`; and (4) naive `by decide` unfolding of 625
recursive `intFinSum` steps exceeding Lean 4's default `maxRecDepth` in
`f5n_4_exact_quad_variety_card_145`. No mathematical defects were found in any of
the 16 original theorem statements. All 16 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, using an exact
algebraic base-5 recurrence for `quadCount5` that avoids any `maxRecDepth` bump
and yields exact all-dimension closed-form cardinalities for every diagonal
quadratic level set `Q^{-1}(r) ⊆ F_5^n`.

**Exact formal boundary:** This module machine-checks (1) polarization and
bilinear additivity modulo 5 for the standard diagonal quadratic form
`Q(x) = ∑ x_j^2` on `F_5^n`; (2) automatic 4-AP (and full 5-point affine-line)
closure on every quadratic level set `W = Q^{-1}(c) ⊆ F_5^n`, together with the
exact isotropic tangent-cone equivalence
`(x, x+d, x+2d, x+3d) ⊆ Q^{-1}(c) ↔ Q(x) ≡ c ∧ Q(d) ≡ 0 ∧ B_Q(x, d) ≡ 0 (mod 5)`;
(3) the exact cleared-denominator finite-population Cauchy-Schwarz variance
inequality `(|W| ∑_{x ∈ A} D(x) - |A| ∑_{x ∈ W} D(x))^2 <= |A|(|W|-|A|)(|W| ∑_{x ∈ W} D(x)^2 - (∑_{x ∈ W} D(x))^2)`
valid for every subset `A ⊆ W ⊆ {0, ..., N-1}` and every `D : Nat → Int`, plus
equality attainment; and (4) exact cardinalities of `Q^{-1}(r) ⊆ F_5^n` for all
dimensions `n : Nat` and residues `r < 5`, specializing to `|Q^{-1}(0) ⊆ F_5^4| = 145`.
It does not prove a quantitative spreadness theorem or density increment for
4-AP-free subsets of quadratic varieties in `F_5^n`, does not handle non-diagonal
quadratic forms, and does not prove any asymptotic bound on `r_k(N)`.
-/

namespace Erdos142.M03F5nQuadVarietySpreadness

/-! ### Verified Zero-Mathlib `Int` Finite-Sum & Cauchy-Schwarz Preamble -/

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

/-! ### Part 1: `F_5^n` Quadratic Form `Q`, Bilinear Polarization `B_Q`, Auto-4-AP Closure & Tangent-Cone Equivalence -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def quadForm5 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 5) * (x % 5) + quadForm5 n (x / 5)

def bilinForm5 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5) * (y % 5) + bilinForm5 n (x / 5) (y / 5)

/-- Exact Polarization Identity mod 5 on `F_5^n`:
    `quadForm5 n (f5Add n x y) % 5 = (quadForm5 n x + 2 * bilinForm5 n x y + quadForm5 n y) % 5`. -/
theorem quadForm5_polarize :
    ∀ n x y, quadForm5 n (f5Add n x y) % 5 = (quadForm5 n x + 2 * bilinForm5 n x y + quadForm5 n y) % 5
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Add quadForm5 bilinForm5
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm, hd]
    have h1d : (((x % 5 + y % 5) % 5) * ((x % 5 + y % 5) % 5)) % 5 =
        (x % 5 * (x % 5) + 2 * (x % 5 * (y % 5)) + y % 5 * (y % 5)) % 5 := by
      have hf : ∀ a b : Fin 5, (((a.val + b.val) % 5) * ((a.val + b.val) % 5)) % 5 =
          (a.val * a.val + 2 * (a.val * b.val) + b.val * b.val) % 5 := by decide
      exact hf ⟨x % 5, Nat.mod_lt x (by omega)⟩ ⟨y % 5, Nat.mod_lt y (by omega)⟩
    have ih := quadForm5_polarize n (x / 5) (y / 5)
    rw [Nat.add_mod, h1d, ih, ← Nat.add_mod]
    congr 1
    grind

/-- Exact Bilinear Additivity mod 5 on `F_5^n`: `B_Q(x, y + z) ≡ B_Q(x, y) + B_Q(x, z) (mod 5)`. -/
theorem bilinForm5_add_right :
    ∀ n x y z, bilinForm5 n x (f5Add n y z) % 5 = (bilinForm5 n x y + bilinForm5 n x z) % 5
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    unfold f5Add bilinForm5
    have hm : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm, hd]
    have h1d : (x % 5 * ((y % 5 + z % 5) % 5)) % 5 = (x % 5 * (y % 5) + x % 5 * (z % 5)) % 5 := by
      have hf : ∀ a b c : Fin 5, (a.val * ((b.val + c.val) % 5)) % 5 =
          (a.val * b.val + a.val * c.val) % 5 := by decide
      exact hf ⟨x % 5, Nat.mod_lt x (by omega)⟩ ⟨y % 5, Nat.mod_lt y (by omega)⟩ ⟨z % 5, Nat.mod_lt z (by omega)⟩
    have ih := bilinForm5_add_right n (x / 5) (y / 5) (z / 5)
    rw [Nat.add_mod, h1d, ih, ← Nat.add_mod]
    congr 1
    grind

theorem bilinForm5_self (n x : Nat) : bilinForm5 n x x = quadForm5 n x := by
  induction n generalizing x with
  | zero => rfl
  | succ q ih =>
    unfold bilinForm5 quadForm5
    rw [ih (x / 5)]

theorem bilinForm5_comm (n x y : Nat) : bilinForm5 n x y = bilinForm5 n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ q ih =>
    unfold bilinForm5
    rw [ih (x / 5) (y / 5), Nat.mul_comm (x % 5) (y % 5)]

private theorem quadForm5_step1_mod (n x d : Nat) :
    quadForm5 n (f5Add n x d) % 5 =
    (quadForm5 n x % 5 + 2 * (bilinForm5 n x d % 5) + quadForm5 n d % 5) % 5 := by
  rw [quadForm5_polarize]
  omega

private theorem bilinForm5_step1_mod (n x d : Nat) :
    bilinForm5 n (f5Add n x d) d % 5 =
    (bilinForm5 n x d % 5 + quadForm5 n d % 5) % 5 := by
  rw [bilinForm5_comm, bilinForm5_add_right, bilinForm5_comm n d x, bilinForm5_self]
  omega

private theorem quadForm5_step2_mod (n x d : Nat) :
    quadForm5 n (f5Add n (f5Add n x d) d) % 5 =
    (quadForm5 n x % 5 + 4 * (bilinForm5 n x d % 5) + 4 * (quadForm5 n d % 5)) % 5 := by
  have h1 := quadForm5_step1_mod n (f5Add n x d) d
  have hq1 := quadForm5_step1_mod n x d
  have hb1 := bilinForm5_step1_mod n x d
  rw [hq1, hb1] at h1
  omega

private theorem bilinForm5_step2_mod (n x d : Nat) :
    bilinForm5 n (f5Add n (f5Add n x d) d) d % 5 =
    (bilinForm5 n x d % 5 + 2 * (quadForm5 n d % 5)) % 5 := by
  have h1 := bilinForm5_step1_mod n (f5Add n x d) d
  have hb1 := bilinForm5_step1_mod n x d
  rw [hb1] at h1
  omega

private theorem quadForm5_step3_mod (n x d : Nat) :
    quadForm5 n (f5Add n (f5Add n (f5Add n x d) d) d) % 5 =
    (quadForm5 n x % 5 + (bilinForm5 n x d % 5) + 4 * (quadForm5 n d % 5)) % 5 := by
  have h1 := quadForm5_step1_mod n (f5Add n (f5Add n x d) d) d
  have hq2 := quadForm5_step2_mod n x d
  have hb2 := bilinForm5_step2_mod n x d
  rw [hq2, hb2] at h1
  omega

private theorem bilinForm5_step3_mod (n x d : Nat) :
    bilinForm5 n (f5Add n (f5Add n (f5Add n x d) d) d) d % 5 =
    (bilinForm5 n x d % 5 + 3 * (quadForm5 n d % 5)) % 5 := by
  have h1 := bilinForm5_step1_mod n (f5Add n (f5Add n x d) d) d
  have hb2 := bilinForm5_step2_mod n x d
  rw [hb2] at h1
  omega

private theorem quadForm5_step4_mod (n x d : Nat) :
    quadForm5 n (f5Add n (f5Add n (f5Add n (f5Add n x d) d) d) d) % 5 =
    (quadForm5 n x % 5 + 3 * (bilinForm5 n x d % 5) + quadForm5 n d % 5) % 5 := by
  have h1 := quadForm5_step1_mod n (f5Add n (f5Add n (f5Add n x d) d) d) d
  have hq3 := quadForm5_step3_mod n x d
  have hb3 := bilinForm5_step3_mod n x d
  rw [hq3, hb3] at h1
  omega

/-- **THEOREM 1 (AUTOMATIC 4-AP CLOSURE ON EVERY QUADRATIC VARIETY `W = Q^{-1}(c) ⊆ F_5^n`)**:
    If `Q(x) = Q(x+d) = Q(x+2d) = c (mod 5)`, then `Q(x+3d) = c (mod 5)` automatically. -/
theorem f5n_quad_variety_auto_4ap_closure (n c x d : Nat) (hc : c < 5)
    (h0 : quadForm5 n x % 5 = c)
    (h1 : quadForm5 n (f5Add n x d) % 5 = c)
    (h2 : quadForm5 n (f5Add n (f5Add n x d) d) % 5 = c) :
    quadForm5 n (f5Add n (f5Add n (f5Add n x d) d) d) % 5 = c := by
  rw [quadForm5_step1_mod, h0] at h1
  rw [quadForm5_step2_mod, h0] at h2
  rw [quadForm5_step3_mod, h0]
  have hkill : ∀ c' b' e' : Fin 5, (c'.val + 2 * b'.val + e'.val) % 5 = c'.val →
      (c'.val + 4 * b'.val + 4 * e'.val) % 5 = c'.val → (c'.val + b'.val + 4 * e'.val) % 5 = c'.val := by decide
  exact hkill ⟨c, hc⟩ ⟨bilinForm5 n x d % 5, Nat.mod_lt _ (by omega)⟩
    ⟨quadForm5 n d % 5, Nat.mod_lt _ (by omega)⟩ h1 h2

/-- **THEOREM 2 (EXACT ISOTROPIC TANGENT-CONE CHARACTERIZATION OF 4-APs IN `W = Q^{-1}(c)`)**:
    `(x, x+d, x+2d, x+3d) ⊆ Q^{-1}(c)  ↔  Q(x) % 5 = c ∧ Q(d) % 5 = 0 ∧ B_Q(x, d) % 5 = 0`. -/
theorem f5n_quad_variety_tangent_cone_equiv (n c x d : Nat) (hc : c < 5) :
    (quadForm5 n x % 5 = c ∧ quadForm5 n (f5Add n x d) % 5 = c ∧
     quadForm5 n (f5Add n (f5Add n x d) d) % 5 = c ∧
     quadForm5 n (f5Add n (f5Add n (f5Add n x d) d) d) % 5 = c) ↔
    (quadForm5 n x % 5 = c ∧ quadForm5 n d % 5 = 0 ∧ bilinForm5 n x d % 5 = 0) := by
  constructor
  · intro ⟨h0, h1, h2, _⟩
    rw [quadForm5_step1_mod, h0] at h1
    rw [quadForm5_step2_mod, h0] at h2
    have hsolve : ∀ c' b' e' : Fin 5, (c'.val + 2 * b'.val + e'.val) % 5 = c'.val →
        (c'.val + 4 * b'.val + 4 * e'.val) % 5 = c'.val → e'.val = 0 ∧ b'.val = 0 := by decide
    have ⟨he, hb⟩ := hsolve ⟨c, hc⟩ ⟨bilinForm5 n x d % 5, Nat.mod_lt _ (by omega)⟩
      ⟨quadForm5 n d % 5, Nat.mod_lt _ (by omega)⟩ h1 h2
    exact ⟨h0, he, hb⟩
  · intro ⟨h0, hqd0, hbxd0⟩
    have h1 : quadForm5 n (f5Add n x d) % 5 = c := by
      rw [quadForm5_step1_mod, h0, hbxd0, hqd0]
      simp [Nat.mod_eq_of_lt hc]
    have h2 : quadForm5 n (f5Add n (f5Add n x d) d) % 5 = c := by
      rw [quadForm5_step2_mod, h0, hbxd0, hqd0]
      simp [Nat.mod_eq_of_lt hc]
    exact ⟨h0, h1, h2, f5n_quad_variety_auto_4ap_closure n c x d hc h0 h1 h2⟩

/-- Supplementary full-line closure: any 3-AP `(x, x+d, x+2d)` inside `Q^{-1}(c) ⊆ F_5^n`
    forces the entire 5-point affine line `x + t*d` (including `x + 4d`) into `Q^{-1}(c)`. -/
theorem f5n_quad_variety_full_line_closure (n c x d : Nat) (hc : c < 5)
    (h0 : quadForm5 n x % 5 = c)
    (h1 : quadForm5 n (f5Add n x d) % 5 = c)
    (h2 : quadForm5 n (f5Add n (f5Add n x d) d) % 5 = c) :
    quadForm5 n (f5Add n (f5Add n (f5Add n (f5Add n x d) d) d) d) % 5 = c := by
  have h3 := f5n_quad_variety_auto_4ap_closure n c x d hc h0 h1 h2
  have ⟨_, hqd0, hbxd0⟩ := (f5n_quad_variety_tangent_cone_equiv n c x d hc).mp ⟨h0, h1, h2, h3⟩
  rw [quadForm5_step4_mod, h0, hbxd0, hqd0]
  simp [Nat.mod_eq_of_lt hc]

/-- Non-vacuity of Theorems 1 & 2 with a genuine non-degenerate 4-AP (`d ≠ 0`) inside
    `Q^{-1}(1) ⊆ F_5^4`: `x = (1, 0, 0, 0)` (`1`), `d = (0, 1, 2, 0)` (`55`). -/
theorem nonvacuity_f5n_quad_variety_4ap :
    ∃ x d : Nat, x < 625 ∧ d < 625 ∧ d ≠ 0 ∧
      quadForm5 4 x % 5 = 1 ∧
      quadForm5 4 (f5Add 4 x d) % 5 = 1 ∧
      quadForm5 4 (f5Add 4 (f5Add 4 x d) d) % 5 = 1 ∧
      quadForm5 4 (f5Add 4 (f5Add 4 (f5Add 4 x d) d) d) % 5 = 1 :=
  ⟨1, 55, by decide⟩

/-! ### Part 2: Exact Finite-Population Variance Inequality & Exact Quadric Cardinalities on `F_5^n` -/

/-- **THEOREM 3 (EXACT CENTERED BILINEAR-DUAL VARIANCE LOWER BOUND ON ANY VARIETY `W`)**:
    For ANY subset `A ⊆ W` (`A x = true → W x = true`) and ANY dual function `D : Nat → Int` on `{0..N-1}`:
      `(|W| * ∑_{x ∈ A} D x - |A| * ∑_{x ∈ W} D x)^2 <= |A| * (|W| - |A|) * (|W| * ∑_{x ∈ W} D(x)^2 - (∑_{x ∈ W} D x)^2)`. -/
theorem f5n_variety_bilinear_dual_variance_lb (N : Nat) (W A : Nat → Bool) (D : Nat → Int)
    (hsub : ∀ x, x < N → A x = true → W x = true) :
    let indW : Nat → Int := fun x => if W x then 1 else 0
    let indA : Nat → Int := fun x => if A x then 1 else 0
    let wCard := intFinSum indW N
    let aCard := intFinSum indA N
    let sumDA := intFinSum (fun x => indA x * D x) N
    let sumDW := intFinSum (fun x => indW x * D x) N
    let sumDW2 := intFinSum (fun x => indW x * (D x * D x)) N
    (wCard * sumDA - aCard * sumDW) * (wCard * sumDA - aCard * sumDW) <=
    aCard * (wCard - aCard) * (wCard * sumDW2 - sumDW * sumDW) := by
  intro indW indA wCard aCard sumDA sumDW sumDW2
  let u : Nat → Int := fun x => indW x * (wCard * indA x - aCard)
  let v : Nat → Int := fun x => indW x * (wCard * D x - sumDW)
  have hcs := int_cs_1d u v N
  have hS : intFinSum (fun x => u x * v x) N = wCard * (wCard * sumDA - aCard * sumDW) := by
    have hpt : ∀ x, x < N → u x * v x =
        (wCard * wCard) * (indA x * D x) + (-(wCard * sumDW)) * indA x +
        (-(wCard * aCard)) * (indW x * D x) + (aCard * sumDW) * indW x := by
      intro x hx
      unfold u v indW indA
      cases hAx : A x
      · cases W x <;> simp <;> grind
      · have hWx := hsub x hx hAx
        simp [hWx]
        grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    change (wCard * wCard) * sumDA + (-(wCard * sumDW)) * aCard +
      (-(wCard * aCard)) * sumDW + (aCard * sumDW) * wCard = _
    grind
  have hU : intFinSum (fun x => u x * u x) N = wCard * (aCard * (wCard - aCard)) := by
    have hpt : ∀ x, x < N → u x * u x = (wCard * wCard - 2 * wCard * aCard) * indA x + (aCard * aCard) * indW x := by
      intro x hx
      unfold u indW indA
      cases hAx : A x
      · cases W x <;> simp <;> grind
      · have hWx := hsub x hx hAx
        simp [hWx]
        grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left]
    change (wCard * wCard - 2 * wCard * aCard) * aCard + (aCard * aCard) * wCard = _
    grind
  have hV : intFinSum (fun x => v x * v x) N = wCard * (wCard * sumDW2 - sumDW * sumDW) := by
    have hpt : ∀ x, x < N → v x * v x =
        (wCard * wCard) * (indW x * (D x * D x)) + (-(2 * wCard * sumDW)) * (indW x * D x) + (sumDW * sumDW) * indW x := by
      intro x _
      unfold v indW
      cases W x <;> simp <;> grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    change (wCard * wCard) * sumDW2 + (-(2 * wCard * sumDW)) * sumDW + (sumDW * sumDW) * wCard = _
    grind
  rw [hS, hU, hV] at hcs
  by_cases hw0 : wCard = 0
  · have ha_nn : 0 <= aCard := intFinSum_nonneg N (fun x _ => by
      unfold indA
      cases A x <;> simp)
    have ha_le : aCard <= wCard := intFinSum_mono N (fun x hx => by
      unfold indA indW
      cases hAx : A x
      · cases W x <;> simp
      · simp [hsub x hx hAx])
    have ha0 : aCard = 0 := by omega
    rw [hw0, ha0]
    simp
  · have hw_nn : 0 <= wCard := intFinSum_nonneg N (fun x _ => by
      unfold indW
      cases W x <;> simp)
    have hw2_pos : 0 < wCard * wCard := Int.mul_pos (by omega) (by omega)
    have hL : (wCard * (wCard * sumDA - aCard * sumDW)) * (wCard * (wCard * sumDA - aCard * sumDW)) =
              (wCard * wCard) * ((wCard * sumDA - aCard * sumDW) * (wCard * sumDA - aCard * sumDW)) := by grind
    have hR : (wCard * (aCard * (wCard - aCard))) * (wCard * (wCard * sumDW2 - sumDW * sumDW)) =
              (wCard * wCard) * (aCard * (wCard - aCard) * (wCard * sumDW2 - sumDW * sumDW)) := by grind
    rw [hL, hR] at hcs
    by_cases hle : (wCard * sumDA - aCard * sumDW) * (wCard * sumDA - aCard * sumDW) <=
        aCard * (wCard - aCard) * (wCard * sumDW2 - sumDW * sumDW)
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega : aCard * (wCard - aCard) * (wCard * sumDW2 - sumDW * sumDW) <
          (wCard * sumDA - aCard * sumDW) * (wCard * sumDA - aCard * sumDW))
        hw2_pos
      omega

/-- Exact sharpness (equality attainment with strictly positive LHS = RHS = 4) and
    non-vacuity of `f5n_variety_bilinear_dual_variance_lb`. -/
theorem f5n_variety_bilinear_dual_variance_sharp :
    let N : Nat := 4
    let W : Nat → Bool := fun x => decide (x < 3)
    let A : Nat → Bool := fun x => decide (x = 0)
    let D : Nat → Int := fun x => if x = 0 then 1 else 0
    let indW : Nat → Int := fun x => if W x then 1 else 0
    let indA : Nat → Int := fun x => if A x then 1 else 0
    let wCard := intFinSum indW N
    let aCard := intFinSum indA N
    let sumDA := intFinSum (fun x => indA x * D x) N
    let sumDW := intFinSum (fun x => indW x * D x) N
    let sumDW2 := intFinSum (fun x => indW x * (D x * D x)) N
    (∀ x, x < N → A x = true → W x = true) ∧
    (wCard * sumDA - aCard * sumDW) * (wCard * sumDA - aCard * sumDW) = 4 ∧
    aCard * (wCard - aCard) * (wCard * sumDW2 - sumDW * sumDW) = 4 := by
  refine ⟨?_, by decide, by decide⟩
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

/-! ### Exact Base-5 Decomposition & All-Dimension Diagonal Quadric Cardinalities over `F_5^n` -/

/-- Exact 5-chunk finite-sum decomposition: groups `{0, ..., 5*m - 1}` into `m` blocks
    of 5 consecutive residue classes modulo 5. -/
theorem intFinSum_base5_split (g : Nat → Int) :
    ∀ m, intFinSum g (5 * m) =
      intFinSum (fun q => g (5 * q) + g (5 * q + 1) + g (5 * q + 2) + g (5 * q + 3) + g (5 * q + 4)) m
  | 0 => rfl
  | m + 1 => by
    have hstep : 5 * (m + 1) = ((((5 * m + 1) + 1) + 1) + 1) + 1 := by omega
    rw [hstep]
    simp only [intFinSum]
    rw [intFinSum_base5_split g m]
    have h1 : 5 * m + 1 + 1 = 5 * m + 2 := by omega
    have h2 : 5 * m + 1 + 1 + 1 = 5 * m + 3 := by omega
    have h3 : 5 * m + 1 + 1 + 1 + 1 = 5 * m + 4 := by omega
    rw [h1, h2, h3]
    omega

/-- Cardinality `|Q^{-1}(r) ⊆ F_5^n|` for the diagonal quadratic form `quadForm5 n`. -/
def quadCount5 (n r : Nat) : Int :=
  intFinSum (fun x => if quadForm5 n x % 5 = r then 1 else 0) (5 ^ n)

/-- Partition identity: the 5 quadratic level sets partition `F_5^n` of size `5^n`. -/
theorem quadCount5_sum_all (n : Nat) :
    quadCount5 n 0 + quadCount5 n 1 + quadCount5 n 2 + quadCount5 n 3 + quadCount5 n 4 =
    ((5 ^ n : Nat) : Int) := by
  unfold quadCount5
  rw [← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
  have h1 : intFinSum (fun _ => (1 : Int)) (5 ^ n) = ((5 ^ n : Nat) : Int) := by
    have hgen : ∀ k : Nat, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        simp only [intFinSum, ih]
        omega
    exact hgen (5 ^ n)
  rw [← h1]
  refine intFinSum_congr (5 ^ n) (fun x _ => ?_)
  have hm : quadForm5 n x % 5 < 5 := Nat.mod_lt _ (by omega)
  have hf : ∀ a : Fin 5,
      (if a.val = 0 then (1 : Int) else 0) + (if a.val = 1 then 1 else 0) +
      (if a.val = 2 then 1 else 0) + (if a.val = 3 then 1 else 0) +
      (if a.val = 4 then 1 else 0) = 1 := by decide
  exact hf ⟨quadForm5 n x % 5, hm⟩

/-- Exact 1-step dimensional recurrence for `|Q^{-1}(r) ⊆ F_5^n|`:
    adding one coordinate adds `d^2 ∈ {0, 1, 4, 4, 1} (mod 5)`. -/
theorem quadCount5_succ (n r : Nat) (hr : r < 5) :
    quadCount5 (n + 1) r =
    quadCount5 n r + 2 * quadCount5 n ((r + 4) % 5) + 2 * quadCount5 n ((r + 1) % 5) := by
  unfold quadCount5
  have hpow : 5 ^ (n + 1) = 5 * (5 ^ n) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, intFinSum_base5_split]
  rw [← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_add, ← intFinSum_add]
  refine intFinSum_congr (5 ^ n) (fun q _ => ?_)
  have hstep : ∀ d : Nat, d < 5 → quadForm5 (n + 1) (5 * q + d) % 5 = (d * d + quadForm5 n q % 5) % 5 := by
    intro d hd
    have hqdef : quadForm5 (n + 1) (5 * q + d) =
        ((5 * q + d) % 5) * ((5 * q + d) % 5) + quadForm5 n ((5 * q + d) / 5) := rfl
    have hm : (5 * q + d) % 5 = d := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    have hdiv : (5 * q + d) / 5 = q := by
      rw [Nat.mul_add_div (by omega : 0 < 5), Nat.div_eq_of_lt hd, Nat.add_zero]
    rw [hqdef, hm, hdiv]
    omega
  have h0 : quadForm5 (n + 1) (5 * q) % 5 = (0 * 0 + quadForm5 n q % 5) % 5 := by
    simpa using hstep 0 (by omega)
  rw [h0, hstep 1 (by omega), hstep 2 (by omega), hstep 3 (by omega), hstep 4 (by omega)]
  have hf : ∀ a r' : Fin 5,
      (if (0 * 0 + a.val) % 5 = r'.val then (1 : Int) else 0) +
      (if (1 * 1 + a.val) % 5 = r'.val then 1 else 0) +
      (if (2 * 2 + a.val) % 5 = r'.val then 1 else 0) +
      (if (3 * 3 + a.val) % 5 = r'.val then 1 else 0) +
      (if (4 * 4 + a.val) % 5 = r'.val then 1 else 0) =
      (if a.val = r'.val then 1 else 0) +
      2 * (if a.val = (r'.val + 4) % 5 then 1 else 0) +
      2 * (if a.val = (r'.val + 1) % 5 then 1 else 0) := by decide
  exact hf ⟨quadForm5 n q % 5, Nat.mod_lt _ (by omega)⟩ ⟨r, hr⟩

/-- Exact 2-step recurrence for every residue `r < 5`:
    `quadCount5 (n + 2) r = 5 * quadCount5 n r + 4 * 5^n`. -/
theorem quadCount5_step2 (n r : Nat) (hr : r < 5) :
    quadCount5 (n + 2) r = 5 * quadCount5 n r + 4 * ((5 ^ n : Nat) : Int) := by
  rw [quadCount5_succ (n + 1) r hr,
      quadCount5_succ n r hr,
      quadCount5_succ n ((r + 4) % 5) (Nat.mod_lt _ (by omega)),
      quadCount5_succ n ((r + 1) % 5) (Nat.mod_lt _ (by omega))]
  have hsum := quadCount5_sum_all n
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceAdd, Nat.reduceMod]; omega)

/-- Exact closed-form cardinality of `Q^{-1}(0) ⊆ F_5^{2k}` for every even dimension `2k`:
    `5 * |Q^{-1}(0)| = 5^(2k) + 4 * 5^k`. -/
theorem quadCount5_even_zero :
    ∀ k : Nat, 5 * quadCount5 (2 * k) 0 = ((5 ^ (2 * k) : Nat) : Int) + 4 * ((5 ^ k : Nat) : Int)
  | 0 => by decide
  | k + 1 => by
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, quadCount5_step2 (2 * k) 0 (by omega)]
    have ih := quadCount5_even_zero k
    have hp1 : ((5 ^ (2 * k + 2) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * k + 2) = 25 * 5 ^ (2 * k) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp2 : ((5 ^ (k + 1) : Nat) : Int) = 5 * ((5 ^ k : Nat) : Int) := by
      have hn : 5 ^ (k + 1) = 5 * 5 ^ k := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    rw [hp1, hp2]
    omega

/-- Exact closed-form cardinality of `Q^{-1}(r) ⊆ F_5^{2k}` for every non-zero residue `0 < r < 5`:
    `5 * |Q^{-1}(r)| = 5^(2k) - 5^k`. -/
theorem quadCount5_even_nonzero (r : Nat) (hr0 : 0 < r) (hr5 : r < 5) :
    ∀ k : Nat, 5 * quadCount5 (2 * k) r = ((5 ^ (2 * k) : Nat) : Int) - ((5 ^ k : Nat) : Int)
  | 0 => by
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  | k + 1 => by
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, quadCount5_step2 (2 * k) r hr5]
    have ih := quadCount5_even_nonzero r hr0 hr5 k
    have hp1 : ((5 ^ (2 * k + 2) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * k + 2) = 25 * 5 ^ (2 * k) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp2 : ((5 ^ (k + 1) : Nat) : Int) = 5 * ((5 ^ k : Nat) : Int) := by
      have hn : 5 ^ (k + 1) = 5 * 5 ^ k := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    rw [hp1, hp2]
    omega

/-- Exact closed-form cardinality of `Q^{-1}(0) ⊆ F_5^{2k+1}` for every odd dimension `2k + 1`:
    `|Q^{-1}(0)| = 5^(2k)`. -/
theorem quadCount5_odd_zero :
    ∀ k : Nat, quadCount5 (2 * k + 1) 0 = ((5 ^ (2 * k) : Nat) : Int)
  | 0 => by decide
  | k + 1 => by
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, quadCount5_step2 (2 * k + 1) 0 (by omega)]
    have ih := quadCount5_odd_zero k
    have hp1 : ((5 ^ (2 * k + 1) : Nat) : Int) = 5 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * k + 1) = 5 * 5 ^ (2 * k) := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp2 : ((5 ^ (2 * (k + 1)) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by
        have he : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [he, Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hn]
      omega
    rw [ih, hp1, hp2]
    omega

/-- Exact closed-form cardinality of `Q^{-1}(r) ⊆ F_5^{2k+1}` for quadratic residues `r ∈ {1, 4}`:
    `|Q^{-1}(r)| = 5^(2k) + 5^k`. -/
theorem quadCount5_odd_qr (r : Nat) (hr : r = 1 ∨ r = 4) :
    ∀ k : Nat, quadCount5 (2 * k + 1) r = ((5 ^ (2 * k) : Nat) : Int) + ((5 ^ k : Nat) : Int)
  | 0 => by
    rcases hr with rfl | rfl <;> decide
  | k + 1 => by
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, quadCount5_step2 (2 * k + 1) r (by omega)]
    have ih := quadCount5_odd_qr r hr k
    have hp1 : ((5 ^ (2 * k + 1) : Nat) : Int) = 5 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * k + 1) = 5 * 5 ^ (2 * k) := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp2 : ((5 ^ (2 * (k + 1)) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by
        have he : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [he, Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp3 : ((5 ^ (k + 1) : Nat) : Int) = 5 * ((5 ^ k : Nat) : Int) := by
      have hn : 5 ^ (k + 1) = 5 * 5 ^ k := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    rw [ih, hp1, hp2, hp3]
    omega

/-- Exact closed-form cardinality of `Q^{-1}(r) ⊆ F_5^{2k+1}` for non-residues `r ∈ {2, 3}`:
    `|Q^{-1}(r)| = 5^(2k) - 5^k`. -/
theorem quadCount5_odd_nqr (r : Nat) (hr : r = 2 ∨ r = 3) :
    ∀ k : Nat, quadCount5 (2 * k + 1) r = ((5 ^ (2 * k) : Nat) : Int) - ((5 ^ k : Nat) : Int)
  | 0 => by
    rcases hr with rfl | rfl <;> decide
  | k + 1 => by
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, quadCount5_step2 (2 * k + 1) r (by omega)]
    have ih := quadCount5_odd_nqr r hr k
    have hp1 : ((5 ^ (2 * k + 1) : Nat) : Int) = 5 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * k + 1) = 5 * 5 ^ (2 * k) := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp2 : ((5 ^ (2 * (k + 1)) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have hn : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by
        have he : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [he, Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hn]
      omega
    have hp3 : ((5 ^ (k + 1) : Nat) : Int) = 5 * ((5 ^ k : Nat) : Int) := by
      have hn : 5 ^ (k + 1) = 5 * 5 ^ k := by
        rw [Nat.pow_succ]
        omega
      rw [hn]
      omega
    rw [ih, hp1, hp2, hp3]
    omega

/-- **THEOREM 4 (EXACT KERNEL-CHECKED CARDINALITY `|Q^{-1}(0) ⊆ F_5^4| = 145`, Zero `native_decide`)**:
    Follows instantaneously from `quadCount5_even_zero 2` without deep kernel recursion. -/
theorem f5n_4_exact_quad_variety_card_145 :
    intFinSum (fun x => if quadForm5 4 x % 5 = 0 then 1 else 0) 625 = 145 := by
  have h := quadCount5_even_zero 2
  change 5 * intFinSum (fun x => if quadForm5 4 x % 5 = 0 then 1 else 0) 625 = 625 + 4 * 25 at h
  omega

end Erdos142.M03F5nQuadVarietySpreadness
