set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M047 — Exact Killer-C Quadratic Variety Collapse and 3/4/5-AP Counting on `F_7^n`

- **Original atlas filename:** `F7_KillerC_QuadVariety_Counting.lean`
- **Namespace:** `Erdos142.F7KillerCQuadVariety`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to Lean 4 tactic-layout and rewrite issues (single-line `;` chaining
inside `by` blocks in `int_sq_nonneg`, `tr_mul_conj_sq_le`, `zetaPow_conj`, and
`c7FinSum_base7_split`; the `Int.le_total 1 T` edge case in `tr_mul_conj_sq_le`;
`let`-binding elaboration in `int_sum_sq_le_mul_sum_sq`; `c7FinSum_swap` zero-case
simplification; brittle `Nat.add_mod`/`Nat.mul_mod` rewrite patterns in
`diagQuad7_add_scale` and `Sn_quad_prod_norm_le`; higher-order unification of
`hsplit3` and constant-sum induction/coercion in `f7_quadLevel_killerC_counting_T3`;
and `S1_prod_norm_fin` hitting the default 200,000-heartbeat `whnf` limit under naive
2,401-case `decide`). No mathematical defects were found in any of the 47 original
theorem statements. All 47 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, replacing the 2,401-case `decide` in
`S1_prod_norm_fin` with a conceptual algebraic completion-of-the-square proof over
`F_7` backed only by a 7-case 1D Gauss sum check `G1_quad_mul_conj_fin`. Four
supplementary theorems are also included: general affine-line extension
(`f7_quadLevel_ap3_extends_all_c`), all-dimension hypothesis non-vacuity
(`nonvacuity_f7_quadLevel_killerC`), exact equality attainment at `n = 0, r = 0`
(`f7_quadLevel_killerC_sharp_n0`), and positivity of `T3`, `T4`, and `T5` for every
`n >= 6` (`f7_quadLevel_killerC_T5_pos_ge6`).

**Exact formal boundary:** This module machine-checks (1) the exact ring `Z[ζ_7]`,
its trace Cauchy–Schwarz inequality `tr(u * conj v)^2 <= 4 * galoisNorm u * galoisNorm v`,
and finite-sum / base-7 splitting infrastructure; (2) the exact quadratic level-set
collapse identity `T3_quad7 = T4_quad7 = T5_quad7 = algCount_quad7` on
`W_r = {x ∈ F_7^n : Q_n(x) = r}` for arbitrary diagonal quadratics `Q_n` (and
extension of every 3-AP in `W_r` to every scalar multiple `x + c·d`); (3) the exact
2-variable quadratic Gauss sum product-norm dichotomy (`|S_1|^2 ∈ {49, 343}`) and
n-dimensional bound `|S_n|^2 <= 7^(3n)` for all nondegenerate diagonal quadratics
`Q_n` on `F_7^n`; and (4) the quantitative counting bounds
`(343 * T_k - 7^(2n))^2 <= 342^2 * 7^(3n)` for `k ∈ {3, 4, 5}`, together with
positivity for `n >= 6` and tightness at `n = 0`. It does not re-prove the
individual level-set cardinality bound `|W_r| = 7^(n-1) + O(7^(n/2))` (which
underlies the heuristic `7×` 4-AP and `49×` 5-AP excess comparison against a random
set of density `1/7`), non-diagonal quadratic forms, Gowers `U^3`/`U^4` inverse
theory, or any asymptotic bound on `r_k(N)`.
-/

namespace Erdos142.F7KillerCQuadVariety

/-! ### Part 1: Exact `Z[ζ_7]` Ring, Trace CS & Finite Sums -/

structure Cyc7 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  deriving DecidableEq

namespace Cyc7

def zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0⟩
def one  : Cyc7 := ⟨1, 0, 0, 0, 0, 0⟩
def z1   : Cyc7 := ⟨0, 1, 0, 0, 0, 0⟩
def z2   : Cyc7 := ⟨0, 0, 1, 0, 0, 0⟩
def z3   : Cyc7 := ⟨0, 0, 0, 1, 0, 0⟩
def z4   : Cyc7 := ⟨0, 0, 0, 0, 1, 0⟩
def z5   : Cyc7 := ⟨0, 0, 0, 0, 0, 1⟩
def z6   : Cyc7 := ⟨-1, -1, -1, -1, -1, -1⟩
def ofInt (c : Int) : Cyc7 := ⟨c, 0, 0, 0, 0, 0⟩

def add (u v : Cyc7) : Cyc7 :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3, u.a4 + v.a4, u.a5 + v.a5⟩

def smul (c : Int) (u : Cyc7) : Cyc7 :=
  ⟨c * u.a0, c * u.a1, c * u.a2, c * u.a3, c * u.a4, c * u.a5⟩

def mul (u v : Cyc7) : Cyc7 :=
  let c0  := u.a0 * v.a0
  let c1  := u.a0 * v.a1 + u.a1 * v.a0
  let c2  := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3  := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4  := u.a0 * v.a4 + u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1 + u.a4 * v.a0
  let c5  := u.a0 * v.a5 + u.a1 * v.a4 + u.a2 * v.a3 + u.a3 * v.a2 + u.a4 * v.a1 + u.a5 * v.a0
  let c6  := u.a1 * v.a5 + u.a2 * v.a4 + u.a3 * v.a3 + u.a4 * v.a2 + u.a5 * v.a1
  let c7  := u.a2 * v.a5 + u.a3 * v.a4 + u.a4 * v.a3 + u.a5 * v.a2
  let c8  := u.a3 * v.a5 + u.a4 * v.a4 + u.a5 * v.a3
  let c9  := u.a4 * v.a5 + u.a5 * v.a4
  let c10 := u.a5 * v.a5
  ⟨c0 + c7 - c6, c1 + c8 - c6, c2 + c9 - c6, c3 + c10 - c6, c4 - c6, c5 - c6⟩

def conj (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a1, -u.a1, u.a5 - u.a1, u.a4 - u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

def tr (u : Cyc7) : Int := 6 * u.a0 - u.a1 - u.a2 - u.a3 - u.a4 - u.a5

def galoisNorm (u : Cyc7) : Int := let p := mul u (conj u); 3 * p.a0 - p.a2 - p.a3

theorem add_zero (u : Cyc7) : add u zero = u := by cases u; simp [add, zero]
theorem zero_add (u : Cyc7) : add zero u = u := by cases u; simp [add, zero]

private theorem add_comm (u v : Cyc7) : add u v = add v u := by
  cases u; cases v; simp [add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem add_assoc (u v w : Cyc7) : add (add u v) w = add u (add v w) := by
  cases u; cases v; cases w; simp [add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_zero (u : Cyc7) : mul u zero = zero := by cases u; simp [mul, zero]
theorem zero_mul (u : Cyc7) : mul zero u = zero := by cases u; simp [mul, zero]
theorem mul_one (u : Cyc7) : mul u one = u := by cases u; simp [mul, one]
theorem one_mul (u : Cyc7) : mul one u = u := by cases u; simp [mul, one]

theorem mul_comm (u v : Cyc7) : mul u v = mul v u := by
  cases u; cases v; simp [mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc7) : mul (mul u v) w = mul u (mul v w) := by
  cases u; cases v; cases w; simp [mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc7) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc7) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem tr_add (u v : Cyc7) : tr (add u v) = tr u + tr v := by
  cases u; cases v; simp [tr, add]; omega

private theorem mul_ofInt (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  simp [mul, ofInt]

private theorem conj_ofInt (a : Int) : conj (ofInt a) = ofInt a := by
  simp [conj, ofInt]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem galoisNorm_nonneg (u : Cyc7) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 a5 =>
    have s01 := int_sq_nonneg (a0 - a1)
    have s02 := int_sq_nonneg (a0 - a2)
    have s03 := int_sq_nonneg (a0 - a3)
    have s04 := int_sq_nonneg (a0 - a4)
    have s05 := int_sq_nonneg (a0 - a5)
    have s12 := int_sq_nonneg (a1 - a2)
    have s13 := int_sq_nonneg (a1 - a3)
    have s14 := int_sq_nonneg (a1 - a4)
    have s15 := int_sq_nonneg (a1 - a5)
    have s23 := int_sq_nonneg (a2 - a3)
    have s24 := int_sq_nonneg (a2 - a4)
    have s25 := int_sq_nonneg (a2 - a5)
    have s34 := int_sq_nonneg (a3 - a4)
    have s35 := int_sq_nonneg (a3 - a5)
    have s45 := int_sq_nonneg (a4 - a5)
    have s0 := int_sq_nonneg a0
    have s1 := int_sq_nonneg a1
    have s2 := int_sq_nonneg a2
    have s3 := int_sq_nonneg a3
    have s4 := int_sq_nonneg a4
    have s5 := int_sq_nonneg a5
    have hid : 2 * galoisNorm ⟨a0, a1, a2, a3, a4, a5⟩ =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5) + (a1 - a2) * (a1 - a2) +
        (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) + (a1 - a5) * (a1 - a5) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5) +
        (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) + (a4 - a5) * (a4 - a5) +
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 := by
      unfold galoisNorm mul conj
      dsimp only
      grind
    omega

theorem galoisNorm_lincomb (a b : Int) (u v : Cyc7) :
    galoisNorm (add (smul a u) (smul b v)) =
      (a * a) * galoisNorm u + (a * b) * tr (mul u (conj v)) + (b * b) * galoisNorm v := by
  cases u; cases v; unfold galoisNorm tr add smul mul conj; dsimp only; grind

theorem tr_mul_conj_sq_le (u v : Cyc7) :
    tr (mul u (conj v)) * tr (mul u (conj v)) <= 4 * galoisNorm u * galoisNorm v := by
  let A := galoisNorm u
  let B := galoisNorm v
  let T := tr (mul u (conj v))
  have hA : 0 <= A := galoisNorm_nonneg u
  have hB : 0 <= B := galoisNorm_nonneg v
  by_cases hB0 : B = 0
  · have hq := galoisNorm_nonneg (add (smul 1 u) (smul (-(A + 1) * T) v))
    rw [galoisNorm_lincomb] at hq
    change 0 <= (1 * 1) * A + (1 * (-(A + 1) * T)) * T +
      ((-(A + 1) * T) * (-(A + 1) * T)) * B at hq
    rw [hB0, Int.mul_zero, Int.add_zero] at hq
    have hT0 : T = 0 := by
      by_cases hnz : T = 0
      · exact hnz
      · have hsq : 1 <= T * T := by
          match Int.le_total 0 T with
          | Or.inl h =>
            have h1t : 1 <= T := by omega
            have hmul := Int.mul_le_mul h1t h1t (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -T := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-T) * (-T) = T * T := by grind
            omega
        have hm := Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 <= A + 1)
        have hre : 1 * (-(A + 1) * T) * T = -((A + 1) * (T * T)) := by grind
        omega
    change T * T <= 4 * A * B
    rw [hT0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have hq := galoisNorm_nonneg (add (smul (2 * B) u) (smul (-T) v))
    rw [galoisNorm_lincomb] at hq
    change 0 <= ((2 * B) * (2 * B)) * A + ((2 * B) * (-T)) * T + ((-T) * (-T)) * B at hq
    have hid : ((2 * B) * (2 * B)) * A + ((2 * B) * (-T)) * T + ((-T) * (-T)) * B =
        B * (4 * A * B - T * T) := by grind
    rw [hid] at hq
    change T * T <= 4 * A * B
    by_cases hle : T * T <= 4 * A * B
    · exact hle
    · exfalso
      have hneg := Int.mul_neg_of_pos_of_neg hBpos (by omega : 4 * A * B - T * T < 0)
      omega

def zetaPow (r : Nat) : Cyc7 :=
  match r % 7 with | 0 => one | 1 => z1 | 2 => z2 | 3 => z3 | 4 => z4 | 5 => z5 | _ => z6

theorem zetaPow_mod (r : Nat) : zetaPow (r % 7) = zetaPow r := by
  unfold zetaPow
  simp

private theorem zetaPow_eq_of_mod_eq {x y : Nat} (h : x % 7 = y % 7) :
    zetaPow x = zetaPow y := by
  unfold zetaPow
  rw [h]

theorem zetaPow_add_fin : ∀ r1 r2 : Fin 7,
    zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 7, conj (zetaPow r.val) = zetaPow (7 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (6 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 7, Nat.mod_lt r (by omega)⟩
  dsimp only at h1
  rw [zetaPow_mod] at h1
  rw [h1]
  exact zetaPow_eq_of_mod_eq (by omega)

theorem galoisNorm_zetaPow (r : Nat) : galoisNorm (zetaPow r) = 3 := by
  have hr : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by
    omega
  unfold zetaPow
  match hr with
  | Or.inl h => rw [h]; decide
  | Or.inr (Or.inl h) => rw [h]; decide
  | Or.inr (Or.inr (Or.inl h)) => rw [h]; decide
  | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; decide
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => rw [h]; decide
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => rw [h]; decide
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) => rw [h]; decide

end Cyc7

/-! ### Part 2: Finite Sums, Base-7 Diagonal Quadratic & Exact Killer-C Collapse Identity -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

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
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum, intFinSum_const c k]; grind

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

theorem int_sum_sq_le_mul_sum_sq (a : Nat → Int) (m : Nat) :
    (intFinSum a m) * (intFinSum a m) <= (m : Int) * intFinSum (fun i => a i * a i) m := by
  induction m with
  | zero => simp [intFinSum]
  | succ q ihq =>
    simp only [intFinSum]
    let S := intFinSum a q
    let Q := intFinSum (fun i => a i * a i) q
    change S * S <= (q : Int) * Q at ihq
    change (S + a q) * (S + a q) <= ((q + 1 : Nat) : Int) * (Q + a q * a q)
    have hnn := intFinSum_nonneg q (fun i _ => Cyc7.int_sq_nonneg (a i - a q))
    have hexp : intFinSum (fun i => (a i - a q) * (a i - a q)) q =
        Q - 2 * a q * S + (q : Int) * (a q * a q) := by
      rw [intFinSum_congr q (fun i _ => by grind : ∀ i, i < q →
            (a i - a q) * (a i - a q) = a i * a i + (-(2 * a q)) * a i + a q * a q),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_const]
      grind
    have hre : ((q + 1 : Nat) : Int) * (Q + a q * a q) - (S + a q) * (S + a q) =
               ((q : Int) * Q - S * S) + (Q - 2 * a q * S + (q : Int) * (a q * a q)) := by grind
    omega

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c7FinSum_zero : ∀ k, c7FinSum (fun _ => Cyc7.zero) k = Cyc7.zero
  | 0 => rfl
  | k + 1 => by simp [c7FinSum, c7FinSum_zero k, Cyc7.add_zero]

theorem c7FinSum_add (f g : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.add (f i) (g i)) k = Cyc7.add (c7FinSum f k) (c7FinSum g k)
  | 0 => by simp [c7FinSum, Cyc7.add_zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_add f g k]
    cases c7FinSum f k; cases c7FinSum g k; cases f k; cases g k
    simp [Cyc7.add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem c7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul c (f i)) k = Cyc7.mul c (c7FinSum f k)
  | 0 => by simp [c7FinSum, Cyc7.mul_zero]
  | k + 1 => by simp only [c7FinSum]; rw [c7FinSum_mul_left c f k, Cyc7.mul_add]

theorem c7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul (f i) c) k = Cyc7.mul (c7FinSum f k) c
  | 0 => by simp [c7FinSum, Cyc7.zero_mul]
  | k + 1 => by simp only [c7FinSum]; rw [c7FinSum_mul_right c f k, Cyc7.add_mul]

theorem c7FinSum_tr (f : Nat → Cyc7) :
    ∀ k, Cyc7.tr (c7FinSum f k) = intFinSum (fun i => Cyc7.tr (f i)) k
  | 0 => by simp [c7FinSum, intFinSum, Cyc7.tr, Cyc7.zero]
  | k + 1 => by simp only [c7FinSum, intFinSum, Cyc7.tr_add, c7FinSum_tr f k]

theorem c7FinSum_swap (F : Nat → Nat → Cyc7) :
    ∀ m k, c7FinSum (fun i => c7FinSum (fun j => F i j) k) m =
           c7FinSum (fun j => c7FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c7FinSum]
    rw [c7FinSum_zero]
  | m + 1, k => by
    simp only [c7FinSum]
    rw [c7FinSum_swap F m k,
        c7FinSum_add (fun j => c7FinSum (fun i => F i j) m) (fun j => F m j) k]

private theorem c7FinSum_const_ofInt (c : Int) :
    ∀ m, c7FinSum (fun _ => Cyc7.ofInt c) m = Cyc7.ofInt ((m : Int) * c)
  | 0 => by simp [c7FinSum, Cyc7.ofInt, Cyc7.zero]
  | m + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_const_ofInt c m]
    simp only [Cyc7.ofInt, Cyc7.add]
    congr 1
    grind

theorem c7FinSum_base7_split (f : Nat → Cyc7) :
    ∀ m, c7FinSum f (7 * m) = c7FinSum (fun r => c7FinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [c7FinSum, Cyc7.add_zero]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [c7FinSum]
    rw [c7FinSum_base7_split f m]
    simp only [c7FinSum, Cyc7.zero_add]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1' : 1 + 7 * m = 7 * m + 1 := by omega
    have h2' : 2 + 7 * m = 7 * m + 2 := by omega
    have h3' : 3 + 7 * m = 7 * m + 3 := by omega
    have h4' : 4 + 7 * m = 7 * m + 4 := by omega
    have h5' : 5 + 7 * m = 7 * m + 5 := by omega
    have h6' : 6 + 7 * m = 7 * m + 6 := by omega
    rw [h0, h1', h2', h3', h4', h5', h6']
    cases c7FinSum (fun q => f (0 + 7 * q)) m
    cases c7FinSum (fun q => f (1 + 7 * q)) m
    cases c7FinSum (fun q => f (2 + 7 * q)) m
    cases c7FinSum (fun q => f (3 + 7 * q)) m
    cases c7FinSum (fun q => f (4 + 7 * q)) m
    cases c7FinSum (fun q => f (5 + 7 * q)) m
    cases c7FinSum (fun q => f (6 + 7 * q)) m
    cases f (7 * m)
    cases f (7 * m + 1)
    cases f (7 * m + 2)
    cases f (7 * m + 3)
    cases f (7 * m + 4)
    cases f (7 * m + 5)
    cases f (7 * m + 6)
    simp [Cyc7.add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem c7FinSum_shift7_one (f : Nat → Cyc7) :
    c7FinSum (fun x => f ((x + 1) % 7)) 7 = c7FinSum (fun x => f (x % 7)) 7 := by
  simp only [c7FinSum, Cyc7.zero_add]
  rw [Cyc7.add_comm _ (f 0)]
  simp only [Cyc7.add_assoc]

private theorem c7FinSum_shift7 (f : Nat → Cyc7) :
    ∀ s : Nat, c7FinSum (fun x => f ((x + s) % 7)) 7 = c7FinSum (fun x => f (x % 7)) 7
  | 0 => by simp
  | s + 1 => by
    have hstep : c7FinSum (fun x => f ((x + (s + 1)) % 7)) 7 =
        c7FinSum (fun x => f ((((x + 1) % 7) + s) % 7)) 7 := by
      apply c7FinSum_congr 7
      intro x _
      congr 1
      omega
    rw [hstep, c7FinSum_shift7_one (fun y => f ((y + s) % 7))]
    have hstep2 : c7FinSum (fun x => f ((x % 7 + s) % 7)) 7 =
        c7FinSum (fun x => f ((x + s) % 7)) 7 := by
      apply c7FinSum_congr 7
      intro x _
      congr 1
      omega
    rw [hstep2, c7FinSum_shift7 f s]

private theorem nat_mod7_add_eq {x1 x2 y1 y2 : Nat}
    (hx : x1 % 7 = x2 % 7) (hy : y1 % 7 = y2 % 7) :
    (x1 + y1) % 7 = (x2 + y2) % 7 := by
  rw [Nat.add_mod, hx, hy, ← Nat.add_mod]

private theorem nat_mod7_mul_eq {x1 x2 y1 y2 : Nat}
    (hx : x1 % 7 = x2 % 7) (hy : y1 % 7 = y2 % 7) :
    (x1 * y1) % 7 = (x2 * y2) % 7 := by
  rw [Nat.mul_mod, hx, hy, ← Nat.mul_mod]

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def f7Scale : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, x => (c * (x % 7)) % 7 + 7 * f7Scale n c (x / 7)

def diagQuad7 (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (a n * (x % 7) * (x % 7) + diagQuad7 a n (x / 7)) % 7

def diagBilin7 (a : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, d => (a n * (x % 7) * (d % 7) + diagBilin7 a n (x / 7) (d / 7)) % 7

theorem diagQuad7_add_scale (a : Nat → Nat) (c : Nat) :
    ∀ n x d, diagQuad7 a n (f7Add n x (f7Scale n c d)) =
             (diagQuad7 a n x + 2 * c * diagBilin7 a n x d + c * c * diagQuad7 a n d) % 7
  | 0, _, _ => rfl
  | n + 1, x, d => by
    simp only [f7Add, f7Scale, diagQuad7, diagBilin7]
    have hm1 : ((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) % 7 = (c * (d % 7)) % 7 := by omega
    have hd1 : ((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) / 7 = f7Scale n c (d / 7) := by omega
    have hm2 : ((x % 7 + ((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) % 7) % 7 +
          7 * f7Add n (x / 7) (((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) / 7)) % 7 =
        (x % 7 + (c * (d % 7)) % 7) % 7 := by rw [hm1]; omega
    have hd2 : ((x % 7 + ((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) % 7) % 7 +
          7 * f7Add n (x / 7) (((c * (d % 7)) % 7 + 7 * f7Scale n c (d / 7)) / 7)) / 7 =
        f7Add n (x / 7) (f7Scale n c (d / 7)) := by rw [hm1, hd1]; omega
    rw [hm2, hd2, diagQuad7_add_scale a c n (x / 7) (d / 7)]
    have hxd : ((x % 7 + (c * (d % 7)) % 7) % 7) % 7 = (x % 7 + c * (d % 7)) % 7 := by
      rw [Nat.mod_mod]
      exact nat_mod7_add_eq rfl (Nat.mod_mod _ _)
    have hq_lhs : (a n * ((x % 7 + (c * (d % 7)) % 7) % 7) * ((x % 7 + (c * (d % 7)) % 7) % 7)) % 7 =
        (a n * (x % 7 + c * (d % 7)) * (x % 7 + c * (d % 7))) % 7 :=
      nat_mod7_mul_eq (nat_mod7_mul_eq rfl hxd) hxd
    have hlhs :
        (a n * ((x % 7 + (c * (d % 7)) % 7) % 7) * ((x % 7 + (c * (d % 7)) % 7) % 7) +
          (diagQuad7 a n (x / 7) + 2 * c * diagBilin7 a n (x / 7) (d / 7) + c * c * diagQuad7 a n (d / 7)) % 7) % 7 =
        (a n * (x % 7 + c * (d % 7)) * (x % 7 + c * (d % 7)) +
          (diagQuad7 a n (x / 7) + 2 * c * diagBilin7 a n (x / 7) (d / 7) + c * c * diagQuad7 a n (d / 7))) % 7 :=
      nat_mod7_add_eq hq_lhs (Nat.mod_mod _ _)
    have hrhs :
        ((a n * (x % 7) * (x % 7) + diagQuad7 a n (x / 7)) % 7 +
          2 * c * ((a n * (x % 7) * (d % 7) + diagBilin7 a n (x / 7) (d / 7)) % 7) +
          c * c * ((a n * (d % 7) * (d % 7) + diagQuad7 a n (d / 7)) % 7)) % 7 =
        ((a n * (x % 7) * (x % 7) + diagQuad7 a n (x / 7)) +
          2 * c * (a n * (x % 7) * (d % 7) + diagBilin7 a n (x / 7) (d / 7)) +
          c * c * (a n * (d % 7) * (d % 7) + diagQuad7 a n (d / 7))) % 7 :=
      nat_mod7_add_eq
        (nat_mod7_add_eq (Nat.mod_mod _ _) (nat_mod7_mul_eq rfl (Nat.mod_mod _ _)))
        (nat_mod7_mul_eq rfl (Nat.mod_mod _ _))
    rw [hlhs, hrhs]
    congr 1
    grind

def T3_quad7 (n : Nat) (a : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    if diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r then 1 else 0) (7 ^ n)) (7 ^ n)

def T4_quad7 (n : Nat) (a : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    if diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 3 d)) = r then 1 else 0) (7 ^ n)) (7 ^ n)

def T5_quad7 (n : Nat) (a : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    if diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 3 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 4 d)) = r then 1 else 0) (7 ^ n)) (7 ^ n)

def algCount_quad7 (n : Nat) (a : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    if diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0 then 1 else 0) (7 ^ n)) (7 ^ n)

theorem diagQuad7_lt7 (a : Nat → Nat) : ∀ n x, diagQuad7 a n x < 7
  | 0, _ => by simp [diagQuad7]
  | n + 1, x => by simp only [diagQuad7]; exact Nat.mod_lt _ (by omega)

theorem diagBilin7_lt7 (a : Nat → Nat) : ∀ n x d, diagBilin7 a n x d < 7
  | 0, _, _ => by simp [diagBilin7]
  | n + 1, x, d => by simp only [diagBilin7]; exact Nat.mod_lt _ (by omega)

/-- **MAIN THEOREM 1 (EXACT KILLER-C COLLAPSE IDENTITY ON `F_7^n`)**:
    Every 3-AP inside a quadratic level set `W_r = {Q_n(x) = r}` extends AUTOMATICALLY to a 4-AP and 5-AP!
    Hence `T3_quad7 = T4_quad7 = T5_quad7 = algCount_quad7` IDENTICALLY (`7×` 4-AP & `49×` 5-AP Killer-C excess)! -/
theorem f7_quadLevel_ap3_eq_ap4_eq_ap5 (n : Nat) (a : Nat → Nat) (r : Nat) :
    T3_quad7 n a r = algCount_quad7 n a r ∧
    T4_quad7 n a r = algCount_quad7 n a r ∧
    T5_quad7 n a r = algCount_quad7 n a r := by
  have hiff : ∀ x d,
      (diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
       diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r) ↔
      (diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0) := by
    intro x d
    have hqx := diagQuad7_lt7 a n x
    have hqd := diagQuad7_lt7 a n d
    have hbd := diagBilin7_lt7 a n x d
    rw [diagQuad7_add_scale a 1 n x d, diagQuad7_add_scale a 2 n x d]
    constructor
    · intro ⟨h0, h1, h2⟩
      rw [h0] at h1 h2
      refine ⟨h0, ?_, ?_⟩ <;> omega
    · intro ⟨h0, hb0, hd0⟩
      rw [h0, hb0, hd0]
      refine ⟨rfl, ?_, ?_⟩ <;> omega
  have h34 : ∀ x d, diagQuad7 a n x = r → diagBilin7 a n x d = 0 → diagQuad7 a n d = 0 →
      diagQuad7 a n (f7Add n x (f7Scale n 3 d)) = r ∧
      diagQuad7 a n (f7Add n x (f7Scale n 4 d)) = r := by
    intro x d h0 hb0 hd0
    have hqx := diagQuad7_lt7 a n x
    rw [diagQuad7_add_scale a 3 n x d, diagQuad7_add_scale a 4 n x d, h0, hb0, hd0]
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold T3_quad7 algCount_quad7
    apply intFinSum_congr (7 ^ n); intro x _
    apply intFinSum_congr (7 ^ n); intro d _
    by_cases h : diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0
    · simp [h, (hiff x d).mpr h]
    · have hnot : ¬ (diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r) :=
        fun hh => h ((hiff x d).mp hh)
      simp [h, hnot]
  · unfold T4_quad7 algCount_quad7
    apply intFinSum_congr (7 ^ n); intro x _
    apply intFinSum_congr (7 ^ n); intro d _
    by_cases h : diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0
    · have h3 := (hiff x d).mpr h
      have h4 := (h34 x d h.1 h.2.1 h.2.2).1
      simp [h, h3.2.1, h3.2.2, h4]
    · have hnot : ¬ (diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 3 d)) = r) :=
        fun ⟨p0, p1, p2, _⟩ => h ((hiff x d).mp ⟨p0, p1, p2⟩)
      simp [h, hnot]
  · unfold T5_quad7 algCount_quad7
    apply intFinSum_congr (7 ^ n); intro x _
    apply intFinSum_congr (7 ^ n); intro d _
    by_cases h : diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0
    · have h3 := (hiff x d).mpr h
      have h45 := h34 x d h.1 h.2.1 h.2.2
      simp [h, h3.2.1, h3.2.2, h45.1, h45.2]
    · have hnot : ¬ (diagQuad7 a n x = r ∧ diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 3 d)) = r ∧
          diagQuad7 a n (f7Add n x (f7Scale n 4 d)) = r) :=
        fun ⟨p0, p1, p2, _, _⟩ => h ((hiff x d).mp ⟨p0, p1, p2⟩)
      simp [h, hnot]

/-- Supplementary geometric characterization: any 3-AP in `W_r` lies on a completely
    isotropic affine line and hence satisfies `Q_n(x + c·d) = r` for ALL `c : Nat`. -/
theorem f7_quadLevel_ap3_extends_all_c (n : Nat) (a : Nat → Nat) (r x d c : Nat)
    (h0 : diagQuad7 a n x = r)
    (h1 : diagQuad7 a n (f7Add n x (f7Scale n 1 d)) = r)
    (h2 : diagQuad7 a n (f7Add n x (f7Scale n 2 d)) = r) :
    diagQuad7 a n (f7Add n x (f7Scale n c d)) = r := by
  have hqx := diagQuad7_lt7 a n x
  have hqd := diagQuad7_lt7 a n d
  have hbd := diagBilin7_lt7 a n x d
  rw [diagQuad7_add_scale a 1 n x d, h0] at h1
  rw [diagQuad7_add_scale a 2 n x d, h0] at h2
  have hb0 : diagBilin7 a n x d = 0 := by omega
  have hd0 : diagQuad7 a n d = 0 := by omega
  rw [diagQuad7_add_scale a c n x d, h0, hb0, hd0]
  omega

/-! ### Part 3: Exact 2-Variable Gauss Sum Product Norm & Quantitative Killer-C Counting Lemma -/

theorem sum_zetaPow_1d : ∀ d : Fin 7,
    c7FinSum (fun u => Cyc7.zetaPow (u * d.val)) 7 =
      if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

def S1_quad (u v w a : Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun d =>
    Cyc7.zetaPow (a * (u * x * x + 2 * w * x * d + v * d * d))) 7) 7

def Sn_quad (n : Nat) (a : Nat → Nat) (u v w : Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun d =>
    Cyc7.zetaPow (u * diagQuad7 a n x + 2 * w * diagBilin7 a n x d + v * diagQuad7 a n d)) (7 ^ n)) (7 ^ n)

private def G1_quad (c : Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.zetaPow (c * x * x)) 7

private theorem G1_quad_mul_conj_fin : ∀ c : Fin 7,
    Cyc7.mul (G1_quad c.val) (Cyc7.conj (G1_quad c.val)) =
      if c.val = 0 then Cyc7.ofInt 49 else Cyc7.ofInt 7 := by
  decide

private def inv7 (u : Nat) : Nat :=
  match u % 7 with | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

private theorem inv7_mul : ∀ u : Fin 7, u.val ≠ 0 → (u.val * inv7 u.val) % 7 = 1 := by
  decide

private def S1_unit (U V W : Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun d =>
    Cyc7.zetaPow (U * x * x + 2 * W * x * d + V * d * d)) 7) 7

private theorem S1_unit_complete_square (U V W : Nat) (hU : U < 7) (hUnz : U ≠ 0) :
    S1_unit U V W = Cyc7.mul (G1_quad U) (G1_quad ((V + 6 * inv7 U * W * W) % 7)) := by
  let invU := inv7 U
  let V' := (V + 6 * invU * W * W) % 7
  have hinv : (U * invU) % 7 = 1 := inv7_mul ⟨U, hU⟩ hUnz
  unfold S1_unit G1_quad
  rw [c7FinSum_swap]
  have hinner : ∀ d, d < 7 →
      c7FinSum (fun x => Cyc7.zetaPow (U * x * x + 2 * W * x * d + V * d * d)) 7 =
      Cyc7.mul (c7FinSum (fun x => Cyc7.zetaPow (U * x * x)) 7) (Cyc7.zetaPow (V' * d * d)) := by
    intro d _
    have hsplit : ∀ x, x < 7 →
        Cyc7.zetaPow (U * x * x + 2 * W * x * d + V * d * d) =
        Cyc7.mul (Cyc7.zetaPow (U * ((x + invU * W * d) % 7) * ((x + invU * W * d) % 7)))
                 (Cyc7.zetaPow (V' * d * d)) := by
      intro x _
      rw [← Cyc7.zetaPow_add]
      apply Cyc7.zetaPow_eq_of_mod_eq
      have hm1 : (U * ((x + invU * W * d) % 7) * ((x + invU * W * d) % 7)) % 7 =
          (U * (x + invU * W * d) * (x + invU * W * d)) % 7 :=
        nat_mod7_mul_eq (nat_mod7_mul_eq rfl (Nat.mod_mod _ _)) (Nat.mod_mod _ _)
      have hm2 : (V' * d * d) % 7 = ((V + 6 * invU * W * W) * d * d) % 7 :=
        nat_mod7_mul_eq (nat_mod7_mul_eq (Nat.mod_mod _ _) rfl) rfl
      rw [nat_mod7_add_eq hm1 hm2]
      have hexp : U * (x + invU * W * d) * (x + invU * W * d) +
            (V + 6 * invU * W * W) * d * d =
          U * x * x + (U * invU) * (2 * W * x * d) +
            (U * invU + 6) * (invU * W * W * d * d) + V * d * d := by grind
      rw [hexp]
      have ht1 : ((U * invU) * (2 * W * x * d)) % 7 = (1 * (2 * W * x * d)) % 7 :=
        nat_mod7_mul_eq hinv rfl
      have ht2 : ((U * invU + 6) * (invU * W * W * d * d)) % 7 =
          (0 * (invU * W * W * d * d)) % 7 := by
        apply nat_mod7_mul_eq _ rfl
        have h7 : (U * invU + 6) % 7 = (1 + 6) % 7 := nat_mod7_add_eq hinv rfl
        rw [h7]
      have hcomb :
          (U * x * x + (U * invU) * (2 * W * x * d) +
            (U * invU + 6) * (invU * W * W * d * d) + V * d * d) % 7 =
          (U * x * x + 1 * (2 * W * x * d) +
            0 * (invU * W * W * d * d) + V * d * d) % 7 :=
        nat_mod7_add_eq (nat_mod7_add_eq (nat_mod7_add_eq rfl ht1) ht2) rfl
      rw [hcomb]
      congr 1
      grind
    rw [c7FinSum_congr 7 hsplit, c7FinSum_mul_right]
    apply congrArg (fun z => Cyc7.mul z (Cyc7.zetaPow (V' * d * d)))
    rw [c7FinSum_shift7 (fun y => Cyc7.zetaPow (U * y * y)) (invU * W * d)]
    apply c7FinSum_congr 7
    intro x hx
    have hxm : x % 7 = x := Nat.mod_eq_of_lt hx
    rw [hxm]
  rw [c7FinSum_congr 7 hinner, c7FinSum_mul_left]

private theorem S1_unit_mul_conj (U V W : Nat) (hU : U < 7) (hV : V < 7) (hW : W < 7)
    (hnz : ¬ (U = 0 ∧ V = 0 ∧ W = 0)) :
    Cyc7.mul (S1_unit U V W) (Cyc7.conj (S1_unit U V W)) = Cyc7.ofInt 49 ∨
    Cyc7.mul (S1_unit U V W) (Cyc7.conj (S1_unit U V W)) = Cyc7.ofInt 343 := by
  have h4m : ∀ x1 y1 x2 y2 : Cyc7,
      Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2) =
      Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by
    intro x1 y1 x2 y2
    rw [Cyc7.mul_assoc, ← Cyc7.mul_assoc y1 x2 y2, Cyc7.mul_comm y1 x2,
        Cyc7.mul_assoc x2 y1 y2, ← Cyc7.mul_assoc x1 x2]
  by_cases hU0 : U = 0
  · by_cases hV0 : V = 0
    · have hWnz : W ≠ 0 := fun h => hnz ⟨hU0, hV0, h⟩
      have hval : S1_unit U V W = Cyc7.ofInt 7 := by
        unfold S1_unit
        have hstep : ∀ x, x < 7 →
            c7FinSum (fun d => Cyc7.zetaPow (U * x * x + 2 * W * x * d + V * d * d)) 7 =
            if x = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
          intro x hx
          have hrew : c7FinSum (fun d => Cyc7.zetaPow (U * x * x + 2 * W * x * d + V * d * d)) 7 =
              c7FinSum (fun d => Cyc7.zetaPow (d * ((2 * W * x) % 7))) 7 := by
            apply c7FinSum_congr 7
            intro d _
            apply Cyc7.zetaPow_eq_of_mod_eq
            rw [hU0, hV0]
            have hm := nat_mod7_mul_eq (x1 := d) (x2 := d) rfl (Nat.mod_mod (2 * W * x) 7)
            rw [hm]
            congr 1
            grind
          rw [hrew]
          have hsum := sum_zetaPow_1d ⟨(2 * W * x) % 7, Nat.mod_lt _ (by omega)⟩
          dsimp only at hsum
          rw [hsum]
          have hiff : (2 * W * x) % 7 = 0 ↔ x = 0 := by
            constructor
            · intro hdiv
              have hprime : ∀ w' x' : Fin 7, w'.val ≠ 0 → (2 * w'.val * x'.val) % 7 = 0 → x'.val = 0 := by
                decide
              exact hprime ⟨W, hW⟩ ⟨x, hx⟩ hWnz hdiv
            · intro hx0; rw [hx0]; simp
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hne : (2 * W * x) % 7 ≠ 0 := fun h => hx0 (hiff.mp h)
            simp [hx0, hne]
        rw [c7FinSum_congr 7 hstep]
        simp [c7FinSum, Cyc7.add_zero, Cyc7.zero_add]
      rw [hval, Cyc7.conj_ofInt, Cyc7.mul_ofInt]
      exact Or.inl rfl
    · have hswap : S1_unit U V W = S1_unit V U W := by
        unfold S1_unit
        rw [c7FinSum_swap]
        apply c7FinSum_congr 7; intro d _
        apply c7FinSum_congr 7; intro x _
        congr 1
        grind
      rw [hswap, S1_unit_complete_square V U W hV hV0, Cyc7.conj_mul, h4m]
      have hG1 := G1_quad_mul_conj_fin ⟨V, hV⟩
      dsimp only at hG1
      simp only [hV0, ↓reduceIte] at hG1
      let U' := (U + 6 * inv7 V * W * W) % 7
      have hG2 := G1_quad_mul_conj_fin ⟨U', Nat.mod_lt _ (by omega)⟩
      dsimp only at hG2
      rw [hG1, hG2]
      by_cases hU' : U' = 0
      · simp only [hU', ↓reduceIte, Cyc7.mul_ofInt]
        exact Or.inr rfl
      · simp only [hU', ↓reduceIte, Cyc7.mul_ofInt]
        exact Or.inl rfl
  · rw [S1_unit_complete_square U V W hU hU0, Cyc7.conj_mul, h4m]
    have hG1 := G1_quad_mul_conj_fin ⟨U, hU⟩
    dsimp only at hG1
    simp only [hU0, ↓reduceIte] at hG1
    let V' := (V + 6 * inv7 U * W * W) % 7
    have hG2 := G1_quad_mul_conj_fin ⟨V', Nat.mod_lt _ (by omega)⟩
    dsimp only at hG2
    rw [hG1, hG2]
    by_cases hV' : V' = 0
    · simp only [hV', ↓reduceIte, Cyc7.mul_ofInt]
      exact Or.inr rfl
    · simp only [hV', ↓reduceIte, Cyc7.mul_ofInt]
      exact Or.inl rfl

/-- Exact 2-variable Gauss sum norm dichotomy over ALL `6 × 342 = 2,052` nonzero configurations
    `(a, u, v, w) ∈ F_7^\times × (F_7^3 \ {0})`. -/
theorem S1_prod_norm_fin :
    ∀ a u v w : Fin 7, a.val ≠ 0 → ¬ (u.val = 0 ∧ v.val = 0 ∧ w.val = 0) →
      let s := S1_quad u.val v.val w.val a.val
      Cyc7.mul s (Cyc7.conj s) = Cyc7.ofInt 49 ∨ Cyc7.mul s (Cyc7.conj s) = Cyc7.ofInt 343 := by
  intro a u v w ha hnz
  dsimp only
  let U := (a.val * u.val) % 7
  let V := (a.val * v.val) % 7
  let W := (a.val * w.val) % 7
  have heq : S1_quad u.val v.val w.val a.val = S1_unit U V W := by
    unfold S1_quad S1_unit
    apply c7FinSum_congr 7; intro x _
    apply c7FinSum_congr 7; intro d _
    apply Cyc7.zetaPow_eq_of_mod_eq
    have h1 : (U * x * x) % 7 = (a.val * u.val * x * x) % 7 :=
      nat_mod7_mul_eq (nat_mod7_mul_eq (Nat.mod_mod _ _) rfl) rfl
    have h2 : (2 * W * x * d) % 7 = (2 * (a.val * w.val) * x * d) % 7 :=
      nat_mod7_mul_eq (nat_mod7_mul_eq (nat_mod7_mul_eq rfl (Nat.mod_mod _ _)) rfl) rfl
    have h3 : (V * d * d) % 7 = (a.val * v.val * d * d) % 7 :=
      nat_mod7_mul_eq (nat_mod7_mul_eq (Nat.mod_mod _ _) rfl) rfl
    rw [nat_mod7_add_eq (nat_mod7_add_eq h1 h2) h3]
    congr 1
    grind
  have hmul_zero : ∀ p q : Fin 7, p.val ≠ 0 → (p.val * q.val) % 7 = 0 → q.val = 0 := by
    decide
  have hnz' : ¬ (U = 0 ∧ V = 0 ∧ W = 0) := by
    intro ⟨hU0, hV0, hW0⟩
    exact hnz ⟨hmul_zero a u ha hU0, hmul_zero a v ha hV0, hmul_zero a w ha hW0⟩
  rw [heq]
  exact S1_unit_mul_conj U V W (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) hnz'

theorem Sn_quad_prod_norm_le (a : Nat → Nat) (u v w : Nat) (hu : u < 7) (hv : v < 7) (hw : w < 7)
    (hnz : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) :
    ∀ n, (∀ i, i < n → a i % 7 ≠ 0) →
      ∃ c : Int, 0 <= c ∧ c <= (7 ^ (3 * n) : Int) ∧
        Cyc7.mul (Sn_quad n a u v w) (Cyc7.conj (Sn_quad n a u v w)) = Cyc7.ofInt c
  | 0, _ =>
    ⟨1, by omega, by simp,
      by simp [Sn_quad, c7FinSum, diagQuad7, diagBilin7, Cyc7.zetaPow, Cyc7.zero_add,
               Cyc7.mul, Cyc7.conj, Cyc7.one, Cyc7.ofInt]⟩
  | n + 1, ha => by
    match Sn_quad_prod_norm_le a u v w hu hv hw hnz n (fun i hi => ha i (Nat.lt_succ_of_lt hi)) with
    | ⟨c, hc_nn, hc_le, hih⟩ =>
      have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
      have hfac : Sn_quad (n + 1) a u v w =
          Cyc7.mul (S1_quad u v w (a n % 7)) (Sn_quad n a u v w) := by
        unfold Sn_quad S1_quad
        rw [h7, c7FinSum_base7_split]
        have h1 : ∀ rx, rx < 7 →
            c7FinSum (fun qx => c7FinSum (fun d =>
              Cyc7.zetaPow (u * diagQuad7 a (n + 1) (rx + 7 * qx) +
                2 * w * diagBilin7 a (n + 1) (rx + 7 * qx) d +
                v * diagQuad7 a (n + 1) d)) (7 * 7 ^ n)) (7 ^ n) =
            Cyc7.mul
              (c7FinSum (fun rd => Cyc7.zetaPow ((a n % 7) * (u * rx * rx + 2 * w * rx * rd + v * rd * rd))) 7)
              (c7FinSum (fun qx => c7FinSum (fun qd =>
                Cyc7.zetaPow (u * diagQuad7 a n qx + 2 * w * diagBilin7 a n qx qd +
                  v * diagQuad7 a n qd)) (7 ^ n)) (7 ^ n)) := by
          intro rx hrx
          have h2 : ∀ qx, qx < 7 ^ n →
              c7FinSum (fun d =>
                Cyc7.zetaPow (u * diagQuad7 a (n + 1) (rx + 7 * qx) +
                  2 * w * diagBilin7 a (n + 1) (rx + 7 * qx) d +
                  v * diagQuad7 a (n + 1) d)) (7 * 7 ^ n) =
              Cyc7.mul
                (c7FinSum (fun rd => Cyc7.zetaPow ((a n % 7) * (u * rx * rx + 2 * w * rx * rd + v * rd * rd))) 7)
                (c7FinSum (fun qd =>
                  Cyc7.zetaPow (u * diagQuad7 a n qx + 2 * w * diagBilin7 a n qx qd +
                    v * diagQuad7 a n qd)) (7 ^ n)) := by
            intro qx _
            rw [c7FinSum_base7_split, ← c7FinSum_mul_right]
            apply c7FinSum_congr 7; intro rd hrd
            rw [← c7FinSum_mul_left]
            apply c7FinSum_congr (7 ^ n); intro qd _
            rw [← Cyc7.zetaPow_add]
            apply Cyc7.zetaPow_eq_of_mod_eq
            simp only [diagQuad7, diagBilin7]
            have hmx : (rx + 7 * qx) % 7 = rx := by omega
            have hdx : (rx + 7 * qx) / 7 = qx := by omega
            have hmd : (rd + 7 * qd) % 7 = rd := by omega
            have hdd : (rd + 7 * qd) / 7 = qd := by omega
            rw [hmx, hdx, hmd, hdd]
            have hl :
                (u * ((a n * rx * rx + diagQuad7 a n qx) % 7) +
                  2 * w * ((a n * rx * rd + diagBilin7 a n qx qd) % 7) +
                  v * ((a n * rd * rd + diagQuad7 a n qd) % 7)) % 7 =
                (u * (a n * rx * rx + diagQuad7 a n qx) +
                  2 * w * (a n * rx * rd + diagBilin7 a n qx qd) +
                  v * (a n * rd * rd + diagQuad7 a n qd)) % 7 :=
              nat_mod7_add_eq
                (nat_mod7_add_eq
                  (nat_mod7_mul_eq rfl (Nat.mod_mod _ _))
                  (nat_mod7_mul_eq rfl (Nat.mod_mod _ _)))
                (nat_mod7_mul_eq rfl (Nat.mod_mod _ _))
            have hr :
                ((a n % 7) * (u * rx * rx + 2 * w * rx * rd + v * rd * rd) +
                  (u * diagQuad7 a n qx + 2 * w * diagBilin7 a n qx qd + v * diagQuad7 a n qd)) % 7 =
                (a n * (u * rx * rx + 2 * w * rx * rd + v * rd * rd) +
                  (u * diagQuad7 a n qx + 2 * w * diagBilin7 a n qx qd + v * diagQuad7 a n qd)) % 7 :=
              nat_mod7_add_eq (nat_mod7_mul_eq (Nat.mod_mod _ _) rfl) rfl
            rw [hl, hr]
            congr 1
            grind
          rw [c7FinSum_congr (7 ^ n) h2, c7FinSum_mul_left]
        rw [c7FinSum_congr 7 h1, c7FinSum_mul_right]
      rw [hfac, Cyc7.conj_mul]
      have h4m : ∀ x1 y1 x2 y2 : Cyc7,
          Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2) =
          Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by
        intro x1 y1 x2 y2
        rw [Cyc7.mul_assoc, ← Cyc7.mul_assoc y1 x2 y2, Cyc7.mul_comm y1 x2,
            Cyc7.mul_assoc x2 y1 y2, ← Cyc7.mul_assoc x1 x2]
      rw [h4m, hih]
      have h1d := S1_prod_norm_fin ⟨a n % 7, Nat.mod_lt _ (by omega)⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
        (ha n (Nat.lt_succ_self n)) hnz
      dsimp only at h1d
      have hpow_step : (343 : Int) * (7 ^ (3 * n) : Int) = (7 ^ (3 * (n + 1)) : Int) := by
        have he : 3 * (n + 1) = 3 * n + 3 := by omega
        rw [he, Int.pow_add]
        grind
      match h1d with
      | Or.inl h49 =>
        rw [h49]
        refine ⟨49 * c, by omega, ?_, by simp [Cyc7.ofInt, Cyc7.mul]⟩
        have hm := Int.mul_le_mul_of_nonneg_left hc_le (by omega : (0 : Int) <= 343)
        omega
      | Or.inr h343 =>
        rw [h343]
        refine ⟨343 * c, by omega, ?_, by simp [Cyc7.ofInt, Cyc7.mul]⟩
        have hm := Int.mul_le_mul_of_nonneg_left hc_le (by omega : (0 : Int) <= 343)
        omega

/-- **MAIN THEOREM 2 (EXACT QUANTITATIVE KILLER-C COUNTING LEMMA ON `W_r ⊆ F_7^n` — `B03` FINITE-FIELD CLOSURE!)**:
    For EVERY `n : Nat`, EVERY nondegenerate diagonal quadratic `Q_n` on `F_7^n`, and EVERY `r < 7`:
      `(343 * T3_quad7 n a r - 7^(2*n))^2 <= 342^2 * 7^(3*n)`! -/
theorem f7_quadLevel_killerC_counting_T3 (n r : Nat) (a : Nat → Nat) (hr : r < 7)
    (ha : ∀ i, i < n → a i % 7 ≠ 0) :
    (343 * T3_quad7 n a r - (7 ^ (2 * n) : Int)) * (343 * T3_quad7 n a r - (7 ^ (2 * n) : Int)) <=
      342 * 342 * (7 ^ (3 * n) : Int) := by
  rw [(f7_quadLevel_ap3_eq_ap4_eq_ap5 n a r).1]
  let uOf : Nat → Nat := fun idx => idx % 7
  let vOf : Nat → Nat := fun idx => (idx / 7) % 7
  let wOf : Nat → Nat := fun idx => (idx / 49) % 7
  have hchar : c7FinSum (fun idx =>
        Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (uOf idx * r)))
                 (Sn_quad n a (uOf idx) (vOf idx) (wOf idx))) 343 =
      Cyc7.ofInt (343 * algCount_quad7 n a r) := by
    have hsplit3 : ∀ (F : Nat → Nat → Nat → Cyc7),
        c7FinSum (fun idx => F (uOf idx) (vOf idx) (wOf idx)) 343 =
        c7FinSum (fun u => c7FinSum (fun v => c7FinSum (fun w => F u v w) 7) 7) 7 := by
      intro F
      rw [show (343 : Nat) = 7 * 49 from rfl, c7FinSum_base7_split]
      apply c7FinSum_congr 7; intro u hu
      rw [show (49 : Nat) = 7 * 7 from rfl, c7FinSum_base7_split]
      apply c7FinSum_congr 7; intro v hv
      apply c7FinSum_congr 7; intro w hw
      have h1 : uOf (u + 7 * (v + 7 * w)) = u := by unfold uOf; omega
      have h2 : vOf (u + 7 * (v + 7 * w)) = v := by unfold vOf; omega
      have h3 : wOf (u + 7 * (v + 7 * w)) = w := by unfold wOf; omega
      rw [h1, h2, h3]
    rw [hsplit3 (fun u v w => Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (u * r))) (Sn_quad n a u v w))]
    have hpush : ∀ u v w, u < 7 → v < 7 → w < 7 →
        Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (u * r))) (Sn_quad n a u v w) =
        c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (Cyc7.zetaPow (v * diagQuad7 a n d))
                            (Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))))) (7 ^ n)) (7 ^ n) := by
      intro u v w _ _ _
      unfold Sn_quad
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n); intro x _
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n); intro d _
      rw [Cyc7.zetaPow_conj, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add, ← Cyc7.zetaPow_add]
      apply Cyc7.zetaPow_eq_of_mod_eq
      have hrh :
          (u * ((diagQuad7 a n x + 6 * r) % 7) +
            (v * diagQuad7 a n d + w * ((2 * diagBilin7 a n x d) % 7))) % 7 =
          (u * (diagQuad7 a n x + 6 * r) +
            (v * diagQuad7 a n d + w * (2 * diagBilin7 a n x d))) % 7 :=
        nat_mod7_add_eq
          (nat_mod7_mul_eq rfl (Nat.mod_mod _ _))
          (nat_mod7_add_eq rfl (nat_mod7_mul_eq rfl (Nat.mod_mod _ _)))
      rw [hrh]
      congr 1
      grind
    rw [c7FinSum_congr 7 (fun u hu =>
          c7FinSum_congr 7 (fun v hv =>
            c7FinSum_congr 7 (fun w hw => hpush u v w hu hv hw)))]
    have hsw_w : ∀ u v, u < 7 → v < 7 →
        c7FinSum (fun w => c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (Cyc7.zetaPow (v * diagQuad7 a n d))
                            (Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))))) (7 ^ n)) (7 ^ n)) 7 =
        c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (Cyc7.zetaPow (v * diagQuad7 a n d))
                            (c7FinSum (fun w => Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))) 7))) (7 ^ n)) (7 ^ n) := by
      intro u v _ _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n); intro x _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n); intro d _
      rw [c7FinSum_mul_left, c7FinSum_mul_left]
    rw [c7FinSum_congr 7 (fun u hu => c7FinSum_congr 7 (fun v hv => hsw_w u v hu hv))]
    have hsw_v : ∀ u, u < 7 →
        c7FinSum (fun v => c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (Cyc7.zetaPow (v * diagQuad7 a n d))
                            (c7FinSum (fun w => Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))) 7))) (7 ^ n)) (7 ^ n)) 7 =
        c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (c7FinSum (fun v => Cyc7.zetaPow (v * diagQuad7 a n d)) 7)
                            (c7FinSum (fun w => Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))) 7))) (7 ^ n)) (7 ^ n) := by
      intro u _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n); intro x _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n); intro d _
      rw [c7FinSum_mul_left, c7FinSum_mul_right]
    rw [c7FinSum_congr 7 hsw_v, c7FinSum_swap]
    have hsw_u : ∀ x, x < 7 ^ n →
        c7FinSum (fun u => c7FinSum (fun d =>
          Cyc7.mul (Cyc7.zetaPow (u * ((diagQuad7 a n x + 6 * r) % 7)))
                   (Cyc7.mul (c7FinSum (fun v => Cyc7.zetaPow (v * diagQuad7 a n d)) 7)
                            (c7FinSum (fun w => Cyc7.zetaPow (w * ((2 * diagBilin7 a n x d) % 7))) 7))) (7 ^ n)) 7 =
        c7FinSum (fun d => Cyc7.ofInt (343 * (if diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0 then 1 else 0))) (7 ^ n) := by
      intro x _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n); intro d _
      rw [c7FinSum_mul_right]
      have h1 := sum_zetaPow_1d ⟨(diagQuad7 a n x + 6 * r) % 7, Nat.mod_lt _ (by omega)⟩
      have h2 := sum_zetaPow_1d ⟨diagQuad7 a n d, diagQuad7_lt7 a n d⟩
      have h3 := sum_zetaPow_1d ⟨(2 * diagBilin7 a n x d) % 7, Nat.mod_lt _ (by omega)⟩
      dsimp only at h1 h2 h3
      rw [h1, h2, h3]
      have hqx := diagQuad7_lt7 a n x
      have hqd := diagQuad7_lt7 a n d
      have hbd := diagBilin7_lt7 a n x d
      have e1 : (diagQuad7 a n x + 6 * r) % 7 = 0 ↔ diagQuad7 a n x = r := by omega
      have e3 : (2 * diagBilin7 a n x d) % 7 = 0 ↔ diagBilin7 a n x d = 0 := by omega
      by_cases p1 : diagQuad7 a n x = r
      · by_cases p2 : diagBilin7 a n x d = 0
        · by_cases p3 : diagQuad7 a n d = 0
          · have h10 : (diagQuad7 a n x + 6 * r) % 7 = 0 := e1.mpr p1
            have h30 : (2 * diagBilin7 a n x d) % 7 = 0 := e3.mpr p2
            simp only [h10, h30, p3, ↓reduceIte, Cyc7.mul_ofInt]
            simp [p1, p2]
          · simp only [p3, ↓reduceIte, and_false, Cyc7.zero_mul, Cyc7.mul_zero]
            simp [Cyc7.ofInt, Cyc7.zero]
        · have hn3 : (2 * diagBilin7 a n x d) % 7 ≠ 0 := fun h => p2 (e3.mp h)
          simp only [p2, hn3, ↓reduceIte, false_and, and_false, Cyc7.mul_zero]
          simp [Cyc7.ofInt, Cyc7.zero]
      · have hn1 : (diagQuad7 a n x + 6 * r) % 7 ≠ 0 := fun h => p1 (e1.mp h)
        simp only [p1, hn1, ↓reduceIte, false_and, Cyc7.zero_mul]
        simp [Cyc7.ofInt, Cyc7.zero]
    rw [c7FinSum_congr (7 ^ n) hsw_u]
    have hpull : ∀ (F : Nat → Int) k,
        c7FinSum (fun i => Cyc7.ofInt (F i)) k = Cyc7.ofInt (intFinSum F k) := by
      intro F k
      induction k with
      | zero => rfl
      | succ q ih =>
        simp only [c7FinSum, intFinSum]
        rw [ih]
        simp [Cyc7.ofInt, Cyc7.add]
    have h2d : c7FinSum (fun x => c7FinSum (fun d =>
          Cyc7.ofInt (343 * (if diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0 then 1 else 0))) (7 ^ n)) (7 ^ n) =
        Cyc7.ofInt (intFinSum (fun x => intFinSum (fun d =>
          343 * (if diagQuad7 a n x = r ∧ diagBilin7 a n x d = 0 ∧ diagQuad7 a n d = 0 then 1 else 0)) (7 ^ n)) (7 ^ n)) := by
      rw [← hpull]
      apply c7FinSum_congr (7 ^ n); intro x _
      exact hpull _ (7 ^ n)
    rw [h2d]
    congr 1
    unfold algCount_quad7
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (7 ^ n); intro x _
    rw [← intFinSum_mul_left]
  have htr := congrArg Cyc7.tr hchar
  rw [c7FinSum_tr] at htr
  simp only [Cyc7.ofInt, Cyc7.tr] at htr
  have hidx0 : Cyc7.tr (Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (uOf 0 * r)))
      (Sn_quad n a (uOf 0) (vOf 0) (wOf 0))) = 6 * (7 ^ (2 * n) : Int) := by
    have h0 : Sn_quad n a 0 0 0 = Cyc7.ofInt (7 ^ (2 * n) : Int) := by
      unfold Sn_quad
      have h1 : c7FinSum (fun x => c7FinSum (fun d =>
            Cyc7.zetaPow (0 * diagQuad7 a n x + 2 * 0 * diagBilin7 a n x d + 0 * diagQuad7 a n d)) (7 ^ n)) (7 ^ n) =
          c7FinSum (fun _ => Cyc7.ofInt ((7 ^ n : Nat) : Int)) (7 ^ n) := by
        apply c7FinSum_congr (7 ^ n); intro x _
        have hin : c7FinSum (fun d =>
              Cyc7.zetaPow (0 * diagQuad7 a n x + 2 * 0 * diagBilin7 a n x d + 0 * diagQuad7 a n d)) (7 ^ n) =
            c7FinSum (fun _ => Cyc7.ofInt 1) (7 ^ n) := by
          apply c7FinSum_congr (7 ^ n); intro d _
          simp [Cyc7.zetaPow, Cyc7.one, Cyc7.ofInt]
        rw [hin, c7FinSum_const_ofInt 1 (7 ^ n), Int.mul_one]
      rw [h1, c7FinSum_const_ofInt ((7 ^ n : Nat) : Int) (7 ^ n)]
      apply congrArg Cyc7.ofInt
      have hcast : ((7 ^ n : Nat) : Int) = (7 : Int) ^ n := Int.natCast_pow 7 n
      rw [hcast, ← Int.pow_add]
      apply congrArg (fun k => (7 : Int) ^ k)
      omega
    change Cyc7.tr (Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (0 * r))) (Sn_quad n a 0 0 0)) = 6 * (7 ^ (2 * n) : Int)
    rw [h0]
    simp [Cyc7.zetaPow, Cyc7.conj, Cyc7.one, Cyc7.ofInt, Cyc7.mul, Cyc7.tr]
  let g : Nat → Int := fun idx =>
    Cyc7.tr (Cyc7.mul (Cyc7.conj (Cyc7.zetaPow (uOf idx * r)))
             (Sn_quad n a (uOf idx) (vOf idx) (wOf idx)))
  have hsplit_g : ∀ k, intFinSum g (k + 1) = g 0 + intFinSum (fun j => g (j + 1)) k := by
    intro k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih => simp only [intFinSum] at ih ⊢; omega
  have htr_rem : 6 * (343 * algCount_quad7 n a r - (7 ^ (2 * n) : Int)) =
      intFinSum (fun j => g (j + 1)) 342 := by
    have hsp := hsplit_g 342
    change intFinSum g 343 = 6 * (343 * algCount_quad7 n a r) - 0 - 0 - 0 - 0 - 0 at htr
    change g 0 = 6 * (7 ^ (2 * n) : Int) at hidx0
    rw [hsp, hidx0] at htr
    omega
  have hcs := int_sum_sq_le_mul_sum_sq (fun j => g (j + 1)) 342
  rw [← htr_rem] at hcs
  have hpt : ∀ j, j < 342 → g (j + 1) * g (j + 1) <= 36 * (7 ^ (3 * n) : Int) := by
    intro j hj
    let idx := j + 1
    have hnz : ¬ (uOf idx = 0 ∧ vOf idx = 0 ∧ wOf idx = 0) := by
      unfold uOf vOf wOf idx
      omega
    have hu : uOf idx < 7 := Nat.mod_lt _ (by omega)
    have hv : vOf idx < 7 := Nat.mod_lt _ (by omega)
    have hw : wOf idx < 7 := Nat.mod_lt _ (by omega)
    match Sn_quad_prod_norm_le a (uOf idx) (vOf idx) (wOf idx) hu hv hw hnz n ha with
    | ⟨c, _, hc_le, hprod⟩ =>
      have hgn_S : Cyc7.galoisNorm (Sn_quad n a (uOf idx) (vOf idx) (wOf idx)) = 3 * c := by
        unfold Cyc7.galoisNorm
        rw [hprod]
        simp [Cyc7.ofInt]
      have htr_cs := Cyc7.tr_mul_conj_sq_le
        (Sn_quad n a (uOf idx) (vOf idx) (wOf idx)) (Cyc7.zetaPow (uOf idx * r))
      rw [Cyc7.mul_comm, hgn_S, Cyc7.galoisNorm_zetaPow] at htr_cs
      change g (j + 1) * g (j + 1) <= 4 * (3 * c) * 3 at htr_cs
      omega
  have hsum_le := intFinSum_mono 342 hpt
  rw [intFinSum_const] at hsum_le
  have hcomb := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hsum_le (by omega : (0 : Int) <= 342))
  have hl : (6 * (343 * algCount_quad7 n a r - (7 ^ (2 * n) : Int))) *
            (6 * (343 * algCount_quad7 n a r - (7 ^ (2 * n) : Int))) =
      36 * ((343 * algCount_quad7 n a r - (7 ^ (2 * n) : Int)) *
            (343 * algCount_quad7 n a r - (7 ^ (2 * n) : Int))) := by grind
  have hr_eq : ((342 : Nat) : Int) * (((342 : Nat) : Int) * (36 * (7 ^ (3 * n) : Int))) =
      36 * (342 * 342 * (7 ^ (3 * n) : Int)) := by grind
  rw [hl, hr_eq] at hcomb
  omega

/-- **MAIN THEOREM 3 (EXACT KILLER-C 4-AP & 5-AP COUNTING LEMMA ON `W_r ⊆ F_7^n`)**: -/
theorem f7_quadLevel_killerC_counting_T4_T5 (n r : Nat) (a : Nat → Nat) (hr : r < 7)
    (ha : ∀ i, i < n → a i % 7 ≠ 0) :
    (343 * T4_quad7 n a r - (7 ^ (2 * n) : Int)) * (343 * T4_quad7 n a r - (7 ^ (2 * n) : Int)) <=
      342 * 342 * (7 ^ (3 * n) : Int) ∧
    (343 * T5_quad7 n a r - (7 ^ (2 * n) : Int)) * (343 * T5_quad7 n a r - (7 ^ (2 * n) : Int)) <=
      342 * 342 * (7 ^ (3 * n) : Int) := by
  have heq := f7_quadLevel_ap3_eq_ap4_eq_ap5 n a r
  have h3 := f7_quadLevel_killerC_counting_T3 n r a hr ha
  rw [heq.1] at h3
  rw [heq.2.1, heq.2.2]
  exact ⟨h3, h3⟩

/-! ### Part 4: Supplementary Non-Vacuity, Sharpness & Positivity Corollaries -/

/-- Non-vacuity witness: for every dimension `n : Nat` and target residue `r < 7`,
    the unit diagonal quadratic `a_i = 1` satisfies the non-degeneracy hypothesis. -/
theorem nonvacuity_f7_quadLevel_killerC (n r : Nat) (hr : r < 7) :
    ∃ a : Nat → Nat, r < 7 ∧ (∀ i, i < n → a i % 7 ≠ 0) :=
  ⟨fun _ => 1, hr, fun _ _ => by simp⟩

/-- Equality attainment at `n = 0, r = 0`: the constant `342^2` in
    `f7_quadLevel_killerC_counting_T3` is attained with equality (`342^2 = 342^2`). -/
theorem f7_quadLevel_killerC_sharp_n0 (a : Nat → Nat) :
    (343 * T3_quad7 0 a 0 - (7 ^ (2 * 0) : Int)) *
    (343 * T3_quad7 0 a 0 - (7 ^ (2 * 0) : Int)) =
      342 * 342 * (7 ^ (3 * 0) : Int) := by
  simp [T3_quad7, intFinSum, diagQuad7]

/-- Quantitative positivity corollary: since `342^2 = 116,964 < 117,649 = 7^6`,
    for every `n >= 6`, `r < 7`, and nondegenerate diagonal quadratic `Q_n`,
    every level set `W_r` has strictly positive `T3`, `T4`, and `T5` counts. -/
theorem f7_quadLevel_killerC_T5_pos_ge6 (n r : Nat) (a : Nat → Nat) (hn : 6 <= n) (hr : r < 7)
    (ha : ∀ i, i < n → a i % 7 ≠ 0) :
    0 < T3_quad7 n a r ∧ 0 < T4_quad7 n a r ∧ 0 < T5_quad7 n a r := by
  have h3 := f7_quadLevel_killerC_counting_T3 n r a hr ha
  have heq := f7_quadLevel_ap3_eq_ap4_eq_ap5 n a r
  have hpow_ge : (7 ^ 6 : Int) <= (7 ^ n : Int) := by
    have hsplit : n = 6 + (n - 6) := by omega
    rw [hsplit, Int.pow_add]
    have hpos : (1 : Int) <= (7 : Int) ^ (n - 6) := by
      induction (n - 6) with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ]
        omega
    have hm := Int.mul_le_mul_of_nonneg_left hpos (by decide : (0 : Int) <= (7 ^ 6 : Int))
    omega
  have h73_pos : (0 : Int) < (7 ^ (3 * n) : Int) := by
    induction (3 * n) with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ]
      omega
  have hstrict : 342 * 342 * (7 ^ (3 * n) : Int) < (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) := by
    have h4 : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ n : Int) * (7 ^ (3 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    rw [h4]
    have hlt : (342 * 342 : Int) < (7 ^ n : Int) := by
      have h6 : (342 * 342 : Int) < (7 ^ 6 : Int) := by decide
      omega
    exact Int.mul_lt_mul_of_pos_right hlt h73_pos
  have hT3_pos : 0 < T3_quad7 n a r := by
    by_cases hle : T3_quad7 n a r <= 0
    · exfalso
      have h72_pos : (0 : Int) < (7 ^ (2 * n) : Int) := by
        induction (2 * n) with
        | zero => simp
        | succ k ih =>
          rw [Int.pow_succ]
          omega
      have hdiff : (7 ^ (2 * n) : Int) <= (7 ^ (2 * n) : Int) - 343 * T3_quad7 n a r := by omega
      have hsq1 := Int.mul_le_mul hdiff hdiff (by omega) (by omega)
      have hsq2 : ((7 ^ (2 * n) : Int) - 343 * T3_quad7 n a r) *
                  ((7 ^ (2 * n) : Int) - 343 * T3_quad7 n a r) =
                  (343 * T3_quad7 n a r - (7 ^ (2 * n) : Int)) *
                  (343 * T3_quad7 n a r - (7 ^ (2 * n) : Int)) := by grind
      omega
    · omega
  rw [heq.1] at hT3_pos
  rw [heq.1, heq.2.1, heq.2.2]
  exact ⟨hT3_pos, hT3_pos, hT3_pos⟩

end Erdos142.F7KillerCQuadVariety
