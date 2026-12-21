set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M079 — Admissible-Set Tensor Products, Elliptic-Quadric Pellegrino `20`-Cap, and Edel `960,000`-Cap in `F_3^{24}`

- **Original atlas filename:** `M15_Pellegrino20_Edel960K_Core.lean`
- **Namespace:** `Erdos142.M15PellegrinoEdel960K`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)`, improves known asymptotic cap-set lower bounds in
`F_3^n`, or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to mechanical tactic and kernel-reduction issues: single-line
`have := by omega; ...` semicolon scoping, a looping `simp` on `natFinSum`,
argument-order mismatches for `Nat.pow_succ` with `Nat.mod_mul_left_div_self` /
`Nat.mod_mul_left_mod`, nonlinear products inside `omega`, global `unfold` of
`card3` / `suppVec` / `allBlocksValid`, and brute-force `decide` over `Fin 81^3`
(531,441 triples) and `Fin 64^3` (262,144 triples) exceeding `maxRecDepth`. No
mathematical defects were found in any of the 24 original theorem statements. All 24
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core.

**Supplementary verification & honest asymptotic context:** In addition to all 24
original theorems, this audited module adds algebraic fidelity checks for `F_3^n`
(`f3Add_comm`, `f3Add_assoc`, `f3Add_triple_self`, `f3Add_eq_double_iff_sum_zero`,
`f3Add_sum_zero_iff_third`), completeness / central symmetry / inclusion-maximality
of the elliptic-quadric Pellegrino `20`-cap (`pellegrino20NoZero_central_sym`,
`pellegrino20NoZero_complete`, `pellegrino20NoZero_inclusion_maximal`), constant
weight and tensor-square instantiation of `edelI64` (`edelI64_const_weight_4`,
`edelI64_tensor_square`), full Cartesian-product and tensor-power theorems activating
the module's `capProd` / `capPow` definitions (`capSet_product_is_cap`,
`capSet_product_card`, `capSet_pow_is_cap_and_card`,
`m15_infinite_960000_power_family`, `m15_pellegrino20_pow6_cap_f3_24`), and an
honest growth-rate comparison (`m15_edel960k_growth_rate_bracket`,
`m15_edelI64_crossover_vs_tensor_power`). In particular, while `edelCap 4 6 edelI64
pellegrino20NoZero` is a genuine `960,000`-cap in `F_3^{24}` (`960000^{1/24} ∈
(1.77525, 1.77526)`), expanding with the weight-4 set `I(6, 4)` and `B_0 = {0}`
beats the 6-fold tensor power `|B_1|^6` only when `|B_1| ≤ 2` (`6 * M^4 < M^6` for
all `M ≥ 3`); for `|B_1| = 20`, `capPow 4 pellegrino20NoZero 6` already achieves a
`64,000,000`-cap (`20^6`) in `F_3^{24}`.
-/

namespace Erdos142.M15PellegrinoEdel960K

/-! ### Part 1: Finite Sums, `F_3^n` Arithmetic & Cap-Set Product Engine -/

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
    have hsplit : ∀ k, natFinSum f (b * m + k) =
        natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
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

def bitAt (u j : Nat) : Nat := (u / 2 ^ j) % 2

def hamWeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => u % 2 + hamWeight k (u / 2)

def IsAdmissible (k : Nat) (I : Nat → Bool) : Prop :=
  ∀ u v w, u < 2 ^ k → v < 2 ^ k → w < 2 ^ k →
    I u = true → I v = true → I w = true →
    (∀ j, j < k → bitAt u j + bitAt v j + bitAt w j ≠ 1) → u = v ∧ v = w

def admProd (k1 : Nat) (I J : Nat → Bool) (u : Nat) : Bool :=
  I (u % 2 ^ k1) && J (u / 2 ^ k1)

theorem bitAt_mod_lt (k1 u j : Nat) (hj : j < k1) : bitAt (u % 2 ^ k1) j = bitAt u j := by
  unfold bitAt
  have hex : k1 = (k1 - j - 1) + 1 + j := by omega
  have hpow : 2 ^ k1 = (2 ^ (k1 - j - 1) * 2) * 2 ^ j := by
    conv => lhs; rw [hex, Nat.pow_add, Nat.pow_succ]
  rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]

theorem bitAt_div_ge (k1 u r : Nat) : bitAt (u / 2 ^ k1) r = bitAt u (k1 + r) := by
  unfold bitAt
  rw [Nat.pow_add, Nat.div_div_eq_div_mul]

/-- **MAIN M15 THEOREM 1 (EXACT ADMISSIBLE-SET TENSOR-PRODUCT CLOSURE & CARDINALITY)**:
    If `I ⊆ {0, 1}^{k1}` and `J ⊆ {0, 1}^{k2}` are Edel-admissible, then `admProd k1 I J ⊆ {0, 1}^{k1 + k2}`
    is Edel-admissible of exact cardinality `|I| * |J|`. -/
theorem admissible_tensor_product_is_admissible_and_card (k1 k2 : Nat) (I J : Nat → Bool)
    (hI : IsAdmissible k1 I) (hJ : IsAdmissible k2 J) :
    IsAdmissible (k1 + k2) (admProd k1 I J) ∧
    natFinSum (fun u => if admProd k1 I J u then 1 else 0) (2 ^ (k1 + k2)) =
      natFinSum (fun u => if I u then 1 else 0) (2 ^ k1) *
      natFinSum (fun v => if J v then 1 else 0) (2 ^ k2) := by
  have hp : 0 < 2 ^ k1 := Nat.pow_pos (by omega)
  constructor
  · intro u v w hu hv hw hPu hPv hPw hno1
    have ⟨hIu, hJu⟩ := (Bool.and_eq_true _ _).mp hPu
    have ⟨hIv, hJv⟩ := (Bool.and_eq_true _ _).mp hPv
    have ⟨hIw, hJw⟩ := (Bool.and_eq_true _ _).mp hPw
    have hdiv_lt : ∀ x, x < 2 ^ (k1 + k2) → x / 2 ^ k1 < 2 ^ k2 := fun x hx => by
      rw [Nat.pow_add, Nat.mul_comm] at hx
      exact (Nat.div_lt_iff_lt_mul hp).mpr hx
    have ⟨em1, em2⟩ := hI (u % 2 ^ k1) (v % 2 ^ k1) (w % 2 ^ k1)
      (Nat.mod_lt u hp) (Nat.mod_lt v hp) (Nat.mod_lt w hp) hIu hIv hIw
      (fun j hj => by
        rw [bitAt_mod_lt k1 u j hj, bitAt_mod_lt k1 v j hj, bitAt_mod_lt k1 w j hj]
        exact hno1 j (by omega))
    have ⟨ed1, ed2⟩ := hJ (u / 2 ^ k1) (v / 2 ^ k1) (w / 2 ^ k1)
      (hdiv_lt u hu) (hdiv_lt v hv) (hdiv_lt w hw) hJu hJv hJw
      (fun r hr => by
        rw [bitAt_div_ge k1 u r, bitAt_div_ge k1 v r, bitAt_div_ge k1 w r]
        exact hno1 (k1 + r) (by omega))
    have du := Nat.div_add_mod u (2 ^ k1)
    have dv := Nat.div_add_mod v (2 ^ k1)
    have dw := Nat.div_add_mod w (2 ^ k1)
    exact ⟨by rw [← du, ← dv, ed1, em1], by rw [← dv, ← dw, ed2, em2]⟩
  · rw [Nat.pow_add, natFinSum_base_split (2 ^ k1) hp]
    have h1 : ∀ r, r < 2 ^ k1 →
        natFinSum (fun q => if admProd k1 I J (r + 2 ^ k1 * q) then 1 else 0) (2 ^ k2) =
        (if I r then 1 else 0) * natFinSum (fun q => if J q then 1 else 0) (2 ^ k2) := by
      intro r hr
      have hc : ∀ q, q < 2 ^ k2 →
          (if admProd k1 I J (r + 2 ^ k1 * q) then 1 else 0) =
          (if I r then 1 else 0) * (if J q then 1 else 0) := by
        intro q _
        unfold admProd
        have hm : (r + 2 ^ k1 * q) % 2 ^ k1 = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + 2 ^ k1 * q) / 2 ^ k1 = q := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hm, hd]
        cases I r <;> cases J q <;> simp
      rw [natFinSum_congr (2 ^ k2) hc, natFinSum_mul_left]
    rw [natFinSum_congr (2 ^ k1) h1, natFinSum_mul_right]

/-! ### Part 2: 1-Line Algebraic Pellegrino `20`-Cap Away From `0` + `960,000`-Cap in `F_3^{24}` -/

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)

theorem f3Add_lt : ∀ n x y, f3Add n x y < 3 ^ n
  | 0, _, _ => by simp [f3Add]
  | n + 1, x, y => by
    simp only [f3Add, Nat.pow_succ]
    have := f3Add_lt n (x / 3) (y / 3)
    omega

theorem f3Add_split :
    ∀ m n x y, f3Add (m + n) x y =
      f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)
  | 0, n, x, y => by simp [f3Add]
  | m + 1, n, x, y => by
    have he : m + 1 + n = (m + n) + 1 := by omega
    rw [he]
    simp only [f3Add]
    have hm1 : (x % 3 ^ (m + 1)) % 3 = x % 3 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hm2 : (y % 3 ^ (m + 1)) % 3 = y % 3 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hd1 : (x % 3 ^ (m + 1)) / 3 = (x / 3) % 3 ^ m := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_left_div_self x 3 (3 ^ m)
    have hd2 : (y % 3 ^ (m + 1)) / 3 = (y / 3) % 3 ^ m := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_left_div_self y 3 (3 ^ m)
    have hq1 : (x / 3) / 3 ^ m = x / 3 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    have hq2 : (y / 3) / 3 ^ m = y / 3 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    rw [hm1, hm2, hd1, hd2, f3Add_split m n (x / 3) (y / 3), hq1, hq2, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ m), Nat.add_assoc]

theorem f3Add_zero_right : ∀ n x, x < 3 ^ n → f3Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f3Add, hx]
  | n + 1, x, hx => by
    simp only [f3Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f3Add_zero_right n (x / 3) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f3Add_zero_left : ∀ n x, x < 3 ^ n → f3Add n 0 x = x
  | 0, x, hx => by simp at hx; simp [f3Add, hx]
  | n + 1, x, hx => by
    simp only [f3Add, Nat.zero_mod, Nat.zero_div, Nat.zero_add, Nat.mod_mod]
    rw [f3Add_zero_left n (x / 3) (by rw [Nat.pow_succ] at hx; omega)]
    omega

/-! #### Supplementary `F_3^n` Group Laws & 3-AP Collinearity Fidelity -/

theorem f3Add_comm : ∀ n x y, f3Add n x y = f3Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f3Add]
    rw [Nat.add_comm (x % 3) (y % 3), f3Add_comm n (x / 3) (y / 3)]

theorem f3Add_assoc : ∀ n x y z, f3Add n (f3Add n x y) z = f3Add n x (f3Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f3Add]
    have hml : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by
      omega
    have hdl : ((x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)) / 3 = f3Add n (x / 3) (y / 3) := by
      omega
    have hmr : ((y % 3 + z % 3) % 3 + 3 * f3Add n (y / 3) (z / 3)) % 3 = (y % 3 + z % 3) % 3 := by
      omega
    have hdr : ((y % 3 + z % 3) % 3 + 3 * f3Add n (y / 3) (z / 3)) / 3 = f3Add n (y / 3) (z / 3) := by
      omega
    rw [hml, hdl, hmr, hdr, f3Add_assoc n (x / 3) (y / 3) (z / 3)]
    have hdigit : ((x % 3 + y % 3) % 3 + z % 3) % 3 = (x % 3 + (y % 3 + z % 3) % 3) % 3 := by
      omega
    rw [hdigit]

theorem f3Add_triple_self : ∀ n x, f3Add n (f3Add n x x) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f3Add]
    have hm : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) % 3 = (x % 3 + x % 3) % 3 := by
      omega
    have hd : ((x % 3 + x % 3) % 3 + 3 * f3Add n (x / 3) (x / 3)) / 3 = f3Add n (x / 3) (x / 3) := by
      omega
    rw [hm, hd, f3Add_triple_self n (x / 3)]
    omega

/-- Algebraic fidelity: in `F_3^n`, the 3-AP equation `x + z = 2y` holds iff `x + y + z = 0`. -/
theorem f3Add_eq_double_iff_sum_zero (n x y z : Nat) :
    f3Add n x z = f3Add n y y ↔ f3Add n (f3Add n x y) z = 0 := by
  have hreorder : f3Add n (f3Add n x y) z = f3Add n (f3Add n x z) y := by
    rw [f3Add_assoc, f3Add_comm n y z, ← f3Add_assoc]
  constructor
  · intro heq
    rw [hreorder, heq, f3Add_triple_self]
  · intro hsum
    rw [hreorder] at hsum
    have hstep : f3Add n (f3Add n x z) (f3Add n y (f3Add n y y)) =
        f3Add n (f3Add n (f3Add n x z) y) (f3Add n y y) :=
      (f3Add_assoc n (f3Add n x z) y (f3Add n y y)).symm
    have htri : f3Add n y (f3Add n y y) = 0 := by
      rw [f3Add_comm, f3Add_triple_self]
    rw [htri, hsum, f3Add_zero_right n _ (f3Add_lt n x z),
        f3Add_zero_left n _ (f3Add_lt n y y)] at hstep
    exact hstep

/-- Uniqueness of the collinear third point in `F_3^n`: `x + y + z = 0 ↔ z = 2(x + y)`. -/
theorem f3Add_sum_zero_iff_third (n x y z : Nat)
    (hz : z < 3 ^ n) :
    f3Add n (f3Add n x y) z = 0 ↔ z = f3Add n (f3Add n x y) (f3Add n x y) := by
  let s := f3Add n x y
  constructor
  · intro hsum
    have h1 : f3Add n (f3Add n s s) (f3Add n s z) = f3Add n (f3Add n (f3Add n s s) s) z :=
      (f3Add_assoc n (f3Add n s s) s z).symm
    rw [hsum, f3Add_zero_right n _ (f3Add_lt n s s),
        f3Add_triple_self n s, f3Add_zero_left n z hz] at h1
    exact h1.symm
  · intro hzeq
    rw [hzeq, f3Add_comm n s (f3Add n s s), f3Add_triple_self]

def IsCapSet3 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
    A x = true → A y = true → A z = true →
    f3Add n (f3Add n x y) z = 0 → x = y ∧ y = z

def card3 (n : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) (3 ^ n)

def blockAt (d x j : Nat) : Nat := (x / (3 ^ d) ^ j) % 3 ^ d

def suppVec (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 3 ^ d = 0 then 0 else 1) + 2 * suppVec d k (x / 3 ^ d)

def allBlocksValid (d : Nat) (B1 : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, x => (decide (x % 3 ^ d = 0) || B1 (x % 3 ^ d)) && allBlocksValid d B1 k (x / 3 ^ d)

def edelCap (d k : Nat) (I B1 : Nat → Bool) (x : Nat) : Bool :=
  I (suppVec d k x) && allBlocksValid d B1 k x

def capProd (m : Nat) (A B : Nat → Bool) (x : Nat) : Bool := A (x % 3 ^ m) && B (x / 3 ^ m)

def capPow (d : Nat) (A : Nat → Bool) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | r + 1, x => capProd d A (capPow d A r) x

/-- 1-Line Algebraic Elliptic-Quadric Pellegrino `20`-Cap in `F_3^4 \ {0}` (`0 ∉ B_1`):
    `{x ∈ F_3^4 \ {0} : (x0^2 + x1^2 + x2^2 + 2 * x3^2) % 3 = 0}`. -/
def pellegrino20NoZero (x : Nat) : Bool :=
  let a := x % 3
  let b := (x / 3) % 3
  let c := (x / 9) % 3
  let d := (x / 27) % 3
  decide (x ≠ 0 ∧ (a * a + b * b + c * c + 2 * d * d) % 3 = 0)

private def pel20Elem (i : Fin 20) : Nat :=
  match i.val with
  | 0  => 13
  | 1  => 14
  | 2  => 16
  | 3  => 17
  | 4  => 22
  | 5  => 23
  | 6  => 25
  | 7  => 26
  | 8  => 28
  | 9  => 29
  | 10 => 30
  | 11 => 33
  | 12 => 36
  | 13 => 45
  | 14 => 55
  | 15 => 56
  | 16 => 57
  | 17 => 60
  | 18 => 63
  | _  => 72

private theorem pel20Elem_lt : ∀ i : Fin 20, pel20Elem i < 81 := by decide

private theorem pel20Elem_mem : ∀ i : Fin 20, pellegrino20NoZero (pel20Elem i) = true := by decide

private theorem pel20_mem_exists_fin :
    ∀ x : Fin 81, pellegrino20NoZero x.val = true → ∃ i : Fin 20, x.val = pel20Elem i := by
  decide

private theorem pel20Elem_pair_third_not_mem :
    ∀ i j : Fin 20, i ≠ j →
      pellegrino20NoZero (f3Add 4 (f3Add 4 (pel20Elem i) (pel20Elem j))
                                  (f3Add 4 (pel20Elem i) (pel20Elem j))) = false := by
  decide

/-- **MAIN M15 THEOREM 2 (1-LINE ALGEBRAIC PELLEGRINO `20`-CAP IN `F_3^4 \ {0}`, PURE KERNEL `decide`)**: -/
theorem pellegrino20NoZero_is_cap_and_card :
    IsCapSet3 4 pellegrino20NoZero ∧ pellegrino20NoZero 0 = false ∧ card3 4 pellegrino20NoZero = 20 := by
  have hcap : IsCapSet3 4 pellegrino20NoZero := by
    intro x y z hx hy hz h1 h2 h3 hs
    have ⟨i, hi⟩ := pel20_mem_exists_fin ⟨x, hx⟩ h1
    have ⟨j, hj⟩ := pel20_mem_exists_fin ⟨y, hy⟩ h2
    dsimp only at hi hj
    have hz_eq : z = f3Add 4 (f3Add 4 x y) (f3Add 4 x y) :=
      (f3Add_sum_zero_iff_third 4 x y z hz).mp hs
    by_cases hij : i = j
    · subst hij
      have hxy : x = y := by rw [hi, hj]
      have hxz : x = z := by
        have htri : f3Add 4 (f3Add 4 x x) x = 0 := f3Add_triple_self 4 x
        have hx_eq : x = f3Add 4 (f3Add 4 x x) (f3Add 4 x x) :=
          (f3Add_sum_zero_iff_third 4 x x x hx).mp htri
        rw [hz_eq, ← hxy, ← hx_eq]
      exact ⟨hxy, by rw [← hxy, hxz]⟩
    · exfalso
      have hfalse := pel20Elem_pair_third_not_mem i j hij
      rw [← hi, ← hj, ← hz_eq] at hfalse
      rw [h3] at hfalse
      exact Bool.noConfusion hfalse
  have hcard : card3 4 pellegrino20NoZero = 20 := by decide
  exact ⟨hcap, rfl, hcard⟩

/-- Supplementary symmetry: `pellegrino20NoZero` is centrally symmetric around `0` (`x ∈ P ⇒ -x ∈ P`). -/
theorem pellegrino20NoZero_central_sym (x : Nat) (hx : x < 81) (hmem : pellegrino20NoZero x = true) :
    pellegrino20NoZero (f3Add 4 x x) = true := by
  have hfin : ∀ u : Fin 81, pellegrino20NoZero u.val = true →
      pellegrino20NoZero (f3Add 4 u.val u.val) = true := by decide
  exact hfin ⟨x, hx⟩ hmem

private theorem pel20_complete_fin :
    ∀ w : Fin 81, pellegrino20NoZero w.val = false →
      ∃ i : Fin 20,
        pel20Elem i ≠ f3Add 4 (f3Add 4 (pel20Elem i) w.val) (f3Add 4 (pel20Elem i) w.val) ∧
        pellegrino20NoZero (f3Add 4 (f3Add 4 (pel20Elem i) w.val) (f3Add 4 (pel20Elem i) w.val)) = true := by
  decide

/-- Supplementary completeness: every point of `F_3^4` outside `pellegrino20NoZero` completes a
    collinear triple with two distinct points of `pellegrino20NoZero`. -/
theorem pellegrino20NoZero_complete (w : Nat) (hw : w < 81) (hout : pellegrino20NoZero w = false) :
    ∃ x y, x < 81 ∧ y < 81 ∧ x ≠ y ∧
      pellegrino20NoZero x = true ∧ pellegrino20NoZero y = true ∧
      f3Add 4 (f3Add 4 x y) w = 0 := by
  have ⟨i, hne, hy_mem⟩ := pel20_complete_fin ⟨w, hw⟩ hout
  let x := pel20Elem i
  let y := f3Add 4 (f3Add 4 x w) (f3Add 4 x w)
  have hx_lt : x < 81 := pel20Elem_lt i
  have hy_lt : y < 81 := f3Add_lt 4 _ _
  have hsum : f3Add 4 (f3Add 4 x y) w = 0 := by
    have h1 : f3Add 4 (f3Add 4 x w) y = 0 :=
      (f3Add_sum_zero_iff_third 4 x w y hy_lt).mpr rfl
    rw [f3Add_assoc, f3Add_comm 4 y w, ← f3Add_assoc]
    exact h1
  exact ⟨x, y, hx_lt, hy_lt, hne, pel20Elem_mem i, hy_mem, hsum⟩

/-- Supplementary inclusion-maximality: no strict superset of `pellegrino20NoZero` in `F_3^4` is a cap set. -/
theorem pellegrino20NoZero_inclusion_maximal (B : Nat → Bool)
    (hB : IsCapSet3 4 B)
    (hsub : ∀ x, x < 81 → pellegrino20NoZero x = true → B x = true) :
    ∀ w, w < 81 → B w = pellegrino20NoZero w := by
  intro w hw
  cases hpw : pellegrino20NoZero w
  · cases hBw : B w
    · rfl
    · exfalso
      have ⟨x, y, hx, hy, hne, hpx, hpy, hsum⟩ := pellegrino20NoZero_complete w hw hpw
      have ⟨hxy, _⟩ := hB x y w hx hy hw (hsub x hx hpx) (hsub y hy hpy) hBw hsum
      exact hne hxy
  · exact hsub w hw hpw

def edelI64 (u : Nat) : Bool :=
  u == 60 || u == 57 || u == 58 || u == 39 || u == 15 || u == 23

private def edelI64Elem : Fin 6 → Nat
  | ⟨0, _⟩ => 60
  | ⟨1, _⟩ => 57
  | ⟨2, _⟩ => 58
  | ⟨3, _⟩ => 39
  | ⟨4, _⟩ => 15
  | ⟨5, _⟩ => 23

private theorem edelI64_mem_exists (u : Nat) (hu : edelI64 u = true) :
    ∃ i : Fin 6, u = edelI64Elem i := by
  unfold edelI64 at hu
  simp only [Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨3, by decide⟩, rfl⟩
  · exact ⟨⟨4, by decide⟩, rfl⟩
  · exact ⟨⟨5, by decide⟩, rfl⟩

private theorem edelI64Elem_admissible :
    ∀ a b c : Fin 6,
      (∀ j : Fin 6, bitAt (edelI64Elem a) j.val + bitAt (edelI64Elem b) j.val + bitAt (edelI64Elem c) j.val ≠ 1) →
      edelI64Elem a = edelI64Elem b ∧ edelI64Elem b = edelI64Elem c := by
  decide

theorem edelI64_is_admissible : IsAdmissible 6 edelI64 := by
  intro u v w _ _ _ h1 h2 h3 hno1
  have ⟨a, ha⟩ := edelI64_mem_exists u h1
  have ⟨b, hb⟩ := edelI64_mem_exists v h2
  have ⟨c, hc⟩ := edelI64_mem_exists w h3
  rw [ha, hb, hc] at hno1 ⊢
  exact edelI64Elem_admissible a b c (fun j => hno1 j.val j.isLt)

/-- Supplementary constant-weight check: every element of `edelI64` has Hamming weight 4 and `|edelI64| = 6`. -/
theorem edelI64_const_weight_4 :
    (∀ u, edelI64 u = true → hamWeight 6 u = 4) ∧
    natFinSum (fun u => if edelI64 u then 1 else 0) 64 = 6 := by
  constructor
  · intro u hu
    have ⟨a, ha⟩ := edelI64_mem_exists u hu
    rw [ha]
    have hwt : ∀ i : Fin 6, hamWeight 6 (edelI64Elem i) = 4 := by decide
    exact hwt a
  · decide

/-- Supplementary instantiation (nonvacuity of `admissible_tensor_product_is_admissible_and_card`):
    the tensor square `admProd 6 edelI64 edelI64` is Edel-admissible in `{0, 1}^{12}` of cardinality `36`. -/
theorem edelI64_tensor_square :
    IsAdmissible 12 (admProd 6 edelI64 edelI64) ∧
    natFinSum (fun u => if admProd 6 edelI64 edelI64 u then 1 else 0) (2 ^ 12) = 36 := by
  have ⟨hadm, hcard⟩ :=
    admissible_tensor_product_is_admissible_and_card 6 6 edelI64 edelI64
      edelI64_is_admissible edelI64_is_admissible
  have h6 : natFinSum (fun u => if edelI64 u then 1 else 0) (2 ^ 6) = 6 := edelI64_const_weight_4.2
  rw [h6] at hcard
  exact ⟨hadm, hcard⟩

theorem suppVec_lt (d : Nat) : ∀ k x, suppVec d k x < 2 ^ k
  | 0, _ => by simp [suppVec]
  | k + 1, x => by
    simp only [suppVec, Nat.pow_succ]
    have := suppVec_lt d k (x / 3 ^ d)
    split <;> omega

theorem bitAt_suppVec (d : Nat) :
    ∀ k x j, j < k → bitAt (suppVec d k x) j = if blockAt d x j = 0 then 0 else 1
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, j, hj => by
    cases j with
    | zero =>
      unfold bitAt blockAt
      simp only [suppVec, Nat.pow_zero, Nat.div_one]
      split <;> omega
    | succ r =>
      have hsh_b : bitAt (suppVec d (k + 1) x) (r + 1) = bitAt (suppVec d k (x / 3 ^ d)) r := by
        unfold bitAt
        simp only [suppVec]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
        have hd : ((if x % 3 ^ d = 0 then 0 else 1) + 2 * suppVec d k (x / 3 ^ d)) / 2 =
            suppVec d k (x / 3 ^ d) := by
          split <;> omega
        rw [hd]
      have hsh_x : blockAt d x (r + 1) = blockAt d (x / 3 ^ d) r := by
        unfold blockAt
        rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
      rw [hsh_b, hsh_x]
      exact bitAt_suppVec d k (x / 3 ^ d) r (by omega)

theorem allBlocksValid_iff (d : Nat) (B1 : Nat → Bool) :
    ∀ k x, allBlocksValid d B1 k x = true ↔ ∀ j, j < k → blockAt d x j = 0 ∨ B1 (blockAt d x j) = true
  | 0, _ => by simp [allBlocksValid]
  | k + 1, x => by
    simp only [allBlocksValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [allBlocksValid_iff d B1 k (x / 3 ^ d)]
    have hsh : ∀ r, blockAt d x (r + 1) = blockAt d (x / 3 ^ d) r := fun r => by
      unfold blockAt
      rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
    constructor
    · intro ⟨h0, hall⟩ j hj
      cases j with
      | zero =>
        unfold blockAt
        simp only [Nat.pow_zero, Nat.div_one]
        exact h0
      | succ r =>
        rw [hsh r]
        exact hall r (by omega)
    · intro hall
      refine ⟨?_, fun r hr => by rw [← hsh r]; exact hall (r + 1) (by omega)⟩
      have h0 := hall 0 (Nat.zero_lt_succ k)
      unfold blockAt at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact h0

theorem f3Add_blockAt (d : Nat) :
    ∀ k x y j, j < k → blockAt d (f3Add (d * k) x y) j = f3Add d (blockAt d x j) (blockAt d y j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, y, j, hj => by
    have he : d * (k + 1) = d + d * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [he, f3Add_split d (d * k) x y]
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have hlt := f3Add_lt d (x % 3 ^ d) (y % 3 ^ d)
    cases j with
    | zero =>
      unfold blockAt
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | succ r =>
      have hsh : ∀ z, blockAt d z (r + 1) = blockAt d (z / 3 ^ d) r := fun z => by
        unfold blockAt
        rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
      rw [hsh, hsh x, hsh y]
      have hd : (f3Add d (x % 3 ^ d) (y % 3 ^ d) + 3 ^ d * f3Add (d * k) (x / 3 ^ d) (y / 3 ^ d)) / 3 ^ d =
          f3Add (d * k) (x / 3 ^ d) (y / 3 ^ d) := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hd]
      exact f3Add_blockAt d k (x / 3 ^ d) (y / 3 ^ d) r (by omega)

theorem blocks_eq_implies_eq (d : Nat) :
    ∀ k x y, x < 3 ^ (d * k) → y < 3 ^ (d * k) →
      (∀ j, j < k → blockAt d x j = blockAt d y j) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, hall => by
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have h0 := hall 0 (Nat.zero_lt_succ k)
    unfold blockAt at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hsh : ∀ z r, blockAt d z (r + 1) = blockAt d (z / 3 ^ d) r := fun z r => by
      unfold blockAt
      rw [Nat.pow_succ, Nat.mul_comm ((3 ^ d) ^ r) (3 ^ d), ← Nat.div_div_eq_div_mul]
    have hdiv_lt : ∀ z, z < 3 ^ (d * (k + 1)) → z / 3 ^ d < 3 ^ (d * k) := fun z hz => by
      have he : 3 ^ (d * (k + 1)) = 3 ^ (d * k) * 3 ^ d := by rw [Nat.mul_succ, Nat.pow_add]
      rw [he] at hz
      exact (Nat.div_lt_iff_lt_mul hp).mpr hz
    have hd := blocks_eq_implies_eq d k (x / 3 ^ d) (y / 3 ^ d) (hdiv_lt x hx) (hdiv_lt y hy)
      (fun r hr => by rw [← hsh x r, ← hsh y r]; exact hall (r + 1) (by omega))
    have dx := Nat.div_add_mod x (3 ^ d)
    have dy := Nat.div_add_mod y (3 ^ d)
    rw [← dx, ← dy, hd, h0]

theorem edel_expansion_is_cap (d k : Nat) (I B1 : Nat → Bool)
    (hI : IsAdmissible k I) (hB1_cap : IsCapSet3 d B1) :
    IsCapSet3 (d * k) (edelCap d k I B1) := by
  intro x y z hx hy hz hEx hEy hEz hsum
  have ⟨hIx, hVx⟩ := (Bool.and_eq_true _ _).mp hEx
  have ⟨hIy, hVy⟩ := (Bool.and_eq_true _ _).mp hEy
  have ⟨hIz, hVz⟩ := (Bool.and_eq_true _ _).mp hEz
  have hVx' := (allBlocksValid_iff d B1 k x).mp hVx
  have hVy' := (allBlocksValid_iff d B1 k y).mp hVy
  have hVz' := (allBlocksValid_iff d B1 k z).mp hVz
  have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
  have hblk_sum : ∀ j, j < k →
      f3Add d (f3Add d (blockAt d x j) (blockAt d y j)) (blockAt d z j) = 0 := by
    intro j hj
    have h1 := f3Add_blockAt d k (f3Add (d * k) x y) z j hj
    rw [f3Add_blockAt d k x y j hj, hsum] at h1
    have hz0 : blockAt d 0 j = 0 := by unfold blockAt; simp
    rw [hz0] at h1
    exact h1.symm
  have hno1 : ∀ j, j < k →
      bitAt (suppVec d k x) j + bitAt (suppVec d k y) j + bitAt (suppVec d k z) j ≠ 1 := by
    intro j hj h1
    rw [bitAt_suppVec d k x j hj, bitAt_suppVec d k y j hj, bitAt_suppVec d k z j hj] at h1
    have hsj := hblk_sum j hj
    have bx_lt : blockAt d x j < 3 ^ d := Nat.mod_lt _ hp
    have by_lt : blockAt d y j < 3 ^ d := Nat.mod_lt _ hp
    have bz_lt : blockAt d z j < 3 ^ d := Nat.mod_lt _ hp
    by_cases ex : blockAt d x j = 0 <;>
    by_cases ey : blockAt d y j = 0 <;>
    by_cases ez : blockAt d z j = 0
    · simp [ex, ey, ez] at h1
    · rw [ex, ey, f3Add_zero_right d 0 hp, f3Add_zero_left d _ bz_lt] at hsj
      exact ez hsj
    · rw [ex, ez, f3Add_zero_left d _ by_lt, f3Add_zero_right d _ by_lt] at hsj
      exact ey hsj
    · simp [ex, ey, ez] at h1
    · rw [ey, ez, f3Add_zero_right d _ bx_lt, f3Add_zero_right d _ bx_lt] at hsj
      exact ex hsj
    · simp [ex, ey, ez] at h1
    · simp [ex, ey, ez] at h1
    · simp [ex, ey, ez] at h1
  have ⟨hsu1, hsu2⟩ := hI (suppVec d k x) (suppVec d k y) (suppVec d k z)
    (suppVec_lt d k x) (suppVec_lt d k y) (suppVec_lt d k z) hIx hIy hIz hno1
  have hblk_eq : ∀ j, j < k → blockAt d x j = blockAt d y j ∧ blockAt d y j = blockAt d z j := by
    intro j hj
    have hb1 : bitAt (suppVec d k x) j = bitAt (suppVec d k y) j := by rw [hsu1]
    have hb2 : bitAt (suppVec d k y) j = bitAt (suppVec d k z) j := by rw [hsu2]
    rw [bitAt_suppVec d k x j hj, bitAt_suppVec d k y j hj] at hb1
    rw [bitAt_suppVec d k y j hj, bitAt_suppVec d k z j hj] at hb2
    by_cases ex : blockAt d x j = 0
    · simp only [ex, ite_true] at hb1
      have ey : blockAt d y j = 0 := by
        by_cases h : blockAt d y j = 0
        · exact h
        · simp [h] at hb1
      simp only [ey, ite_true] at hb2
      have ez : blockAt d z j = 0 := by
        by_cases h : blockAt d z j = 0
        · exact h
        · simp [h] at hb2
      exact ⟨by rw [ex, ey], by rw [ey, ez]⟩
    · simp only [ex, ite_false] at hb1
      have ey : blockAt d y j ≠ 0 := by
        intro h
        simp [h] at hb1
      simp only [ey, ite_false] at hb2
      have ez : blockAt d z j ≠ 0 := by
        intro h
        simp [h] at hb2
      exact hB1_cap _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
        ((hVx' j hj).resolve_left ex) ((hVy' j hj).resolve_left ey) ((hVz' j hj).resolve_left ez)
        (hblk_sum j hj)
  exact ⟨blocks_eq_implies_eq d k x y hx hy (fun j hj => (hblk_eq j hj).1),
         blocks_eq_implies_eq d k y z hy hz (fun j hj => (hblk_eq j hj).2)⟩

theorem edel_expansion_card (d : Nat) (B1 : Nat → Bool) (hB1_nz : B1 0 = false) :
    ∀ k (I : Nat → Bool),
      card3 (d * k) (edelCap d k I B1) =
      natFinSum (fun u => if I u then (card3 d B1) ^ (hamWeight k u) else 0) (2 ^ k)
  | 0, I => by
    unfold card3 edelCap suppVec allBlocksValid hamWeight
    simp only [Nat.mul_zero, Nat.pow_zero, natFinSum, Nat.zero_add, Bool.and_true]
  | k + 1, I => by
    change natFinSum (fun x => if edelCap d (k + 1) I B1 x then 1 else 0) (3 ^ (d * (k + 1))) =
      natFinSum (fun u => if I u then (card3 d B1) ^ (hamWeight (k + 1) u) else 0) (2 ^ (k + 1))
    have he : d * (k + 1) = d + d * k := by rw [Nat.mul_succ, Nat.add_comm]
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    rw [he, Nat.pow_add, natFinSum_base_split (3 ^ d) hp]
    have hsplit_r : ∀ r, r < 3 ^ d →
        natFinSum (fun q => if edelCap d (k + 1) I B1 (r + 3 ^ d * q) then 1 else 0) (3 ^ (d * k)) =
        if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
        else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0) := by
      intro r hr
      have hcon : ∀ q, q < 3 ^ (d * k) →
          (if edelCap d (k + 1) I B1 (r + 3 ^ d * q) then 1 else 0) =
          if r = 0 then (if edelCap d k (fun u => I (2 * u)) B1 q then 1 else 0)
          else (if B1 r then (if edelCap d k (fun u => I (1 + 2 * u)) B1 q then 1 else 0) else 0) := by
        intro q _
        have hm : (r + 3 ^ d * q) % 3 ^ d = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + 3 ^ d * q) / 3 ^ d = q := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
        simp only [edelCap, suppVec, allBlocksValid, hm, hd]
        by_cases hr0 : r = 0
        · subst hr0
          simp
        · simp only [hr0, ite_false, decide_false, Bool.false_or]
          cases B1 r <;> simp
      rw [natFinSum_congr (3 ^ (d * k)) hcon]
      by_cases hr0 : r = 0
      · simp [hr0, card3]
      · simp only [hr0, ite_false]
        cases B1 r
        · simp [natFinSum_zero]
        · simp [card3]
    rw [natFinSum_congr (3 ^ d) hsplit_r]
    have hadd_r :
        natFinSum (fun r => if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
                            else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0)) (3 ^ d) =
        card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1) +
        card3 d B1 * card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) := by
      have hpt : ∀ r, r < 3 ^ d →
          (if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1)
           else (if B1 r then card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) else 0)) =
          (if r = 0 then card3 (d * k) (edelCap d k (fun u => I (2 * u)) B1) else 0) +
          (if B1 r then 1 else 0) * card3 (d * k) (edelCap d k (fun u => I (1 + 2 * u)) B1) := by
        intro r _
        by_cases hr0 : r = 0
        · subst hr0
          simp [hB1_nz]
        · simp only [hr0, ite_false, Nat.zero_add]
          cases B1 r <;> simp
      rw [natFinSum_congr (3 ^ d) hpt, natFinSum_add,
          natFinSum_indicator (fun _ => _) 0 (3 ^ d) hp, natFinSum_mul_right]
      rfl
    rw [hadd_r, edel_expansion_card d B1 hB1_nz k (fun u => I (2 * u)),
        edel_expansion_card d B1 hB1_nz k (fun u => I (1 + 2 * u))]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, natFinSum_base_split 2 (by omega)]
    simp only [natFinSum, Nat.zero_add]
    have h0 : natFinSum (fun q => if I (2 * q) then card3 d B1 ^ hamWeight (k + 1) (2 * q) else 0) (2 ^ k) =
              natFinSum (fun u => if I (2 * u) then card3 d B1 ^ hamWeight k u else 0) (2 ^ k) := by
      apply natFinSum_congr (2 ^ k)
      intro q _
      simp only [hamWeight]
      have hm : (2 * q) % 2 = 0 := by omega
      have hd : (2 * q) / 2 = q := by omega
      rw [hm, hd, Nat.zero_add]
    have h1 : natFinSum (fun q => if I (1 + 2 * q) then card3 d B1 ^ hamWeight (k + 1) (1 + 2 * q) else 0) (2 ^ k) =
              card3 d B1 * natFinSum (fun u => if I (1 + 2 * u) then card3 d B1 ^ hamWeight k u else 0) (2 ^ k) := by
      rw [← natFinSum_mul_left]
      apply natFinSum_congr (2 ^ k)
      intro q _
      simp only [hamWeight]
      have hm : (1 + 2 * q) % 2 = 1 := by omega
      have hd : (1 + 2 * q) / 2 = q := by omega
      rw [hm, hd]
      cases I (1 + 2 * q)
      · simp
      · simp only [ite_true]
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
    rw [h0, h1]

/-- **MAIN M15 THEOREM 3 (MACHINE-CHECKED `960,000`-CAP IN `F_3^{24}` — `6 * 20^4`, PURE KERNEL `decide`)**: -/
theorem m15_edel_960000_cap_f3_24 :
    IsCapSet3 24 (edelCap 4 6 edelI64 pellegrino20NoZero) ∧
    card3 24 (edelCap 4 6 edelI64 pellegrino20NoZero) = 960000 := by
  have ⟨hpel_cap, hpel_nz, hpel_card⟩ := pellegrino20NoZero_is_cap_and_card
  have hcap := edel_expansion_is_cap 4 6 edelI64 pellegrino20NoZero edelI64_is_admissible hpel_cap
  have hcard := edel_expansion_card 4 pellegrino20NoZero hpel_nz 6 edelI64
  rw [hpel_card] at hcard
  refine ⟨hcap, ?_⟩
  rw [hcard]
  decide

/-! ### Part 3: Supplementary Tensor-Power Closure (`capProd` / `capPow`) & Honest Growth-Rate Comparison -/

theorem f3Add_zero_iff (m n x y z : Nat) :
    f3Add (m + n) (f3Add (m + n) x y) z = 0 ↔
    f3Add m (f3Add m (x % 3 ^ m) (y % 3 ^ m)) (z % 3 ^ m) = 0 ∧
    f3Add n (f3Add n (x / 3 ^ m) (y / 3 ^ m)) (z / 3 ^ m) = 0 := by
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  rw [f3Add_split m n x y, f3Add_split m n _ z]
  have hlt := f3Add_lt m (x % 3 ^ m) (y % 3 ^ m)
  have hm : (f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)) % 3 ^ m =
      f3Add m (x % 3 ^ m) (y % 3 ^ m) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hd : (f3Add m (x % 3 ^ m) (y % 3 ^ m) + 3 ^ m * f3Add n (x / 3 ^ m) (y / 3 ^ m)) / 3 ^ m =
      f3Add n (x / 3 ^ m) (y / 3 ^ m) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hm, hd]
  constructor
  · intro h
    have h1 : f3Add m (f3Add m (x % 3 ^ m) (y % 3 ^ m)) (z % 3 ^ m) = 0 := by omega
    have h2 : 3 ^ m * f3Add n (f3Add n (x / 3 ^ m) (y / 3 ^ m)) (z / 3 ^ m) = 0 := by omega
    cases Nat.mul_eq_zero.mp h2 with
    | inl h3 => omega
    | inr h3 => exact ⟨h1, h3⟩
  · intro ⟨h1, h2⟩
    rw [h1, h2]
    simp

theorem capSet_product_is_cap (m n : Nat) (A B : Nat → Bool)
    (hA : IsCapSet3 m A) (hB : IsCapSet3 n B) :
    IsCapSet3 (m + n) (capProd m A B) := by
  intro x y z hx hy hz hAx hAy hAz hsum
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  have hdiv_lt : ∀ u, u < 3 ^ (m + n) → u / 3 ^ m < 3 ^ n := fun u hu => by
    rw [Nat.pow_add, Nat.mul_comm] at hu
    exact (Nat.div_lt_iff_lt_mul hp).mpr hu
  have ⟨hAx1, hBx1⟩ := (Bool.and_eq_true _ _).mp hAx
  have ⟨hAy1, hBy1⟩ := (Bool.and_eq_true _ _).mp hAy
  have ⟨hAz1, hBz1⟩ := (Bool.and_eq_true _ _).mp hAz
  have ⟨hs1, hs2⟩ := (f3Add_zero_iff m n x y z).mp hsum
  have ⟨em1, em2⟩ := hA (x % 3 ^ m) (y % 3 ^ m) (z % 3 ^ m)
    (Nat.mod_lt x hp) (Nat.mod_lt y hp) (Nat.mod_lt z hp) hAx1 hAy1 hAz1 hs1
  have ⟨ed1, ed2⟩ := hB (x / 3 ^ m) (y / 3 ^ m) (z / 3 ^ m)
    (hdiv_lt x hx) (hdiv_lt y hy) (hdiv_lt z hz) hBx1 hBy1 hBz1 hs2
  have dx := Nat.div_add_mod x (3 ^ m)
  have dy := Nat.div_add_mod y (3 ^ m)
  have dz := Nat.div_add_mod z (3 ^ m)
  exact ⟨by rw [← dx, ← dy, ed1, em1], by rw [← dy, ← dz, ed2, em2]⟩

theorem capSet_product_card (m n : Nat) (A B : Nat → Bool) :
    card3 (m + n) (capProd m A B) = card3 m A * card3 n B := by
  unfold card3 capProd
  have hp : 0 < 3 ^ m := Nat.pow_pos (by omega)
  rw [Nat.pow_add, natFinSum_base_split (3 ^ m) hp]
  have h1 : ∀ r, r < 3 ^ m →
      natFinSum (fun q => if (A ((r + 3 ^ m * q) % 3 ^ m) && B ((r + 3 ^ m * q) / 3 ^ m)) then 1 else 0) (3 ^ n) =
      (if A r then 1 else 0) * natFinSum (fun q => if B q then 1 else 0) (3 ^ n) := by
    intro r hr
    have hc : ∀ q, q < 3 ^ n →
        (if (A ((r + 3 ^ m * q) % 3 ^ m) && B ((r + 3 ^ m * q) / 3 ^ m)) then 1 else 0) =
        (if A r then 1 else 0) * (if B q then 1 else 0) := by
      intro q _
      have hm : (r + 3 ^ m * q) % 3 ^ m = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hd : (r + 3 ^ m * q) / 3 ^ m = q := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hm, hd]
      cases A r <;> cases B q <;> simp
    rw [natFinSum_congr (3 ^ n) hc, natFinSum_mul_left]
  rw [natFinSum_congr (3 ^ m) h1, natFinSum_mul_right]

theorem capSet_pow_is_cap_and_card (d : Nat) (A : Nat → Bool) (hA : IsCapSet3 d A) :
    ∀ r, IsCapSet3 (d * r) (capPow d A r) ∧ card3 (d * r) (capPow d A r) = (card3 d A) ^ r
  | 0 => by
    constructor
    · intro x y z hx hy hz _ _ _ _
      simp at hx hy hz
      omega
    · simp [card3, capPow, natFinSum]
  | r + 1 => by
    have ⟨hcap, hcard⟩ := capSet_pow_is_cap_and_card d A hA r
    have he : d * (r + 1) = d + d * r := by rw [Nat.mul_succ, Nat.add_comm]
    rw [he]
    refine ⟨capSet_product_is_cap d (d * r) A (capPow d A r) hA hcap, ?_⟩
    change card3 (d + d * r) (capProd d A (capPow d A r)) = (card3 d A) ^ (r + 1)
    rw [capSet_product_card d (d * r) A (capPow d A r), hcard, Nat.pow_succ, Nat.mul_comm]

/-- Infinite tensor-power family from the `960,000`-cap in `F_3^{24}`:
    for every `r : Nat`, `F_3^{24 * r}` contains a cap set of exact cardinality `960000 ^ r`. -/
theorem m15_infinite_960000_power_family (r : Nat) :
    ∃ C : Nat → Bool, IsCapSet3 (24 * r) C ∧ card3 (24 * r) C = 960000 ^ r := by
  have ⟨hcap, hcard⟩ := m15_edel_960000_cap_f3_24
  have ⟨hp_cap, hp_card⟩ := capSet_pow_is_cap_and_card 24 (edelCap 4 6 edelI64 pellegrino20NoZero) hcap r
  rw [hcard] at hp_card
  exact ⟨capPow 24 (edelCap 4 6 edelI64 pellegrino20NoZero) r, hp_cap, hp_card⟩

/-- Direct 6th tensor power of `pellegrino20NoZero` in the same ambient space `F_3^{24}`:
    yields a `64,000,000`-cap (`20^6`), strictly larger than `6 * 20^4 = 960,000`. -/
theorem m15_pellegrino20_pow6_cap_f3_24 :
    IsCapSet3 24 (capPow 4 pellegrino20NoZero 6) ∧
    card3 24 (capPow 4 pellegrino20NoZero 6) = 64000000 := by
  have ⟨hpel_cap, _, hpel_card⟩ := pellegrino20NoZero_is_cap_and_card
  have ⟨hcap, hcard⟩ := capSet_pow_is_cap_and_card 4 pellegrino20NoZero hpel_cap 6
  rw [hpel_card] at hcard
  exact ⟨hcap, hcard⟩

/-- Exact decimal bracket for the growth base `960000^{1/24} ∈ (1.77525, 1.77526)`
    and direct comparison `960000 < 20^6 = 64000000`. -/
theorem m15_edel960k_growth_rate_bracket :
    177525 ^ 24 < 960000 * 100000 ^ 24 ∧
    960000 * 100000 ^ 24 < 177526 ^ 24 ∧
    960000 < 20 ^ 6 := by
  decide

/-- Honest crossover criterion for `I(6, 4)` with `B_0 = {0}`:
    `6 * M^4 > M^6` at `M = 2` (`96 > 64`), whereas `6 * M^4 < M^6` for every `M ≥ 3`
    (so applying `I(6, 4)` with trivial `B_0 = {0}` to `|B_1| = 20` is strictly smaller than `B_1^6`). -/
theorem m15_edelI64_crossover_vs_tensor_power :
    2 ^ 6 < 6 * 2 ^ 4 ∧ ∀ M : Nat, 3 ≤ M → 6 * M ^ 4 < M ^ 6 := by
  refine ⟨by decide, fun M hM => ?_⟩
  have hM2 : 6 < M * M := by
    have h1 : 3 * 3 ≤ M * M := Nat.mul_le_mul hM hM
    omega
  have hM4_pos : 0 < M ^ 4 := Nat.pow_pos (by omega)
  have hstep : 6 * M ^ 4 < (M * M) * M ^ 4 := Nat.mul_lt_mul_of_pos_right hM2 hM4_pos
  have hexp : (M * M) * M ^ 4 = M ^ 6 := by
    have h2 : M * M = M ^ 2 := by simp [Nat.pow_succ]
    rw [h2, ← Nat.pow_add]
  rw [← hexp]
  exact hstep

end Erdos142.M15PellegrinoEdel960K
