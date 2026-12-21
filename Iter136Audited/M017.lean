set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M017 — Exact Bogolyubov Subspace Theorem (`V ⊆ 4A`) on `F_2^n`

- **Original atlas filename:** `F2_Bogolyubov_SubspaceCore.lean`
- **Namespace:** `Erdos142.F2Bogolyubov`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic-elaboration errors only (non-terminating `simp [h, h.symm]`
in `bitXor_comm`, over-eager `simp only [bitXor]` unfolding inner calls in
`bitXor_assoc`, inline semicolon scoping inside `by` blocks, `Int.pow` vs `Nat.pow`
mismatch on `(2 ^ n : Int)`, `subst` eliminating the bound variable `k` in
`mem_filterBelow_iff`, missing `hv` hypothesis in `orthSubspace_cons_halving`, and
deprecated `Int.ofNat_nonneg` / `Int.ofNat_pos`). No mathematical defects were found
in any of the 44 original theorem statements. All 44 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
a nontrivial non-vacuity witness (`nonvacuity_f2_bogolyubov_subspace_in_4A`) on
`F_2^4` with a proper non-subspace subset of size `7` and threshold `eta = 6`.

**Exact formal boundary:** This module unconditionally formalizes the classical
Bogolyubov (1939) Fourier subspace lemma on `F_2^n` (quadratic codimension bound
`|L| * eta^2 <= 2^n * |A|`, giving `O(alpha^{-2})` codimension when
`eta^2 ~ |A|^3 / (2^n - |A|)`): bitwise XOR group laws on `{0, ..., 2^n - 1}`,
Walsh-Hadamard orthogonality, Fourier inversion, Parseval's identity, exact
convolution-to-product identity, 4-fold convolution Fourier expansion, the exact
XOR-involution halving bound `2^n <= 2^|L| * |V_L|` for orthogonal subspaces, the
constructive large-spectrum cardinality bound, and the main theorem
`f2_bogolyubov_subspace_in_4A` proving `V ⊆ 4A` with explicit 4-tuple witnesses in
`A^4` whenever `eta^2 * (2^n - |A|) < |A|^3`. It does **not** formalize Sanders'
quasi-polynomial `O(log^4(alpha^{-1}))` Bogolyubov-Ruzsa theorem or any bound on
`r_k(N)`.
-/

namespace Erdos142.F2Bogolyubov

/-! ### Part 1: Bitwise XOR & Walsh Characters on `F_2^n` -/

def bitXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 2 = b % 2 then 0 else 1) + 2 * bitXor n (a / 2) (b / 2)

def walshChi : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, a, b => (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) * walshChi n (a / 2) (b / 2)

theorem bitXor_lt : ∀ n a b, bitXor n a b < 2 ^ n
  | 0, _, _ => by simp [bitXor]
  | n + 1, a, b => by
    simp only [bitXor, Nat.pow_succ]
    have ih := bitXor_lt n (a / 2) (b / 2)
    split <;> omega

theorem bitXor_comm : ∀ n a b, bitXor n a b = bitXor n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [bitXor]
    rw [bitXor_comm n (a / 2) (b / 2)]
    by_cases h : a % 2 = b % 2
    · simp [h]
    · have h2 : b % 2 ≠ a % 2 := fun hc => h hc.symm
      simp [h, h2]

theorem bitXor_mod2 (n a b : Nat) : bitXor (n + 1) a b % 2 = if a % 2 = b % 2 then 0 else 1 := by
  simp only [bitXor]
  split <;> omega

theorem bitXor_div2 (n a b : Nat) : bitXor (n + 1) a b / 2 = bitXor n (a / 2) (b / 2) := by
  simp only [bitXor]
  split <;> omega

theorem bitXor_zero_right : ∀ n a, a < 2 ^ n → bitXor n a 0 = a
  | 0, a, ha => by
    simp at ha
    simp [bitXor, ha]
  | n + 1, a, ha => by
    simp only [bitXor]
    have ha2 : a / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at ha
      omega
    rw [bitXor_zero_right n (a / 2) ha2]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    match hmod with
    | Or.inl h0 =>
      simp [h0]
      omega
    | Or.inr h1 =>
      simp [h1]
      omega

theorem bitXor_self : ∀ n a, bitXor n a a = 0
  | 0, _ => rfl
  | n + 1, a => by simp [bitXor, bitXor_self n (a / 2)]

theorem bitXor_assoc : ∀ n a b c, bitXor n (bitXor n a b) c = bitXor n a (bitXor n b c)
  | 0, _, _, _ => rfl
  | n + 1, a, b, c => by
    change (if bitXor (n + 1) a b % 2 = c % 2 then 0 else 1) +
        2 * bitXor n (bitXor (n + 1) a b / 2) (c / 2) =
      (if a % 2 = bitXor (n + 1) b c % 2 then 0 else 1) +
        2 * bitXor n (a / 2) (bitXor (n + 1) b c / 2)
    rw [bitXor_mod2, bitXor_div2, bitXor_mod2, bitXor_div2, bitXor_assoc n (a / 2) (b / 2) (c / 2)]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    match ha, hb, hc with
    | Or.inl h0, Or.inl h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inl h1', Or.inr h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inr h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inr h1', Or.inr h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inl h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inl h1', Or.inr h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inr h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inr h1', Or.inr h2' => simp [h0, h1', h2']

theorem bitXor_cancel_left (n a b : Nat) (hb : b < 2 ^ n) : bitXor n a (bitXor n a b) = b := by
  rw [← bitXor_assoc, bitXor_self, bitXor_comm, bitXor_zero_right n b hb]

theorem walshChi_zero_right : ∀ n a, walshChi n a 0 = 1
  | 0, _ => rfl
  | n + 1, a => by simp [walshChi, walshChi_zero_right n (a / 2)]

theorem walshChi_zero_left : ∀ n b, walshChi n 0 b = 1
  | 0, _ => rfl
  | n + 1, b => by simp [walshChi, walshChi_zero_left n (b / 2)]

theorem walshChi_comm : ∀ n a b, walshChi n a b = walshChi n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [walshChi]
    rw [walshChi_comm n (a / 2) (b / 2)]
    by_cases h : a % 2 = 1 ∧ b % 2 = 1
    · simp [h]
    · have h2 : ¬ (b % 2 = 1 ∧ a % 2 = 1) := fun hc => h ⟨hc.2, hc.1⟩
      simp [h, h2]

theorem walshChi_pm_one : ∀ n a b, walshChi n a b = 1 ∨ walshChi n a b = -1
  | 0, _, _ => Or.inl rfl
  | n + 1, a, b => by
    simp only [walshChi]
    match walshChi_pm_one n (a / 2) (b / 2) with
    | Or.inl h1 =>
      rw [h1]
      split <;> simp
    | Or.inr h2 =>
      rw [h2]
      split <;> simp

theorem walshChi_xor_right :
    ∀ n a x y, walshChi n a (bitXor n x y) = walshChi n a x * walshChi n a y
  | 0, _, _, _ => by simp [walshChi]
  | n + 1, a, x, y => by
    simp only [walshChi]
    rw [bitXor_mod2, bitXor_div2, walshChi_xor_right n (a / 2) (x / 2) (y / 2)]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    match ha, hx, hy with
    | Or.inl h0, Or.inl h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inl h1', Or.inr h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inr h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inl h0, Or.inr h1', Or.inr h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inl h1', Or.inl h2' => simp [h0, h1', h2']
    | Or.inr h0, Or.inl h1', Or.inr h2' =>
      simp [h0, h1', h2']
      grind
    | Or.inr h0, Or.inr h1', Or.inl h2' =>
      simp [h0, h1', h2']
      grind
    | Or.inr h0, Or.inr h1', Or.inr h2' =>
      simp [h0, h1', h2']
      grind

theorem walshChi_xor_left (n a b x : Nat) :
    walshChi n (bitXor n a b) x = walshChi n a x * walshChi n b x := by
  rw [walshChi_comm, walshChi_xor_right, walshChi_comm n x a, walshChi_comm n x b]

/-! ### Part 2: Finite Sums (`Nat` & `Int`), XOR Invariance & Walsh-Hadamard Core -/

private theorem natCast_two_pow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 ^ n : Int)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Int.natCast_mul, natCast_two_pow n, Int.pow_succ]
    rfl

private theorem two_pow_int_pos (n : Nat) : (0 : Int) < (2 ^ n : Int) := by
  rw [← natCast_two_pow n]
  exact Int.natCast_pos.mpr (Nat.two_pow_pos n)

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
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem intFinSum_even_odd (f : Nat → Int) :
    ∀ m, intFinSum f (2 * m) =
         intFinSum (fun i => f (2 * i)) m + intFinSum (fun i => f (2 * i + 1)) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_even_odd f m]
    omega

theorem intFinSum_xor_eq :
    ∀ n (f : Nat → Int) (t : Nat),
      intFinSum (fun x => f (bitXor n x t)) (2 ^ n) = intFinSum f (2 ^ n)
  | 0, f, t => by simp [intFinSum, bitXor]
  | n + 1, f, t => by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h2, intFinSum_even_odd, intFinSum_even_odd]
    have hbt : t % 2 = 0 ∨ t % 2 = 1 := by omega
    match hbt with
    | Or.inl ht0 =>
      have hev : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i) t) = f (2 * bitXor n i (t / 2)) := by
        intro i _
        simp only [bitXor, ht0]
        have h1 : (2 * i) % 2 = 0 := by omega
        have hd : (2 * i) / 2 = i := by omega
        simp [h1, hd]
      have hod : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i + 1) t) = f (2 * bitXor n i (t / 2) + 1) := by
        intro i _
        simp only [bitXor, ht0]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have hd : (2 * i + 1) / 2 = i := by omega
        rw [h1, hd]
        simp [Nat.add_comm]
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod,
          intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2),
          intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2)]
    | Or.inr ht1 =>
      have hev : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i) t) = f (2 * bitXor n i (t / 2) + 1) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i) % 2 = 0 := by omega
        have hd : (2 * i) / 2 = i := by omega
        simp [h1, hd, Nat.add_comm]
      have hod : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i + 1) t) = f (2 * bitXor n i (t / 2)) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have hd : (2 * i + 1) / 2 = i := by omega
        simp [h1, hd]
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod,
          intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2),
          intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2)]
      omega

theorem walsh_sum_single :
    ∀ n c, c < 2 ^ n → intFinSum (fun x => walshChi n c x) (2 ^ n) = if c = 0 then (2 ^ n : Int) else 0
  | 0, c, hc => by
    have hc0 : c = 0 := by
      simp at hc
      omega
    subst hc0
    simp [intFinSum, walshChi]
  | n + 1, c, hc => by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h2, intFinSum_even_odd]
    have hc2 : c / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hc
      omega
    have hcm : c % 2 = 0 ∨ c % 2 = 1 := by omega
    match hcm with
    | Or.inl h0 =>
      have hev : ∀ i, i < 2 ^ n → walshChi (n + 1) c (2 * i) = walshChi n (c / 2) i := by
        intro i _
        simp only [walshChi, h0]
        have hd : (2 * i) / 2 = i := by omega
        simp [hd]
      have hod : ∀ i, i < 2 ^ n → walshChi (n + 1) c (2 * i + 1) = walshChi n (c / 2) i := by
        intro i _
        simp only [walshChi, h0]
        have hd : (2 * i + 1) / 2 = i := by omega
        simp [hd]
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod, walsh_sum_single n (c / 2) hc2]
      by_cases hcd : c / 2 = 0
      · have hc0 : c = 0 := by omega
        simp [hc0]
        rw [Int.pow_succ]
        grind
      · have hcn : c ≠ 0 := by omega
        simp [hcn, hcd]
    | Or.inr h1 =>
      have hcn : c ≠ 0 := by omega
      have hev : ∀ i, i < 2 ^ n → walshChi (n + 1) c (2 * i) = walshChi n (c / 2) i := by
        intro i _
        simp only [walshChi, h1]
        have hm : (2 * i) % 2 = 0 := by omega
        have hd : (2 * i) / 2 = i := by omega
        simp [hm, hd]
      have hod : ∀ i, i < 2 ^ n → walshChi (n + 1) c (2 * i + 1) = (-1 : Int) * walshChi n (c / 2) i := by
        intro i _
        simp only [walshChi, h1]
        have hm : (2 * i + 1) % 2 = 1 := by omega
        have hd : (2 * i + 1) / 2 = i := by omega
        simp [hm, hd]
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod, intFinSum_mul_left]
      simp [hcn]
      omega

theorem walsh_orthogonality (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    intFinSum (fun x => walshChi n a x * walshChi n b x) (2 ^ n) =
      if a = b then (2 ^ n : Int) else 0 := by
  have h1 : ∀ x, x < 2 ^ n → walshChi n a x * walshChi n b x = walshChi n (bitXor n a b) x :=
    fun x _ => (walshChi_xor_left n a b x).symm
  rw [intFinSum_congr (2 ^ n) h1, walsh_sum_single n (bitXor n a b) (bitXor_lt n a b)]
  by_cases hab : a = b
  · subst hab
    simp [bitXor_self]
  · have hne : bitXor n a b ≠ 0 := by
      intro hz
      have hc := bitXor_cancel_left n a b hb
      rw [hz, bitXor_zero_right n a ha] at hc
      exact hab hc
    simp [hab, hne]

def walshHat (n : Nat) (f : Nat → Int) (gam : Nat) : Int :=
  intFinSum (fun x => f x * walshChi n gam x) (2 ^ n)

def f2Conv (n : Nat) (f g : Nat → Int) (z : Nat) : Int :=
  intFinSum (fun x => f x * g (bitXor n z x)) (2 ^ n)

theorem intFinSum_indicator_eq (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun y => if y = x0 then g y else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun y => if y = M then g y else 0) M = 0 := by
        calc intFinSum (fun y => if y = M then g y else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator_eq g x0 M (by omega)]

theorem walsh_inversion (n x : Nat) (f : Nat → Int) (hx : x < 2 ^ n) :
    intFinSum (fun gam => walshHat n f gam * walshChi n gam x) (2 ^ n) = (2 ^ n : Int) * f x := by
  unfold walshHat
  have h1 : ∀ gam, gam < 2 ^ n →
      intFinSum (fun y => f y * walshChi n gam y) (2 ^ n) * walshChi n gam x =
      intFinSum (fun y => f y * (walshChi n y gam * walshChi n x gam)) (2 ^ n) := by
    intro gam _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr (2 ^ n)
    intro y _
    rw [walshChi_comm n gam y, walshChi_comm n gam x]
    grind
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
  have h2 : ∀ y, y < 2 ^ n →
      intFinSum (fun gam => f y * (walshChi n y gam * walshChi n x gam)) (2 ^ n) =
      if y = x then (2 ^ n : Int) * f y else 0 := by
    intro y hy
    rw [intFinSum_mul_left, walsh_orthogonality n y x hy hx]
    split <;> grind
  rw [intFinSum_congr (2 ^ n) h2, intFinSum_indicator_eq (fun y => (2 ^ n : Int) * f y) x (2 ^ n) hx]

theorem walsh_parseval (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => walshHat n f gam * walshHat n f gam) (2 ^ n) =
      (2 ^ n : Int) * intFinSum (fun x => f x * f x) (2 ^ n) := by
  have h1 : ∀ gam, gam < 2 ^ n →
      walshHat n f gam * walshHat n f gam =
      intFinSum (fun x => f x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) := by
    intro gam _
    unfold walshHat
    conv =>
      lhs
      rw [← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro x _
    grind
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
  have h2 : ∀ x, x < 2 ^ n →
      intFinSum (fun gam => f x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) =
      (2 ^ n : Int) * (f x * f x) := by
    intro x hx
    rw [intFinSum_mul_left, walsh_inversion n x f hx]
    grind
  rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_left]

theorem walsh_conv (n gam : Nat) (f g : Nat → Int) :
    walshHat n (f2Conv n f g) gam = walshHat n f gam * walshHat n g gam := by
  unfold walshHat f2Conv
  have h1 : ∀ z, z < 2 ^ n →
      intFinSum (fun x => f x * g (bitXor n z x)) (2 ^ n) * walshChi n gam z =
      intFinSum (fun x => f x * walshChi n gam x * (g (bitXor n z x) * walshChi n gam (bitXor n z x))) (2 ^ n) := by
    intro z hz
    rw [← intFinSum_mul_right]
    apply intFinSum_congr (2 ^ n)
    intro x _
    have hchi : walshChi n gam x * walshChi n gam (bitXor n z x) = walshChi n gam z := by
      rw [← walshChi_xor_right, bitXor_comm n z x, bitXor_cancel_left n x z hz]
    grind
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
  have h2 : ∀ x, x < 2 ^ n →
      intFinSum (fun z => f x * walshChi n gam x * (g (bitXor n z x) * walshChi n gam (bitXor n z x))) (2 ^ n) =
      (f x * walshChi n gam x) * intFinSum (fun y => g y * walshChi n gam y) (2 ^ n) := by
    intro x _
    rw [intFinSum_mul_left, intFinSum_xor_eq n (fun y => g y * walshChi n gam y) x]
  rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_right]

/-- Exact 4-fold convolution `r4A n A x = (1_A * 1_A * 1_A * 1_A)(x)` and its Fourier identity. -/
def r2A (n : Nat) (A : Nat → Bool) : Nat → Int :=
  f2Conv n (fun x => indInt (A x)) (fun x => indInt (A x))

def r4A (n : Nat) (A : Nat → Bool) : Nat → Int :=
  f2Conv n (r2A n A) (r2A n A)

theorem f2_conv4_fourier (n x : Nat) (A : Nat → Bool) (hx : x < 2 ^ n) :
    (2 ^ n : Int) * r4A n A x =
      intFinSum (fun gam =>
        let h := walshHat n (fun y => indInt (A y)) gam
        (h * h) * (h * h) * walshChi n gam x) (2 ^ n) := by
  rw [← walsh_inversion n x (r4A n A) hx]
  apply intFinSum_congr (2 ^ n)
  intro gam _
  unfold r4A r2A
  rw [walsh_conv, walsh_conv]

/-! ### Part 3: Orthogonal Subspaces & Exact Halving Lower Bound `2^n <= 2^|L| * |V_L|` -/

def inOrthSubspace (n : Nat) (L : List Nat) (x : Nat) : Bool :=
  L.all (fun gam => decide (walshChi n gam x = 1))

theorem inOrthSubspace_iff (n : Nat) (L : List Nat) (x : Nat) :
    inOrthSubspace n L x = true ↔ ∀ gam ∈ L, walshChi n gam x = 1 := by
  unfold inOrthSubspace
  simp [List.all_eq_true]

theorem inOrthSubspace_zero (n : Nat) (L : List Nat) : inOrthSubspace n L 0 = true := by
  rw [inOrthSubspace_iff]
  intro gam _
  exact walshChi_zero_right n gam

theorem inOrthSubspace_xor (n : Nat) (L : List Nat) (x y : Nat)
    (hx : inOrthSubspace n L x = true) (hy : inOrthSubspace n L y = true) :
    inOrthSubspace n L (bitXor n x y) = true := by
  rw [inOrthSubspace_iff] at hx hy ⊢
  intro gam hg
  rw [walshChi_xor_right, hx gam hg, hy gam hg]
  rfl

def cardInt (M : Nat) (P : Nat → Bool) : Int :=
  intFinSum (fun x => indInt (P x)) M

theorem exists_of_intFinSum_ind_pos (P : Nat → Bool) :
    ∀ k, 0 < intFinSum (fun x => indInt (P x)) k → ∃ x, x < k ∧ P x = true
  | 0, h => by simp [intFinSum] at h
  | k + 1, h => by
    simp only [intFinSum] at h
    cases hpk : P k
    · simp [indInt, hpk] at h
      match exists_of_intFinSum_ind_pos P k h with
      | ⟨x, hx, hp⟩ => exact ⟨x, Nat.lt_succ_of_lt hx, hp⟩
    · exact ⟨k, Nat.lt_succ_self k, hpk⟩

/-- **EXACT XOR-INVOLUTION HALVING LEMMA**:
    Adding a single orthogonality constraint `gam` to `L` at most halves the subspace size:
      `cardInt (2^n) (inOrthSubspace n L) <= 2 * cardInt (2^n) (inOrthSubspace n (gam :: L))`. -/
theorem orthSubspace_cons_halving (n gam : Nat) (L : List Nat) :
    cardInt (2 ^ n) (inOrthSubspace n L) <= 2 * cardInt (2 ^ n) (inOrthSubspace n (gam :: L)) := by
  let V := inOrthSubspace n L
  let V_pos : Nat → Bool := fun x => V x && decide (walshChi n gam x = 1)
  let V_neg : Nat → Bool := fun x => V x && decide (walshChi n gam x = -1)
  have hcons_eq : cardInt (2 ^ n) (inOrthSubspace n (gam :: L)) = cardInt (2 ^ n) V_pos := by
    unfold cardInt
    apply intFinSum_congr (2 ^ n)
    intro x _
    unfold V_pos V inOrthSubspace
    simp [List.all_cons, Bool.and_comm]
  have hsplit : cardInt (2 ^ n) V = cardInt (2 ^ n) V_pos + cardInt (2 ^ n) V_neg := by
    unfold cardInt
    rw [← intFinSum_add]
    apply intFinSum_congr (2 ^ n)
    intro x _
    cases hv : V x
    · simp [V_pos, V_neg, indInt, hv]
    · match walshChi_pm_one n gam x with
      | Or.inl h1 => simp [V_pos, V_neg, indInt, hv, h1]
      | Or.inr hm1 => simp [V_pos, V_neg, indInt, hv, hm1]
  rw [hcons_eq, hsplit]
  by_cases hneg_pos : 0 < cardInt (2 ^ n) V_neg
  · match exists_of_intFinSum_ind_pos V_neg (2 ^ n) hneg_pos with
    | ⟨x0, _, hx0⟩ =>
      simp only [V_neg, Bool.and_eq_true, decide_eq_true_eq] at hx0
      -- Bijection `x ↦ bitXor n x x0` maps `V_neg` identically onto `V_pos`!
      have hbi : cardInt (2 ^ n) V_neg = cardInt (2 ^ n) V_pos := by
        unfold cardInt
        rw [← intFinSum_xor_eq n (fun y => indInt (V_pos y)) x0]
        apply intFinSum_congr (2 ^ n)
        intro x hx
        have hV_xor : V (bitXor n x x0) = V x := by
          cases hvx : V x
          · cases hv2 : V (bitXor n x x0)
            · rfl
            · have hback := inOrthSubspace_xor n L (bitXor n x x0) x0 hv2 hx0.1
              rw [bitXor_comm n (bitXor n x x0) x0, bitXor_comm n x x0, bitXor_cancel_left n x0 x hx] at hback
              change V x = true at hback
              rw [hback] at hvx
              contradiction
          · exact inOrthSubspace_xor n L x x0 hvx hx0.1
        have hchi_xor : walshChi n gam (bitXor n x x0) = - walshChi n gam x := by
          rw [walshChi_xor_right, hx0.2]
          grind
        unfold V_neg V_pos
        rw [hV_xor, hchi_xor]
        cases V x
        · simp [indInt]
        · match walshChi_pm_one n gam x with
          | Or.inl h1 => simp [h1, indInt]
          | Or.inr hm1 => simp [hm1, indInt]
      omega
  · have hnn : 0 <= cardInt (2 ^ n) V_neg := by
      unfold cardInt
      rw [← intFinSum_zero (2 ^ n)]
      apply intFinSum_mono (2 ^ n)
      intro x _
      cases V_neg x <;> simp [indInt]
    have hnn_p : 0 <= cardInt (2 ^ n) V_pos := by
      unfold cardInt
      rw [← intFinSum_zero (2 ^ n)]
      apply intFinSum_mono (2 ^ n)
      intro x _
      cases V_pos x <;> simp [indInt]
    omega

/-- **EXACT SUBSPACE CARDINALITY LOWER BOUND**:
    `2 ^ n <= 2 ^ L.length * cardInt (2^n) (inOrthSubspace n L)`. -/
theorem orthSubspace_card_lb (n : Nat) :
    ∀ L : List Nat, (2 ^ n : Int) <= (2 ^ L.length : Int) * cardInt (2 ^ n) (inOrthSubspace n L)
  | [] => by
    simp only [List.length_nil, Int.pow_zero, Int.one_mul]
    have hall1 : cardInt (2 ^ n) (inOrthSubspace n []) = (2 ^ n : Int) := by
      unfold cardInt
      have hc : ∀ x, x < 2 ^ n → indInt (inOrthSubspace n [] x) = 1 := fun _ _ => rfl
      rw [intFinSum_congr (2 ^ n) hc]
      have h1 : ∀ k, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih =>
          simp only [intFinSum, ih]
          omega
      rw [h1 (2 ^ n), natCast_two_pow n]
    rw [hall1]
    exact Int.le_refl _
  | gam :: L => by
    have ih := orthSubspace_card_lb n L
    have hhalf := orthSubspace_cons_halving n gam L
    have hpow_pos : (0 : Int) <= (2 ^ L.length : Int) := Int.le_of_lt (two_pow_int_pos L.length)
    have hm := Int.mul_le_mul_of_nonneg_left hhalf hpow_pos
    have hre : (2 ^ L.length : Int) * (2 * cardInt (2 ^ n) (inOrthSubspace n (gam :: L))) =
               (2 ^ (gam :: L).length : Int) * cardInt (2 ^ n) (inOrthSubspace n (gam :: L)) := by
      simp only [List.length_cons, Int.pow_succ]
      grind
    rw [hre] at hm
    exact Int.le_trans ih hm

/-! ### Part 4: Constructive Large Spectrum & Main Bogolyubov Theorem (`V ⊆ 4A`) -/

def isLargeFreq (n : Nat) (A : Nat → Bool) (eta : Int) (gam : Nat) : Bool :=
  decide (eta * eta <= walshHat n (fun x => indInt (A x)) gam * walshHat n (fun x => indInt (A x)) gam)

def filterBelow (p : Nat → Bool) : Nat → List Nat
  | 0 => []
  | k + 1 => if p k then k :: filterBelow p k else filterBelow p k

theorem mem_filterBelow_iff (p : Nat → Bool) :
    ∀ k x, x ∈ filterBelow p k ↔ x < k ∧ p x = true
  | 0, x => by simp [filterBelow]
  | k + 1, x => by
    simp only [filterBelow]
    cases hpk : p k
    · simp only [Bool.false_eq_true, ite_false]
      rw [mem_filterBelow_iff p k x]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · intro ⟨h1, h2⟩
        by_cases heq : x = k
        · subst heq
          rw [hpk] at h2
          contradiction
        · exact ⟨by omega, h2⟩
    · simp only [ite_true, List.mem_cons]
      rw [mem_filterBelow_iff p k x]
      constructor
      · intro h
        match h with
        | Or.inl heq =>
          rw [heq]
          exact ⟨Nat.lt_succ_self k, hpk⟩
        | Or.inr ⟨h1, h2⟩ => exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · intro ⟨h1, h2⟩
        by_cases heq : x = k
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, h2⟩

theorem filterBelow_length_eq_intFinSum (p : Nat → Bool) :
    ∀ k, ((filterBelow p k).length : Int) = intFinSum (fun i => indInt (p i)) k
  | 0 => rfl
  | k + 1 => by
    simp only [filterBelow, intFinSum]
    cases p k
    · simp [indInt, filterBelow_length_eq_intFinSum p k]
    · rw [← filterBelow_length_eq_intFinSum p k]
      simp only [ite_true, List.length_cons, indInt]
      omega

/-- Constructive large spectrum list `Spec_eta(A) = {γ < 2^n : walshHat(1_A, γ)^2 >= eta^2}`. -/
def largeSpecList (n : Nat) (A : Nat → Bool) (eta : Int) : List Nat :=
  filterBelow (isLargeFreq n A eta) (2 ^ n)

theorem largeSpecList_len_bound (n : Nat) (A : Nat → Bool) (eta : Int) :
    ((largeSpecList n A eta).length : Int) * (eta * eta) <= (2 ^ n : Int) * cardInt (2 ^ n) A := by
  unfold largeSpecList
  rw [filterBelow_length_eq_intFinSum]
  have hsq_eq : intFinSum (fun x => indInt (A x) * indInt (A x)) (2 ^ n) = cardInt (2 ^ n) A := by
    unfold cardInt
    apply intFinSum_congr (2 ^ n)
    intro x _
    cases A x <;> simp [indInt]
  rw [← hsq_eq, ← walsh_parseval n (fun x => indInt (A x)), ← intFinSum_mul_right (eta * eta)]
  apply intFinSum_mono (2 ^ n)
  intro gam _
  unfold isLargeFreq
  by_cases h : eta * eta <= walshHat n (fun x => indInt (A x)) gam * walshHat n (fun x => indInt (A x)) gam
  · simp only [h, decide_true]
    simp only [indInt, ite_true, Int.one_mul]
    exact h
  · simp only [h, decide_false]
    simp only [indInt, Bool.false_eq_true, ite_false, Int.zero_mul]
    exact int_sq_nonneg _

/-- Exact witness extraction from `0 < r4A n A x`: produces `a1, a2, a3, a4 ∈ A` with `a1 ⊕ a2 ⊕ a3 ⊕ a4 = x`! -/
theorem exists_of_f2Conv_pos (n x : Nat) (f g : Nat → Int)
    (hf : ∀ u, u < 2 ^ n → 0 <= f u) (hg : ∀ u, u < 2 ^ n → 0 <= g u)
    (hpos : 0 < f2Conv n f g x) :
    ∃ u, u < 2 ^ n ∧ 0 < f u ∧ 0 < g (bitXor n x u) := by
  have haux : ∀ k, k <= 2 ^ n → 0 < intFinSum (fun u => f u * g (bitXor n x u)) k →
      ∃ u, u < k ∧ 0 < f u ∧ 0 < g (bitXor n x u) := by
    intro k
    induction k with
    | zero =>
      intro _ h
      simp [intFinSum] at h
    | succ m ih =>
      intro hm hsum
      simp only [intFinSum] at hsum
      have hf_m := hf m hm
      have hg_m := hg (bitXor n x m) (bitXor_lt n x m)
      by_cases hterm : 0 < f m * g (bitXor n x m)
      · have hfp : 0 < f m := by
          by_cases h0 : f m = 0
          · rw [h0] at hterm
            simp at hterm
          · omega
        have hgp : 0 < g (bitXor n x m) := by
          by_cases h0 : g (bitXor n x m) = 0
          · rw [h0] at hterm
            simp at hterm
          · omega
        exact ⟨m, Nat.lt_succ_self m, hfp, hgp⟩
      · have hprod_nn : 0 <= f m * g (bitXor n x m) := Int.mul_nonneg hf_m hg_m
        have hpre : 0 < intFinSum (fun u => f u * g (bitXor n x u)) m := by omega
        match ih (Nat.le_of_lt hm) hpre with
        | ⟨u, hu, h1, h2⟩ => exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
  exact haux (2 ^ n) (Nat.le_refl _) hpos

theorem r2A_nonneg (n : Nat) (A : Nat → Bool) (z : Nat) : 0 <= r2A n A z := by
  unfold r2A f2Conv
  rw [← intFinSum_zero (2 ^ n)]
  apply intFinSum_mono (2 ^ n)
  intro x _
  cases hx : A x <;> cases hzx : A (bitXor n z x) <;> simp [indInt, hx, hzx]

theorem r4A_pos_imp_4tuple (n x : Nat) (A : Nat → Bool) (hx : x < 2 ^ n) (hpos : 0 < r4A n A x) :
    ∃ a1 a2 a3 a4, a1 < 2 ^ n ∧ a2 < 2 ^ n ∧ a3 < 2 ^ n ∧ a4 < 2 ^ n ∧
      A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
      bitXor n (bitXor n a1 a2) (bitXor n a3 a4) = x := by
  have hind_nn : ∀ u, u < 2 ^ n → 0 <= indInt (A u) := fun u _ => by
    cases A u <;> simp [indInt]
  match exists_of_f2Conv_pos n x (r2A n A) (r2A n A) (fun u _ => r2A_nonneg n A u) (fun u _ => r2A_nonneg n A u) hpos with
  | ⟨z, hz, hr1, hr2⟩ =>
    match exists_of_f2Conv_pos n z (fun u => indInt (A u)) (fun u => indInt (A u)) hind_nn hind_nn hr1 with
    | ⟨a1, ha1, hA1p, hA2p⟩ =>
      match exists_of_f2Conv_pos n (bitXor n x z) (fun u => indInt (A u)) (fun u => indInt (A u)) hind_nn hind_nn hr2 with
      | ⟨a3, ha3, hA3p, hA4p⟩ =>
        let a2 := bitXor n z a1
        let a4 := bitXor n (bitXor n x z) a3
        have hA1 : A a1 = true := by
          cases h : A a1
          · simp [indInt, h] at hA1p
          · rfl
        have hA2 : A a2 = true := by
          cases h : A a2
          · simp [a2, indInt, h] at hA2p
          · rfl
        have hA3 : A a3 = true := by
          cases h : A a3
          · simp [indInt, h] at hA3p
          · rfl
        have hA4 : A a4 = true := by
          cases h : A a4
          · simp [a4, indInt, h] at hA4p
          · rfl
        refine ⟨a1, a2, a3, a4, ha1, bitXor_lt n z a1, ha3, bitXor_lt n _ a3, hA1, hA2, hA3, hA4, ?_⟩
        have h12 : bitXor n a1 a2 = z := by
          unfold a2
          rw [bitXor_comm n z a1, bitXor_cancel_left n a1 z hz]
        have h34 : bitXor n a3 a4 = bitXor n x z := by
          unfold a4
          rw [bitXor_comm n (bitXor n x z) a3, bitXor_cancel_left n a3 (bitXor n x z) (bitXor_lt n x z)]
        rw [h12, h34, bitXor_comm n x z, bitXor_cancel_left n z x hx]

/-- **MAIN THEOREM (COMPLETE BOGOLYUBOV SUBSPACE THEOREM ON `F_2^n`)**:
    For EVERY `n : Nat`, EVERY subset `A : Nat → Bool` (`|A| = cardInt (2^n) A`), and EVERY threshold `eta : Int`
    satisfying `eta^2 * (2^n - |A|) < |A|^3`:
    Let `L := largeSpecList n A eta` and `V := inOrthSubspace n L`. Then:
      (1) `V` is an `F_2`-linear subspace (`V 0 = true`, `V x → V y → V (x ⊕ y)`)
      (2) `(L.length : Int) * (eta * eta) <= (2^n : Int) * |A|`
      (3) `(2^n : Int) <= (2^L.length : Int) * cardInt (2^n) V`
      (4) `V ⊆ A + A + A + A` (explicit 4-tuple witness in `A^4` for every `x ∈ V`)! -/
theorem f2_bogolyubov_subspace_in_4A (n : Nat) (A : Nat → Bool) (eta : Int)
    (hgap : (eta * eta) * ((2 ^ n : Int) - cardInt (2 ^ n) A) <
            cardInt (2 ^ n) A * cardInt (2 ^ n) A * cardInt (2 ^ n) A) :
    let L := largeSpecList n A eta
    let V := inOrthSubspace n L
    V 0 = true ∧
    (∀ x y, V x = true → V y = true → V (bitXor n x y) = true) ∧
    (L.length : Int) * (eta * eta) <= (2 ^ n : Int) * cardInt (2 ^ n) A ∧
    (2 ^ n : Int) <= (2 ^ L.length : Int) * cardInt (2 ^ n) V ∧
    (∀ x, x < 2 ^ n → V x = true →
      ∃ a1 a2 a3 a4, a1 < 2 ^ n ∧ a2 < 2 ^ n ∧ a3 < 2 ^ n ∧ a4 < 2 ^ n ∧
        A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
        bitXor n (bitXor n a1 a2) (bitXor n a3 a4) = x) := by
  dsimp only
  let L := largeSpecList n A eta
  let V := inOrthSubspace n L
  let f : Nat → Int := fun y => indInt (A y)
  have h2n_pos : (0 : Int) < (2 ^ n : Int) := two_pow_int_pos n
  have hcard_nn : 0 <= cardInt (2 ^ n) A := by
    unfold cardInt
    rw [← intFinSum_zero (2 ^ n)]
    apply intFinSum_mono (2 ^ n)
    intro x _
    cases A x <;> simp [indInt]
  have hcard_pos : 0 < cardInt (2 ^ n) A := by
    by_cases hc0 : cardInt (2 ^ n) A = 0
    · rw [hc0] at hgap
      have hnn : 0 <= (eta * eta) * ((2 ^ n : Int) - 0) :=
        Int.mul_nonneg (int_sq_nonneg eta) (by omega)
      omega
    · omega
  refine ⟨inOrthSubspace_zero n L, inOrthSubspace_xor n L,
          largeSpecList_len_bound n A eta, orthSubspace_card_lb n L, ?_⟩
  intro x hx hVx
  -- Show `0 < (2^n) * r4A n A x` by splitting `∑_{γ < 2^n} hat(γ)^4 * χ(γ, x)` at `γ = 0`, `γ ∈ L`, `γ ∉ L`!
  have hhat0 : walshHat n f 0 = cardInt (2 ^ n) A := by
    unfold walshHat cardInt f
    apply intFinSum_congr (2 ^ n)
    intro y _
    rw [walshChi_zero_left]
    grind
  have hparse : intFinSum (fun gam => walshHat n f gam * walshHat n f gam) (2 ^ n) =
                (2 ^ n : Int) * cardInt (2 ^ n) A := by
    rw [walsh_parseval n f]
    have hs : intFinSum (fun y => f y * f y) (2 ^ n) = cardInt (2 ^ n) A := by
      unfold cardInt f
      apply intFinSum_congr (2 ^ n)
      intro y _
      cases A y <;> simp [indInt]
    rw [hs]
  -- Pointwise lower bound on each frequency term `gam`:
  --   if gam = 0:  = |A|^4
  --   if gam != 0: >= -(eta^2) * walshHat(f, gam)^2!
  have hpt : ∀ gam, gam < 2 ^ n →
      (if gam = 0 then (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A)
       else -(eta * eta) * (walshHat n f gam * walshHat n f gam)) <=
      (walshHat n f gam * walshHat n f gam) * (walshHat n f gam * walshHat n f gam) * walshChi n gam x := by
    intro gam hgam
    by_cases hz : gam = 0
    · subst hz
      simp only [ite_true, hhat0, walshChi_zero_left]
      grind
    · simp only [hz, ite_false]
      by_cases hlg : isLargeFreq n A eta gam = true
      · have hmem : gam ∈ L := (mem_filterBelow_iff (isLargeFreq n A eta) (2 ^ n) gam).mpr ⟨hgam, hlg⟩
        have hchi1 : walshChi n gam x = 1 := (inOrthSubspace_iff n L x).mp hVx gam hmem
        rw [hchi1]
        have hnn1 : 0 <= (walshHat n f gam * walshHat n f gam) * (walshHat n f gam * walshHat n f gam) :=
          int_sq_nonneg _
        have hnn2 : 0 <= (eta * eta) * (walshHat n f gam * walshHat n f gam) :=
          Int.mul_nonneg (int_sq_nonneg eta) (int_sq_nonneg _)
        rw [Int.neg_mul]
        omega
      · unfold isLargeFreq at hlg
        have hlt_eta : walshHat n f gam * walshHat n f gam < eta * eta := by
          simp at hlg
          exact hlg
        have hmul : (walshHat n f gam * walshHat n f gam) * (walshHat n f gam * walshHat n f gam) <=
                    (eta * eta) * (walshHat n f gam * walshHat n f gam) :=
          Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt_eta) (int_sq_nonneg _)
        match walshChi_pm_one n gam x with
        | Or.inl h1 =>
          rw [h1]
          have hnn1 : 0 <= (walshHat n f gam * walshHat n f gam) * (walshHat n f gam * walshHat n f gam) :=
            int_sq_nonneg _
          have hnn2 : 0 <= (eta * eta) * (walshHat n f gam * walshHat n f gam) :=
            Int.mul_nonneg (int_sq_nonneg eta) (int_sq_nonneg _)
          rw [Int.neg_mul]
          omega
        | Or.inr hm1 =>
          rw [hm1]
          grind
  -- Sum the pointwise bound over `gam < 2^n`!
  have hsum_lb := intFinSum_mono (2 ^ n) hpt
  rw [← f2_conv4_fourier n x A hx] at hsum_lb
  -- Evaluate the LHS sum explicitly: `|A|^4 - eta^2 * (2^n * |A| - |A|^2)`!
  have hlhs_eval :
      intFinSum (fun gam =>
        if gam = 0 then (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A)
        else -(eta * eta) * (walshHat n f gam * walshHat n f gam)) (2 ^ n) =
      (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A) -
      (eta * eta) * ((2 ^ n : Int) * cardInt (2 ^ n) A - cardInt (2 ^ n) A * cardInt (2 ^ n) A) := by
    have hsplit_fn : ∀ gam, gam < 2 ^ n →
        (if gam = 0 then (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A)
         else -(eta * eta) * (walshHat n f gam * walshHat n f gam)) =
        (if gam = 0 then (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A) +
                         (eta * eta) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A) else 0) +
        (-(eta * eta) * (walshHat n f gam * walshHat n f gam)) := by
      intro gam _
      by_cases hz : gam = 0
      · subst hz
        simp only [ite_true, hhat0]
        rw [Int.neg_mul]
        omega
      · simp only [hz, ite_false]
        omega
    rw [intFinSum_congr (2 ^ n) hsplit_fn, intFinSum_add,
        intFinSum_indicator_eq _ 0 (2 ^ n) (Nat.two_pow_pos n),
        intFinSum_mul_left, hparse]
    grind
  rw [hlhs_eval] at hsum_lb
  -- From `hgap`: `eta^2 * (2^n - |A|) < |A|^3` -> multiply by `|A| > 0` -> `0 < (2^n) * r4A n A x`!
  have hmul_gap := Int.mul_lt_mul_of_pos_right hgap hcard_pos
  have hpos_scaled : 0 < (2 ^ n : Int) * r4A n A x := by
    have hre1 : (eta * eta) * ((2 ^ n : Int) - cardInt (2 ^ n) A) * cardInt (2 ^ n) A =
                (eta * eta) * ((2 ^ n : Int) * cardInt (2 ^ n) A - cardInt (2 ^ n) A * cardInt (2 ^ n) A) := by grind
    have hre2 : cardInt (2 ^ n) A * cardInt (2 ^ n) A * cardInt (2 ^ n) A * cardInt (2 ^ n) A =
                (cardInt (2 ^ n) A * cardInt (2 ^ n) A) * (cardInt (2 ^ n) A * cardInt (2 ^ n) A) := by grind
    rw [hre1, hre2] at hmul_gap
    omega
  have hr4_pos : 0 < r4A n A x := by
    by_cases hle : r4A n A x <= 0
    · have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h2n_pos) hle
      omega
    · omega
  exact r4A_pos_imp_4tuple n x A hx hr4_pos

/-! ### Part 5: Non-Vacuity Witness on `F_2^4` -/

/-- Non-vacuity witness for `f2_bogolyubov_subspace_in_4A`: in `F_2^4` (`2^4 = 16`),
    the proper non-subspace subset `A = {0, 1, 2, 3, 4, 5, 6}` of size `7` and
    threshold `eta = 6 > 0` satisfy `eta^2 * (2^4 - |A|) = 324 < 343 = |A|^3`,
    yield a nontrivial large spectrum (`|L| = 2`), and produce a proper subspace
    `V = {0, ..., 7}` of size `8` strictly containing `A` with `V ⊆ 4A`. -/
theorem nonvacuity_f2_bogolyubov_subspace_in_4A :
    ∃ (n : Nat) (A : Nat → Bool) (eta : Int),
      0 < eta ∧
      0 < cardInt (2 ^ n) A ∧
      cardInt (2 ^ n) A < (2 ^ n : Int) ∧
      (∃ x y, x < 2 ^ n ∧ y < 2 ^ n ∧ A x = true ∧ A y = true ∧ A (bitXor n x y) = false) ∧
      (eta * eta) * ((2 ^ n : Int) - cardInt (2 ^ n) A) <
        cardInt (2 ^ n) A * cardInt (2 ^ n) A * cardInt (2 ^ n) A ∧
      0 < (largeSpecList n A eta).length ∧
      cardInt (2 ^ n) A < cardInt (2 ^ n) (inOrthSubspace n (largeSpecList n A eta)) ∧
      cardInt (2 ^ n) (inOrthSubspace n (largeSpecList n A eta)) < (2 ^ n : Int) := by
  let A : Nat → Bool := fun x => decide (x < 7)
  refine ⟨4, A, 6, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < cardInt (2 ^ 4) A
    decide
  · show cardInt (2 ^ 4) A < (2 ^ 4 : Int)
    decide
  · exact ⟨1, 6, by omega, by omega, rfl, rfl, by decide⟩
  · show (6 * 6) * ((2 ^ 4 : Int) - cardInt (2 ^ 4) A) <
         cardInt (2 ^ 4) A * cardInt (2 ^ 4) A * cardInt (2 ^ 4) A
    decide
  · show 0 < (largeSpecList 4 A 6).length
    decide
  · show cardInt (2 ^ 4) A < cardInt (2 ^ 4) (inOrthSubspace 4 (largeSpecList 4 A 6))
    decide
  · show cardInt (2 ^ 4) (inOrthSubspace 4 (largeSpecList 4 A 6)) < (2 ^ 4 : Int)
    decide

end Erdos142.F2Bogolyubov
