set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M020 — Exact Binary Matrix Symmetry & Linear-to-Quadratic Inverse Core on `F_2^n`

- **Original atlas filename:** `F2_LinearitySymmetryCore.lean`
- **Namespace:** `Erdos142.F2LinearSymmetry`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/API/parsing issues (a looping `simp [h, h.symm]` in
`bitXor_comm`; over-eager `simp only` unfolding inside `bitXor_assoc`, `bitProd_shift`,
`intProd_swap`, and `intFinSum_swap`; symbolic-product `omega` in `matVecAux_lt`;
`conv` tactic block scoping in `getBit_matVecAux`; dependent `ite` generalization in
`sign_dotRow_eq_prod`; single-line `have ... := by ...; ...` tactic parsing in
`intFinSum_even_odd`, `intFinSum_xor_eq`, `walsh_sum_single`, `intFinSum_indicator_eq`,
and `int_weighted_max_exists`; missing `at hchi` rewrite in `matSpecSum_eq_Q4`; and the
Lean 4.36 rename `Int.ofNat_pos.mpr` -> `Int.natCast_pos.mpr` in
`linear_symm_to_quadratic_correlation`). No mathematical defects were found in any of the
55 original theorem statements. All 55 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by a concrete
non-vacuity and sharpness witness (`nonvacuity_sharp_quad_phase_F2_2`) on `F_2^2`.

**Exact formal boundary:** This module machine-checks for all `n : Nat`, binary matrices
`M, U : Nat -> Nat -> Bool`, and signed functions `f : Nat -> Int` on `F_2^n`:
(1) bitwise XOR group laws, Walsh characters, binary matrix-vector multiplication
`matVec`, exact adjointness `walshChi_matVec_adj`, XOR-linearity `walshChi_matVec_xor`,
and alternating symmetrization `walshChi_matSym` (`matSym M = M xor M^T`);
(2) classical quadratic phases `quadChi n U x = (-1)^{<U x, x>}`, the exact quadratic
derivative identity `quadChi_deriv`, and exact `U^3` quadratic-phase invariance
`f2U3_mul_quadChi_eq`;
(3) exact transpose invariance `shiftSpecSum_mat_eq_trans` and the symmetry-kernel mask
identity `shiftSpecSum_symm_mask` for `matSpecSum n f M = sum_h walshHat(d_h f, M h)^2`;
and (4) the exact identity `shiftSpecSum_symm_eq_u2_quad` equating `matSpecSum n f (matSym U)`
to `f2U2 n (f * quadChi n U)`, Walsh inversion, Parseval, `U^2 = l^4`, weighted-maximum
extraction, and the linear-to-quadratic correlation inverse bound
`linear_symm_to_quadratic_correlation`. These formalize the classical symmetry and
quadratic-phase integration step of the Gowers `U^3(F_2^n)` inverse pipeline; the
preceding Balog-Szemerédi-Gowers, Freiman/Bogolyubov, and symmetry-argument extraction of
a linear matrix `M` from `U^3` correlation are external to this module.
-/

namespace Erdos142.F2LinearSymmetry

/-! ### Part 1: Bitwise XOR, Walsh Characters & Exact Binary Matrix Algebra on `F_2^n` -/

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
    have h1 := bitXor_mod2 n a b
    have h2 := bitXor_div2 n a b
    have h3 := bitXor_mod2 n b c
    have h4 := bitXor_div2 n b c
    change (if bitXor (n + 1) a b % 2 = c % 2 then 0 else 1) +
           2 * bitXor n (bitXor (n + 1) a b / 2) (c / 2) =
           (if a % 2 = bitXor (n + 1) b c % 2 then 0 else 1) +
           2 * bitXor n (a / 2) (bitXor (n + 1) b c / 2)
    rw [h1, h2, h3, h4, bitXor_assoc n (a / 2) (b / 2) (c / 2)]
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

theorem walshChi_comm : ∀ n a b, walshChi n a b = walshChi n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [walshChi]
    rw [walshChi_comm n (a / 2) (b / 2)]
    by_cases h : a % 2 = 1 ∧ b % 2 = 1
    · simp [h.1, h.2]
    · have h2 : ¬ (b % 2 = 1 ∧ a % 2 = 1) := fun hc => h ⟨hc.2, hc.1⟩
      simp [h, h2]

theorem walshChi_sq : ∀ n a b, walshChi n a b * walshChi n a b = 1
  | 0, _, _ => by simp [walshChi]
  | n + 1, a, b => by
    simp only [walshChi]
    have ih := walshChi_sq n (a / 2) (b / 2)
    split <;> grind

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

/-- Extract the `i`-th bit of `x` as `0` or `1`. -/
def getBit (x i : Nat) : Nat := (x / 2 ^ i) % 2

theorem getBit_lt2 (x i : Nat) : getBit x i < 2 := Nat.mod_lt _ (by omega)

/-- Exact parity product `∏_{i < k} (-1)^{bit(a, i) * bit(b, i)}`. -/
def bitProd (a b : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => bitProd a b k * (if getBit a k = 1 ∧ getBit b k = 1 then -1 else 1)

theorem bitProd_shift (a b : Nat) :
    ∀ k, bitProd a b (k + 1) = (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) * bitProd (a / 2) (b / 2) k
  | 0 => by simp [bitProd, getBit]
  | k + 1 => by
    change bitProd a b (k + 1) * (if getBit a (k + 1) = 1 ∧ getBit b (k + 1) = 1 then -1 else 1) =
           (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) *
           (bitProd (a / 2) (b / 2) k * (if getBit (a / 2) k = 1 ∧ getBit (b / 2) k = 1 then -1 else 1))
    rw [bitProd_shift a b k]
    have hga : getBit a (k + 1) = getBit (a / 2) k := by
      unfold getBit
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hgb : getBit b (k + 1) = getBit (b / 2) k := by
      unfold getBit
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hga, hgb]
    grind

theorem walshChi_eq_bitProd : ∀ n a b, walshChi n a b = bitProd a b n
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [walshChi]
    rw [walshChi_eq_bitProd n (a / 2) (b / 2), ← bitProd_shift]

/-- Matrix-vector product `(M x) ∈ {0, ..., 2^n - 1}` where `M : Nat → Nat → Bool` is an `n × n`
    binary matrix (`M i j = true` means entry `(i, j)` is `1`). -/
def dotRow (M : Nat → Nat → Bool) (x : Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (dotRow M x i k + if M i k && (getBit x k == 1) then 1 else 0) % 2

def matVecAux (n : Nat) (M : Nat → Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => matVecAux n M x k + dotRow M x k n * 2 ^ k

def matVec (n : Nat) (M : Nat → Nat → Bool) (x : Nat) : Nat :=
  matVecAux n M x n

def matTrans (M : Nat → Nat → Bool) (i j : Nat) : Bool := M j i

def matSym (M : Nat → Nat → Bool) (i j : Nat) : Bool :=
  (M i j && !M j i) || (!M i j && M j i)

theorem dotRow_lt2 (M : Nat → Nat → Bool) (x i : Nat) : ∀ k, dotRow M x i k < 2
  | 0 => by simp [dotRow]
  | k + 1 => by
    simp only [dotRow]
    exact Nat.mod_lt _ (by omega)

theorem matVecAux_lt (n : Nat) (M : Nat → Nat → Bool) (x : Nat) :
    ∀ k, matVecAux n M x k < 2 ^ k
  | 0 => by simp [matVecAux]
  | k + 1 => by
    simp only [matVecAux, Nat.pow_succ]
    have ih := matVecAux_lt n M x k
    have hd := dotRow_lt2 M x k n
    have hd01 : dotRow M x k n = 0 ∨ dotRow M x k n = 1 := by omega
    match hd01 with
    | Or.inl h0 =>
      rw [h0]
      omega
    | Or.inr h1 =>
      rw [h1]
      omega

theorem matVec_lt (n : Nat) (M : Nat → Nat → Bool) (x : Nat) : matVec n M x < 2 ^ n :=
  matVecAux_lt n M x n

theorem getBit_matVecAux (n : Nat) (M : Nat → Nat → Bool) (x : Nat) :
    ∀ k i, i < k → getBit (matVecAux n M x k) i = dotRow M x i n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    simp only [matVecAux]
    by_cases heq : i = k
    · subst heq
      unfold getBit
      have hlt : matVecAux n M x i < 2 ^ i := matVecAux_lt n M x i
      have hdiv : (matVecAux n M x i + dotRow M x i n * 2 ^ i) / 2 ^ i = dotRow M x i n := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (dotRow_lt2 M x i n)]
    · have hlt : i < k := by omega
      have ih := getBit_matVecAux n M x k i hlt
      unfold getBit at ih ⊢
      have hsplit : 2 ^ k = 2 * 2 ^ (k - 1 - i) * 2 ^ i := by
        have he : k = (k - 1 - i) + 1 + i := by omega
        calc 2 ^ k = 2 ^ ((k - 1 - i) + 1 + i) := by rw [← he]
          _ = 2 ^ (k - 1 - i) * 2 ^ 1 * 2 ^ i := by rw [Nat.pow_add, Nat.pow_add]
          _ = 2 * 2 ^ (k - 1 - i) * 2 ^ i := by
                rw [Nat.pow_one]
                grind
      have hdiv : (matVecAux n M x k + dotRow M x k n * 2 ^ k) / 2 ^ i =
                  matVecAux n M x k / 2 ^ i + 2 * (dotRow M x k n * 2 ^ (k - 1 - i)) := by
        have hm : dotRow M x k n * 2 ^ k = (2 * (dotRow M x k n * 2 ^ (k - 1 - i))) * 2 ^ i := by
          rw [hsplit]
          grind
        rw [hm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih

theorem getBit_matVec (n : Nat) (M : Nat → Nat → Bool) (x i : Nat) (hi : i < n) :
    getBit (matVec n M x) i = dotRow M x i n :=
  getBit_matVecAux n M x n i hi

/-- Exact bilinear parity product `∏_{i < m} ∏_{j < k} (-1)^{M i j * bit(x, j) * bit(y, i)}`. -/
def intProd (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => intProd f k * f k

private theorem intProd_one : ∀ k, intProd (fun _ => (1 : Int)) k = 1
  | 0 => rfl
  | k + 1 => by simp [intProd, intProd_one k]

theorem intProd_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intProd f k = intProd g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intProd]
    rw [intProd_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intProd_mul (f g : Nat → Int) :
    ∀ k, intProd (fun i => f i * g i) k = intProd f k * intProd g k
  | 0 => by simp [intProd]
  | k + 1 => by
    simp only [intProd]
    rw [intProd_mul f g k]
    grind

theorem intProd_swap (F : Nat → Nat → Int) :
    ∀ m k, intProd (fun i => intProd (fun j => F i j) k) m =
           intProd (fun j => intProd (fun i => F i j) m) k
  | 0, k => by
    simp only [intProd]
    rw [intProd_one]
  | m + 1, k => by
    simp only [intProd]
    rw [intProd_swap F m k, intProd_mul (fun j => intProd (fun i => F i j) m) (fun j => F m j) k]

theorem sign_dotRow_eq_prod (M : Nat → Nat → Bool) (x i : Nat) (byi : Nat) :
    ∀ k, (if dotRow M x i k = 1 ∧ byi = 1 then (-1 : Int) else 1) =
         intProd (fun j => if M i j && (getBit x j == 1) && (byi == 1) then (-1 : Int) else 1) k
  | 0 => by simp [dotRow, intProd]
  | k + 1 => by
    simp only [dotRow, intProd]
    rw [← sign_dotRow_eq_prod M x i byi k]
    have hd : dotRow M x i k = 0 ∨ dotRow M x i k = 1 := by
      have := dotRow_lt2 M x i k
      omega
    rcases Bool.eq_false_or_eq_true (M i k) with hM | hM <;>
      by_cases hx : getBit x k = 1 <;>
      by_cases hy : byi = 1 <;>
      match hd with
      | Or.inl h0 => simp [hM, h0, hx, hy]
      | Or.inr h1 => simp [hM, h1, hx, hy]

/-- Exact bilinear expansion of `walshChi n (matVec n M x) y` as a double product! -/
theorem walshChi_matVec_eq_prod2 (n : Nat) (M : Nat → Nat → Bool) (x y : Nat) :
    walshChi n (matVec n M x) y =
      intProd (fun i => intProd (fun j =>
        if M i j && (getBit x j == 1) && (getBit y i == 1) then (-1 : Int) else 1) n) n := by
  rw [walshChi_eq_bitProd]
  have haux : ∀ k, k ≤ n →
      bitProd (matVec n M x) y k =
      intProd (fun i => intProd (fun j =>
        if M i j && (getBit x j == 1) && (getBit y i == 1) then (-1 : Int) else 1) n) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ r ihr =>
      intro hr
      simp only [bitProd, intProd]
      rw [ihr (Nat.le_of_lt hr), getBit_matVec n M x r hr, sign_dotRow_eq_prod M x r (getBit y r) n]
  exact haux n (Nat.le_refl n)

/-- **EXACT ADJOINTNESS OF BINARY MATRIX MULTIPLICATION**:
    `walshChi n (matVec n M x) y = walshChi n x (matVec n (matTrans M) y)`. -/
theorem walshChi_matVec_adj (n : Nat) (M : Nat → Nat → Bool) (x y : Nat) :
    walshChi n (matVec n M x) y = walshChi n x (matVec n (matTrans M) y) := by
  rw [walshChi_matVec_eq_prod2, walshChi_comm n x (matVec n (matTrans M) y),
      walshChi_matVec_eq_prod2, intProd_swap]
  apply intProd_congr n
  intro j _
  apply intProd_congr n
  intro i _
  unfold matTrans
  rcases Bool.eq_false_or_eq_true (M i j) with hM | hM <;>
    by_cases hx : getBit x j = 1 <;>
    by_cases hy : getBit y i = 1 <;>
    simp [hM, hx, hy]

/-- Exact XOR-linearity of `matVec` inside `walshChi`:
    `walshChi n (matVec n M (bitXor n x h)) y = walshChi n (matVec n M x) y * walshChi n (matVec n M h) y`. -/
theorem walshChi_matVec_xor (n : Nat) (M : Nat → Nat → Bool) (x h y : Nat) :
    walshChi n (matVec n M (bitXor n x h)) y =
      walshChi n (matVec n M x) y * walshChi n (matVec n M h) y := by
  rw [walshChi_matVec_adj, walshChi_xor_left, ← walshChi_matVec_adj, ← walshChi_matVec_adj]

/-- Exact symmetrization identity:
    `walshChi n (matVec n (matSym U) h) x = walshChi n (matVec n U h) x * walshChi n (matVec n U x) h`. -/
theorem walshChi_matSym (n : Nat) (U : Nat → Nat → Bool) (h x : Nat) :
    walshChi n (matVec n (matSym U) h) x =
      walshChi n (matVec n U h) x * walshChi n (matVec n U x) h := by
  rw [walshChi_matVec_eq_prod2, walshChi_matVec_eq_prod2,
      walshChi_matVec_adj n U x h, walshChi_comm n x (matVec n (matTrans U) h),
      walshChi_matVec_eq_prod2, ← intProd_mul]
  apply intProd_congr n
  intro i _
  rw [← intProd_mul]
  apply intProd_congr n
  intro j _
  unfold matSym matTrans
  rcases Bool.eq_false_or_eq_true (U i j) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (U j i) with h2 | h2 <;>
    by_cases hh : getBit h j = 1 <;>
    by_cases hx : getBit x i = 1 <;>
    simp [h1, h2, hh, hx]

/-! ### Part 2: Exact Quadratic Derivative Identity & `U^3` Quadratic Phase Invariance -/

/-- Exact classical quadratic phase `(-1)^{⟨U x, x⟩}` on `F_2^n`. -/
def quadChi (n : Nat) (U : Nat → Nat → Bool) (x : Nat) : Int :=
  walshChi n (matVec n U x) x

theorem quadChi_sq (n : Nat) (U : Nat → Nat → Bool) (x : Nat) :
    quadChi n U x * quadChi n U x = 1 :=
  walshChi_sq n (matVec n U x) x

/-- **THEOREM 1 (EXACT QUADRATIC PHASE DERIVATIVE IDENTITY ON `F_2^n`)**:
    For EVERY binary matrix `U` and EVERY `x, h : Nat`:
      `quadChi n U x * quadChi n U (x ⊕ h) = quadChi n U h * walshChi n (matVec n (matSym U) h) x`. -/
theorem quadChi_deriv (n : Nat) (U : Nat → Nat → Bool) (x h : Nat) :
    quadChi n U x * quadChi n U (bitXor n x h) =
      quadChi n U h * walshChi n (matVec n (matSym U) h) x := by
  unfold quadChi
  rw [walshChi_matVec_xor, walshChi_xor_right, walshChi_xor_right, walshChi_matSym]
  have hsq : walshChi n (matVec n U x) x * walshChi n (matVec n U x) x = 1 := walshChi_sq n _ _
  grind

/-! ### Part 3: Signed Sums, `U^2`, `U^3` Quadratic Invariance & Linear-to-Quadratic Inverse -/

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
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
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
          intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2), intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2)]
    | Or.inr ht1 =>
      have hev : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i) t) = f (2 * bitXor n i (t / 2) + 1) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i) % 2 = 0 := by omega
        have hd : (2 * i) / 2 = i := by omega
        rw [h1, hd]
        simp [Nat.add_comm]
      have hod : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i + 1) t) = f (2 * bitXor n i (t / 2)) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have hd : (2 * i + 1) / 2 = i := by omega
        simp [h1, hd]
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod,
          intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2), intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2)]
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

def f2Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int :=
  f x * f (bitXor n x h)

def L2sq (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) (2 ^ n)

def f2U2 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h =>
    intFinSum (fun x => f2Deriv n f h x) (2 ^ n) *
    intFinSum (fun x => f2Deriv n f h x) (2 ^ n)) (2 ^ n)

def f2U3 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => f2U2 n (f2Deriv n f h)) (2 ^ n)

/-- **THEOREM 2 (EXACT `U^3` QUADRATIC PHASE INVARIANCE ON `F_2^n`)**:
    Multiplying `f` by ANY quadratic phase `quadChi n U` leaves `f2U3` completely unchanged! -/
theorem f2U3_mul_quadChi_eq (n : Nat) (f : Nat → Int) (U : Nat → Nat → Bool) :
    f2U3 n (fun x => f x * quadChi n U x) = f2U3 n f := by
  unfold f2U3 f2U2
  apply intFinSum_congr (2 ^ n)
  intro h1 _
  apply intFinSum_congr (2 ^ n)
  intro h2 _
  have hinner :
      intFinSum (fun x => f2Deriv n (f2Deriv n (fun y => f y * quadChi n U y) h1) h2 x) (2 ^ n) =
      walshChi n (matVec n (matSym U) h1) h2 *
      intFinSum (fun x => f2Deriv n (f2Deriv n f h1) h2 x) (2 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro x _
    unfold f2Deriv
    have hd1 : quadChi n U x * quadChi n U (bitXor n x h1) =
               quadChi n U h1 * walshChi n (matVec n (matSym U) h1) x := quadChi_deriv n U x h1
    have hd2 : quadChi n U (bitXor n x h2) * quadChi n U (bitXor n (bitXor n x h2) h1) =
               quadChi n U h1 * walshChi n (matVec n (matSym U) h1) (bitXor n x h2) :=
      quadChi_deriv n U (bitXor n x h2) h1
    have hqsq : quadChi n U h1 * quadChi n U h1 = 1 := quadChi_sq n U h1
    have hchi_mul : walshChi n (matVec n (matSym U) h1) x * walshChi n (matVec n (matSym U) h1) (bitXor n x h2) =
                    walshChi n (matVec n (matSym U) h1) h2 := by
      rw [walshChi_xor_right]
      have hsq := walshChi_sq n (matVec n (matSym U) h1) x
      grind
    have hre : (f x * quadChi n U x * (f (bitXor n x h1) * quadChi n U (bitXor n x h1))) *
               (f (bitXor n x h2) * quadChi n U (bitXor n x h2) *
                (f (bitXor n (bitXor n x h2) h1) * quadChi n U (bitXor n (bitXor n x h2) h1))) =
               ((quadChi n U x * quadChi n U (bitXor n x h1)) *
                (quadChi n U (bitXor n x h2) * quadChi n U (bitXor n (bitXor n x h2) h1))) *
               (f x * f (bitXor n x h1) * (f (bitXor n x h2) * f (bitXor n (bitXor n x h2) h1))) := by grind
    rw [hre, hd1, hd2]
    have hre2 : (quadChi n U h1 * walshChi n (matVec n (matSym U) h1) x) *
                (quadChi n U h1 * walshChi n (matVec n (matSym U) h1) (bitXor n x h2)) =
                (quadChi n U h1 * quadChi n U h1) *
                (walshChi n (matVec n (matSym U) h1) x * walshChi n (matVec n (matSym U) h1) (bitXor n x h2)) := by grind
    rw [hre2, hqsq, hchi_mul]
    grind
  rw [hinner]
  have hsq := walshChi_sq n (matVec n (matSym U) h1) h2
  grind

/-- **THEOREM 3 (EXACT TRANSPOSE INVARIANCE & SYMMETRY-KERNEL MASK IDENTITY)**:
    For EVERY binary matrix `M` (with `K = matSym M = M ⊕ M^T`) and EVERY `f : Nat → Int`:
      `∑_h walshHat(∂_h f, M h)^2 = ∑_a walshHat(∂_a f, M^T a)^2`
      `= ∑_{a, b} (if χ(K a, b) = 1 then Q_f(a, b) * χ(M a, b) else 0)`. -/
def matSpecSum (n : Nat) (f : Nat → Int) (M : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => walshHat n (f2Deriv n f h) (matVec n M h) * walshHat n (f2Deriv n f h) (matVec n M h)) (2 ^ n)

def Q4 (n : Nat) (f : Nat → Int) (a b : Nat) : Int :=
  intFinSum (fun x => f2Deriv n f a x * f2Deriv n f a (bitXor n x b)) (2 ^ n)

theorem Q4_symm (n : Nat) (f : Nat → Int) (a b : Nat) : Q4 n f a b = Q4 n f b a := by
  unfold Q4 f2Deriv
  apply intFinSum_congr (2 ^ n)
  intro x _
  have hm : bitXor n (bitXor n x b) a = bitXor n (bitXor n x a) b := by
    rw [bitXor_assoc, bitXor_comm n b a, ← bitXor_assoc]
  rw [hm]
  grind

theorem matSpecSum_eq_Q4 (n : Nat) (f : Nat → Int) (M : Nat → Nat → Bool) :
    matSpecSum n f M =
      intFinSum (fun a => intFinSum (fun b => Q4 n f a b * walshChi n (matVec n M a) b) (2 ^ n)) (2 ^ n) := by
  unfold matSpecSum
  apply intFinSum_congr (2 ^ n)
  intro a _
  unfold walshHat
  rw [← intFinSum_mul_right]
  have hinner : ∀ x, x < 2 ^ n →
      (f2Deriv n f a x * walshChi n (matVec n M a) x) *
      intFinSum (fun y => f2Deriv n f a y * walshChi n (matVec n M a) y) (2 ^ n) =
      intFinSum (fun b => (f2Deriv n f a x * f2Deriv n f a (bitXor n x b)) * walshChi n (matVec n M a) b) (2 ^ n) := by
    intro x _
    rw [← intFinSum_xor_eq n (fun y => f2Deriv n f a y * walshChi n (matVec n M a) y) x, ← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro b hb
    have hchi : walshChi n (matVec n M a) x * walshChi n (matVec n M a) (bitXor n x b) = walshChi n (matVec n M a) b := by
      rw [← walshChi_xor_right, bitXor_cancel_left n x b hb]
    rw [bitXor_comm n b x]
    grind
  rw [intFinSum_congr (2 ^ n) hinner, intFinSum_swap]
  apply intFinSum_congr (2 ^ n)
  intro b _
  rw [intFinSum_mul_right]
  rfl

theorem shiftSpecSum_mat_eq_trans (n : Nat) (f : Nat → Int) (M : Nat → Nat → Bool) :
    matSpecSum n f M = matSpecSum n f (matTrans M) := by
  rw [matSpecSum_eq_Q4 n f M, matSpecSum_eq_Q4 n f (matTrans M), intFinSum_swap]
  apply intFinSum_congr (2 ^ n)
  intro b _
  apply intFinSum_congr (2 ^ n)
  intro a _
  rw [Q4_symm n f a b, walshChi_matVec_adj n M a b, walshChi_comm]

theorem shiftSpecSum_symm_mask (n : Nat) (f : Nat → Int) (M : Nat → Nat → Bool) :
    matSpecSum n f M =
      intFinSum (fun a => intFinSum (fun b =>
        if walshChi n (matVec n (matSym M) a) b = 1 then Q4 n f a b * walshChi n (matVec n M a) b else 0) (2 ^ n)) (2 ^ n) := by
  have h2 : 2 * matSpecSum n f M =
      2 * intFinSum (fun a => intFinSum (fun b =>
        if walshChi n (matVec n (matSym M) a) b = 1 then Q4 n f a b * walshChi n (matVec n M a) b else 0) (2 ^ n)) (2 ^ n) := by
    have hsum : 2 * matSpecSum n f M = matSpecSum n f M + matSpecSum n f (matTrans M) := by
      rw [← shiftSpecSum_mat_eq_trans n f M]
      omega
    rw [hsum, matSpecSum_eq_Q4 n f M, matSpecSum_eq_Q4 n f (matTrans M), ← intFinSum_add, ← intFinSum_mul_left 2]
    apply intFinSum_congr (2 ^ n)
    intro a _
    rw [← intFinSum_add, ← intFinSum_mul_left 2]
    apply intFinSum_congr (2 ^ n)
    intro b _
    have htrans_chi : walshChi n (matVec n (matTrans M) a) b =
                      walshChi n (matVec n M a) b * walshChi n (matVec n (matSym M) a) b := by
      have h1 := walshChi_matSym n M a b
      rw [walshChi_matVec_adj n M b a, walshChi_comm n b (matVec n (matTrans M) a)] at h1
      have hsq := walshChi_sq n (matVec n M a) b
      grind
    rw [htrans_chi]
    match walshChi_pm_one n (matVec n (matSym M) a) b with
    | Or.inl h1 =>
      simp [h1]
      grind
    | Or.inr hm1 =>
      simp [hm1]
      grind
  omega

/-! ### Part 4: Main Theorem — Exact Linear-to-Quadratic Correlation Inverse on `F_2^n` -/

/-- **THEOREM 4A (EXACT SYMMETRIC LINEAR DERIVATIVE SPECTRUM = QUADRATICALLY TWISTED `U^2`)**:
    For EVERY binary matrix `U` (setting `S = matSym U = U ⊕ U^T`) and EVERY `f : Nat → Int`:
      `matSpecSum n f (matSym U) = f2U2 n (fun x => f x * quadChi n U x)`. -/
theorem shiftSpecSum_symm_eq_u2_quad (n : Nat) (f : Nat → Int) (U : Nat → Nat → Bool) :
    matSpecSum n f (matSym U) = f2U2 n (fun x => f x * quadChi n U x) := by
  unfold matSpecSum f2U2
  apply intFinSum_congr (2 ^ n)
  intro h _
  have hinner :
      intFinSum (fun x => f2Deriv n (fun y => f y * quadChi n U y) h x) (2 ^ n) =
      quadChi n U h * walshHat n (f2Deriv n f h) (matVec n (matSym U) h) := by
    unfold walshHat
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro x _
    unfold f2Deriv
    have hd := quadChi_deriv n U x h
    grind
  rw [hinner]
  have hsq := quadChi_sq n U h
  grind

-- Helper: Parseval + `U^2 = ℓ^4` + weighted max extraction for Theorem 4B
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
    intFinSum (fun gam => walshHat n f gam * walshHat n f gam) (2 ^ n) = (2 ^ n : Int) * L2sq n f := by
  unfold L2sq
  have h1 : ∀ gam, gam < 2 ^ n →
      walshHat n f gam * walshHat n f gam = intFinSum (fun x => f x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) := by
    intro gam _
    unfold walshHat
    conv => lhs; rw [← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro x _
    grind
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
  have h2 : ∀ x, x < 2 ^ n →
      intFinSum (fun gam => f x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) = (2 ^ n : Int) * (f x * f x) := by
    intro x hx
    rw [intFinSum_mul_left, walsh_inversion n x f hx]
    grind
  rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_left]

theorem walsh_u2_eq_l4 (n : Nat) (g : Nat → Int) :
    (2 ^ n : Int) * f2U2 n g =
      intFinSum (fun gam => (walshHat n g gam * walshHat n g gam) * (walshHat n g gam * walshHat n g gam)) (2 ^ n) := by
  let conv_gg : Nat → Int := fun z => intFinSum (fun x => g x * g (bitXor n z x)) (2 ^ n)
  have hhat_c : ∀ gam, walshHat n conv_gg gam = walshHat n g gam * walshHat n g gam := by
    intro gam
    unfold walshHat conv_gg
    have h1 : ∀ z, z < 2 ^ n →
        intFinSum (fun x => g x * g (bitXor n z x)) (2 ^ n) * walshChi n gam z =
        intFinSum (fun x => g x * walshChi n gam x * (g (bitXor n z x) * walshChi n gam (bitXor n z x))) (2 ^ n) := by
      intro z hz
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (2 ^ n)
      intro x _
      have hc : walshChi n gam x * walshChi n gam (bitXor n z x) = walshChi n gam z := by
        rw [← walshChi_xor_right, bitXor_comm n z x, bitXor_cancel_left n x z hz]
      grind
    rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
    have h2 : ∀ x, x < 2 ^ n →
        intFinSum (fun z => g x * walshChi n gam x * (g (bitXor n z x) * walshChi n gam (bitXor n z x))) (2 ^ n) =
        (g x * walshChi n gam x) * intFinSum (fun y => g y * walshChi n gam y) (2 ^ n) := by
      intro x _
      rw [intFinSum_mul_left, intFinSum_xor_eq n (fun y => g y * walshChi n gam y) x]
    rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_right]
  have hceq : f2U2 n g = L2sq n conv_gg := by
    unfold f2U2 L2sq conv_gg f2Deriv
    apply intFinSum_congr (2 ^ n)
    intro h _
    have hc : intFinSum (fun x => g x * g (bitXor n x h)) (2 ^ n) =
              intFinSum (fun x => g x * g (bitXor n h x)) (2 ^ n) :=
      intFinSum_congr (2 ^ n) (fun x _ => by rw [bitXor_comm])
    rw [hc]
  rw [hceq, ← walsh_parseval n conv_gg]
  apply intFinSum_congr (2 ^ n)
  intro gam _
  rw [hhat_c gam]

theorem int_weighted_max_exists (w v : Nat → Int) (M : Int) (k : Nat)
    (hw : ∀ i, i < k → 0 <= w i) (hw_pos : 0 < intFinSum w k) (hM : M <= intFinSum (fun i => w i * v i) k) :
    ∃ i, i < k ∧ M <= intFinSum w k * v i := by
  by_cases hex : ∃ i, i < k ∧ M <= intFinSum w k * v i
  · exact hex
  · exfalso
    have hall : ∀ i, i < k → intFinSum w k * v i < M := by
      intro i hi
      by_cases hle : M <= intFinSum w k * v i
      · exact absurd ⟨i, hi, hle⟩ hex
      · omega
    have hstrict : ∀ m, m <= k → 0 < intFinSum w m →
        intFinSum (fun i => w i * (intFinSum w k * v i)) m < intFinSum (fun i => w i * M) m := by
      intro m
      induction m with
      | zero =>
        intro _ h0
        simp [intFinSum] at h0
      | succ j ih =>
        intro hj hpos
        simp only [intFinSum] at hpos ⊢
        have hle_pre : intFinSum (fun i => w i * (intFinSum w k * v i)) j <= intFinSum (fun i => w i * M) j :=
          intFinSum_mono j (fun i hi => Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (hall i (Nat.lt_trans hi hj))) (hw i (Nat.lt_trans hi hj)))
        by_cases hwj : 0 < w j
        · have hlast := Int.mul_lt_mul_of_pos_left (hall j hj) hwj
          omega
        · have hwj0 : w j = 0 := by
            have := hw j hj
            omega
          have h1 := ih (Nat.le_of_lt hj) (by omega)
          simp [hwj0]
          exact h1
    have hlt := hstrict k (Nat.le_refl k) hw_pos
    have hl : intFinSum (fun i => w i * (intFinSum w k * v i)) k = intFinSum w k * intFinSum (fun i => w i * v i) k := by
      rw [← intFinSum_mul_left (intFinSum w k)]
      apply intFinSum_congr k
      intro i _
      grind
    rw [hl, intFinSum_mul_right M w k] at hlt
    have hge := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt hw_pos)
    omega

/-- **THEOREM 4B (MAIN LINEAR-TO-QUADRATIC CORRELATION INVERSE THEOREM ON `F_2^n`)**:
    For EVERY binary matrix `U` (setting `S = matSym U = U ⊕ U^T`) and EVERY signed `f : Nat → Int`
    with `0 < L2sq n f`, there exists a linear phase `γ < 2^n` such that:
      `∑_{h<2^n} walshHat(∂_h f, S h)^2 <= (∑_{x<2^n} f x * quadChi n U x * χ_n(γ, x))^2 * L2sq n f`! -/
theorem linear_symm_to_quadratic_correlation (n : Nat) (f : Nat → Int) (U : Nat → Nat → Bool)
    (hL2 : 0 < L2sq n f) :
    ∃ gam, gam < 2 ^ n ∧
      matSpecSum n f (matSym U) <=
        (walshHat n (fun x => f x * quadChi n U x) gam *
         walshHat n (fun x => f x * quadChi n U x) gam) * L2sq n f := by
  let g : Nat → Int := fun x => f x * quadChi n U x
  have hL2g : L2sq n g = L2sq n f := by
    unfold L2sq g
    apply intFinSum_congr (2 ^ n)
    intro x _
    have hsq := quadChi_sq n U x
    grind
  have h2n_pos : (0 : Int) < (2 ^ n : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hparse := walsh_parseval n g
  rw [hL2g] at hparse
  have hw_pos : 0 < intFinSum (fun gam => walshHat n g gam * walshHat n g gam) (2 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h2n_pos hL2
  have hM : (2 ^ n : Int) * matSpecSum n f (matSym U) <=
            intFinSum (fun gam => (walshHat n g gam * walshHat n g gam) *
                                  (walshHat n g gam * walshHat n g gam)) (2 ^ n) := by
    rw [shiftSpecSum_symm_eq_u2_quad n f U, ← walsh_u2_eq_l4 n g]
    exact Int.le_refl _
  match int_weighted_max_exists
          (fun gam => walshHat n g gam * walshHat n g gam)
          (fun gam => walshHat n g gam * walshHat n g gam)
          ((2 ^ n : Int) * matSpecSum n f (matSym U)) (2 ^ n)
          (fun _ _ => int_sq_nonneg _) hw_pos hM with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    refine ⟨gam, hgam, ?_⟩
    have hre : (2 ^ n : Int) * L2sq n f * (walshHat n g gam * walshHat n g gam) =
               (2 ^ n : Int) * ((walshHat n g gam * walshHat n g gam) * L2sq n f) := by grind
    rw [hre] at hineq
    by_cases hle : matSpecSum n f (matSym U) <= (walshHat n g gam * walshHat n g gam) * L2sq n f
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left (by omega : (walshHat n g gam * walshHat n g gam) * L2sq n f < matSpecSum n f (matSym U)) h2n_pos
      omega

/-- Concrete non-vacuity and sharpness witness on `F_2^2`: for the non-zero strictly upper-triangular
    matrix `U0` (`U0 0 1 = true`) and bent quadratic phase `f0 = quadChi 2 U0`, `0 < L2sq 2 f0 = 4`,
    `f2U2 2 f0 = 16`, `f2U3 2 f0 = 256`, `matSpecSum 2 f0 U0 = matSpecSum 2 f0 (matTrans U0) = 32`,
    and `linear_symm_to_quadratic_correlation` attains exact equality `64 = 64` at `gam = 0`. -/
theorem nonvacuity_sharp_quad_phase_F2_2 :
    let U0 : Nat → Nat → Bool := fun i j => (i == 0) && (j == 1)
    let f0 : Nat → Int := quadChi 2 U0
    0 < L2sq 2 f0 ∧
    L2sq 2 f0 = 4 ∧
    f2U2 2 f0 = 16 ∧
    f2U3 2 f0 = 256 ∧
    matSpecSum 2 f0 U0 = 32 ∧
    matSpecSum 2 f0 (matTrans U0) = 32 ∧
    matSpecSum 2 f0 (matSym U0) = 64 ∧
    (walshHat 2 (fun x => f0 x * quadChi 2 U0 x) 0 *
     walshHat 2 (fun x => f0 x * quadChi 2 U0 x) 0) * L2sq 2 f0 = 64 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  decide

end Erdos142.F2LinearSymmetry
