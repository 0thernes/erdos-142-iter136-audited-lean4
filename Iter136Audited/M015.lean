set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M015 — Exact Walsh-Hadamard Fourier Analysis and `U^2` Inverse Core on `F_2^n`

- **Original atlas filename:** `WalshHadamard_F2_Core.lean`
- **Namespace:** `Erdos142.WalshF2`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to proof-script and API issues: a `simp [h, h2]` rewrite loop in
`bitXor_comm`, a stray non-tactic line `rcases_not_used : True := trivial` in
`bitXor_assoc`, unused `simp` arguments in `walshChi_comm`, a base-case goal mismatch
in `intFinSum_swap`, single-line semicolon-chaining parse pitfalls, and `Int.ofNat_pos`
applied to `(2 ^ n : Int)` in `f2_u2_inverse_exists`. No mathematical defects were
found in any of the 33 original theorem statements. All 33 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
two supplementary theorems (`f2U2_eq_boxSum`, showing `f2U2` equals the explicit
3-variable Gowers `U^2` additive-quadruple box sum on `F_2^n`, and
`nonvacuity_f2_u2_inverse`, verifying non-vacuity and exact `2^(3n)` scaling of the
hypotheses of `f2_u2_inverse_exists`).

**Exact formal boundary:** This module unconditionally formalizes recursive `n`-bit
XOR addition (`bitXor`) and Walsh characters (`walshChi`) on `F_2^n`, XOR-shift
invariance of finite integer sums, exact Walsh orthogonality, Fourier inversion,
Plancherel and Parseval identities, the convolution theorem, the `2^n * U^2 = ℓ^4`
identity, the exact `U^2` inverse theorem (`M ≤ f̂(γ)^2 * ∑ f^2`), and the Parseval
large-spectrum `L^2` cardinality bound (`|Spec_η(A)| * η^2 ≤ 2^n * |A|`). Note that
`f2_large_spectrum_bound` is the elementary Parseval `L^2` cardinality bound (the
first step in Bogolyubov-type arguments), not Chang's dissociated-set dimension bound
or a full Bogolyubov subspace theorem.
-/

namespace Erdos142.WalshF2

/-! ### Part 1: Recursive `F_2^n` Addition (`bitXor`) & Walsh Characters (`walshChi`) -/

/-- Exact recursive bitwise XOR on `n`-bit natural numbers `{0, ..., 2^n - 1}`. -/
def bitXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 2 = b % 2 then 0 else 1) + 2 * bitXor n (a / 2) (b / 2)

/-- Exact Walsh character `χ_n(a, b) = (-1)^{⟨a, b⟩ mod 2} ∈ {-1, +1}` on `F_2^n`. -/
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

theorem bitXor_mod2 (n a b : Nat) :
    bitXor (n + 1) a b % 2 = if a % 2 = b % 2 then 0 else 1 := by
  simp only [bitXor]
  split <;> omega

theorem bitXor_div2 (n a b : Nat) :
    bitXor (n + 1) a b / 2 = bitXor n (a / 2) (b / 2) := by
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

theorem bitXor_cancel_left (n a b : Nat) (hb : b < 2 ^ n) :
    bitXor n a (bitXor n a b) = b := by
  rw [← bitXor_assoc, bitXor_self, bitXor_comm, bitXor_zero_right n b hb]

theorem walshChi_comm : ∀ n a b, walshChi n a b = walshChi n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [walshChi]
    rw [walshChi_comm n (a / 2) (b / 2)]
    by_cases h : a % 2 = 1 ∧ b % 2 = 1
    · simp [h]
    · have h2 : ¬ (b % 2 = 1 ∧ a % 2 = 1) := fun hc => h ⟨hc.2, hc.1⟩
      simp [h, h2]

theorem walshChi_sq : ∀ n a b, walshChi n a b * walshChi n a b = 1
  | 0, _, _ => by simp [walshChi]
  | n + 1, a, b => by
    simp only [walshChi]
    have ih := walshChi_sq n (a / 2) (b / 2)
    split <;> grind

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

/-! ### Part 2: Signed Finite Sums, XOR-Shift Invariance & Exact Orthogonality -/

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
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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

/-- Exact XOR-shift invariance on `{0, ..., 2^n - 1}` proved by bit-splitting induction. -/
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
        have h2d : (2 * i) / 2 = i := by omega
        rw [h1, h2d]
        congr 1
        split <;> omega
      have hod : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i + 1) t) = f (2 * bitXor n i (t / 2) + 1) := by
        intro i _
        simp only [bitXor, ht0]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2d : (2 * i + 1) / 2 = i := by omega
        rw [h1, h2d]
        congr 1
        split <;> omega
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod]
      rw [intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2),
          intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2)]
    | Or.inr ht1 =>
      have hev : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i) t) = f (2 * bitXor n i (t / 2) + 1) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i) % 2 = 0 := by omega
        have h2d : (2 * i) / 2 = i := by omega
        rw [h1, h2d]
        congr 1
        split <;> omega
      have hod : ∀ i, i < 2 ^ n → f (bitXor (n + 1) (2 * i + 1) t) = f (2 * bitXor n i (t / 2)) := by
        intro i _
        simp only [bitXor, ht1]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2d : (2 * i + 1) / 2 = i := by omega
        rw [h1, h2d]
        congr 1
        split <;> omega
      rw [intFinSum_congr (2 ^ n) hev, intFinSum_congr (2 ^ n) hod]
      rw [intFinSum_xor_eq n (fun y => f (2 * y + 1)) (t / 2),
          intFinSum_xor_eq n (fun y => f (2 * y)) (t / 2)]
      omega

/-- Sum of a single character: `∑_{x < 2^n} χ_n(c, x) = if c = 0 then 2^n else 0`. -/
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

/-- Exact Walsh character orthogonality on `F_2^n`:
    `∑_{x < 2^n} χ_n(a, x) * χ_n(b, x) = if a = b then 2^n else 0`. -/
theorem walsh_orthogonality (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    intFinSum (fun x => walshChi n a x * walshChi n b x) (2 ^ n) =
      if a = b then (2 ^ n : Int) else 0 := by
  have h1 : ∀ x, x < 2 ^ n → walshChi n a x * walshChi n b x = walshChi n (bitXor n a b) x := by
    intro x _
    exact (walshChi_xor_left n a b x).symm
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

/-! ### Part 3: Walsh-Hadamard Transform, Inversion, Plancherel, Convolution & `U^2` Identity -/

def walshHat (n : Nat) (f : Nat → Int) (gam : Nat) : Int :=
  intFinSum (fun x => f x * walshChi n gam x) (2 ^ n)

def f2Conv (n : Nat) (f g : Nat → Int) (z : Nat) : Int :=
  intFinSum (fun x => f x * g (bitXor n z x)) (2 ^ n)

def f2U2 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h =>
    intFinSum (fun x => f x * f (bitXor n x h)) (2 ^ n) *
    intFinSum (fun x => f x * f (bitXor n x h)) (2 ^ n)) (2 ^ n)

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

/-- Exact Fourier inversion on `F_2^n`:
    `∑_{γ < 2^n} walshHat n f γ * χ_n(γ, x) = 2^n * f x`. -/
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

/-- Exact Plancherel identity on `F_2^n`:
    `∑_{γ < 2^n} walshHat n f γ * walshHat n g γ = 2^n * ∑_{x < 2^n} f x * g x`. -/
theorem walsh_plancherel (n : Nat) (f g : Nat → Int) :
    intFinSum (fun gam => walshHat n f gam * walshHat n g gam) (2 ^ n) =
      (2 ^ n : Int) * intFinSum (fun x => f x * g x) (2 ^ n) := by
  have h1 : ∀ gam, gam < 2 ^ n →
      walshHat n f gam * walshHat n g gam =
      intFinSum (fun x => g x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) := by
    intro gam _
    change walshHat n f gam * intFinSum (fun x => g x * walshChi n gam x) (2 ^ n) = _
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro x _
    grind
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
  have h2 : ∀ x, x < 2 ^ n →
      intFinSum (fun gam => g x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) =
      (2 ^ n : Int) * (f x * g x) := by
    intro x hx
    rw [intFinSum_mul_left, walsh_inversion n x f hx]
    grind
  rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_left]

/-- Exact Parseval identity on `F_2^n`:
    `∑_{γ < 2^n} (walshHat n f γ)^2 = 2^n * ∑_{x < 2^n} (f x)^2`. -/
theorem walsh_parseval (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => walshHat n f gam * walshHat n f gam) (2 ^ n) =
      (2 ^ n : Int) * intFinSum (fun x => f x * f x) (2 ^ n) :=
  walsh_plancherel n f f

/-- Exact convolution theorem on `F_2^n`:
    `walshHat n (f2Conv n f g) γ = walshHat n f γ * walshHat n g γ`. -/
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

/-- Exact `U^2`-to-Fourier `ℓ^4` identity on `F_2^n`:
    `2^n * f2U2 n f = ∑_{γ < 2^n} (walshHat n f γ)^4`. -/
theorem walsh_u2_eq_l4 (n : Nat) (f : Nat → Int) :
    (2 ^ n : Int) * f2U2 n f =
      intFinSum (fun gam => (walshHat n f gam * walshHat n f gam) * (walshHat n f gam * walshHat n f gam)) (2 ^ n) := by
  have hconv_eq : f2U2 n f = intFinSum (fun h => f2Conv n f f h * f2Conv n f f h) (2 ^ n) := by
    unfold f2U2 f2Conv
    apply intFinSum_congr (2 ^ n)
    intro h _
    have hc : intFinSum (fun x => f x * f (bitXor n x h)) (2 ^ n) =
              intFinSum (fun x => f x * f (bitXor n h x)) (2 ^ n) :=
      intFinSum_congr (2 ^ n) (fun x _ => by rw [bitXor_comm])
    rw [hc]
  rw [hconv_eq, ← walsh_parseval n (f2Conv n f f)]
  apply intFinSum_congr (2 ^ n)
  intro gam _
  rw [walsh_conv n gam f f]

/-! ### Part 4: Exact `U^2` Inverse Theorem & Parseval Large-Spectrum Bound on `F_2^n` -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem two_pow_int_pos : ∀ n : Nat, (0 : Int) < (2 ^ n : Int)
  | 0 => by decide
  | n + 1 => by
    rw [Int.pow_succ]
    have ih := two_pow_int_pos n
    omega

private theorem exists_or_forall_lt (W M : Int) (v : Nat → Int) :
    ∀ m, (∃ i, i < m ∧ M <= W * v i) ∨ (∀ i, i < m → W * v i < M)
  | 0 => Or.inr (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m + 1 =>
    match exists_or_forall_lt W M v m with
    | Or.inl ⟨i, hi, hle⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, hle⟩
    | Or.inr hall =>
      if hle : M <= W * v m then
        Or.inl ⟨m, Nat.lt_succ_self m, hle⟩
      else
        Or.inr fun i hi =>
          if heq : i = m then by
            subst heq
            omega
          else
            hall i (by omega)

/-- Weighted max extraction over `Int`: if `0 < ∑ w i` (`w i >= 0`) and `M <= ∑ w i * v i`,
    then `∃ i < k` with `M <= (∑ w i) * v i`. -/
theorem int_weighted_max_exists (w v : Nat → Int) (M : Int) (k : Nat)
    (hw : ∀ i, i < k → 0 <= w i)
    (hw_pos : 0 < intFinSum w k)
    (hM : M <= intFinSum (fun i => w i * v i) k) :
    ∃ i, i < k ∧ M <= intFinSum w k * v i := by
  match exists_or_forall_lt (intFinSum w k) M v k with
  | Or.inl hex => exact hex
  | Or.inr hall =>
    exfalso
    have hstrict : ∀ m, m <= k → 0 < intFinSum w m →
        intFinSum (fun i => w i * (intFinSum w k * v i)) m <
        intFinSum (fun i => w i * M) m := by
      intro m
      induction m with
      | zero =>
        intro _ h0
        simp [intFinSum] at h0
      | succ j ih =>
        intro hj hpos
        simp only [intFinSum] at hpos ⊢
        have hle_pre : intFinSum (fun i => w i * (intFinSum w k * v i)) j <=
                       intFinSum (fun i => w i * M) j := by
          apply intFinSum_mono j
          intro i hi
          exact Int.mul_le_mul_of_nonneg_left
            (Int.le_of_lt (hall i (Nat.lt_trans hi hj)))
            (hw i (Nat.lt_trans hi hj))
        by_cases hwj : 0 < w j
        · have hlast : w j * (intFinSum w k * v j) < w j * M :=
            Int.mul_lt_mul_of_pos_left (hall j hj) hwj
          omega
        · have hwj0 : w j = 0 := by
            have hge := hw j hj
            omega
          have hpos_j : 0 < intFinSum w j := by omega
          have h1 := ih (Nat.le_of_lt hj) hpos_j
          simp [hwj0]
          exact h1
    have hlt := hstrict k (Nat.le_refl k) hw_pos
    have hl : intFinSum (fun i => w i * (intFinSum w k * v i)) k =
              intFinSum w k * intFinSum (fun i => w i * v i) k := by
      rw [← intFinSum_mul_left (intFinSum w k)]
      apply intFinSum_congr k
      intro i _
      grind
    have hr : intFinSum (fun i => w i * M) k = intFinSum w k * M :=
      intFinSum_mul_right M w k
    rw [hl, hr] at hlt
    have hge := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt hw_pos)
    omega

/-- Exact `U^2` inverse theorem on `F_2^n`:
    If `0 < ∑_{x<2^n} f(x)^2` and `M <= f2U2 n f`, then there exists a frequency `γ < 2^n`
    satisfying `M <= (walshHat n f γ)^2 * (∑_{x<2^n} f(x)^2)`. -/
theorem f2_u2_inverse_exists (n : Nat) (f : Nat → Int) (M : Int)
    (hL2 : 0 < intFinSum (fun x => f x * f x) (2 ^ n))
    (hM : M <= f2U2 n f) :
    ∃ gam, gam < 2 ^ n ∧
      M <= (walshHat n f gam * walshHat n f gam) * intFinSum (fun x => f x * f x) (2 ^ n) := by
  have h2n_pos : (0 : Int) < (2 ^ n : Int) := two_pow_int_pos n
  have hparse := walsh_parseval n f
  have hw_pos : 0 < intFinSum (fun gam => walshHat n f gam * walshHat n f gam) (2 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h2n_pos hL2
  have hM2 : (2 ^ n : Int) * M <=
             intFinSum (fun gam => (walshHat n f gam * walshHat n f gam) *
                                   (walshHat n f gam * walshHat n f gam)) (2 ^ n) := by
    rw [← walsh_u2_eq_l4 n f]
    exact Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt h2n_pos)
  match int_weighted_max_exists
          (fun gam => walshHat n f gam * walshHat n f gam)
          (fun gam => walshHat n f gam * walshHat n f gam)
          ((2 ^ n : Int) * M) (2 ^ n)
          (fun _ _ => int_sq_nonneg _) hw_pos hM2 with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    have hre : (2 ^ n : Int) * intFinSum (fun x => f x * f x) (2 ^ n) * (walshHat n f gam * walshHat n f gam) =
               (2 ^ n : Int) * ((walshHat n f gam * walshHat n f gam) * intFinSum (fun x => f x * f x) (2 ^ n)) := by
      grind
    rw [hre] at hineq
    refine ⟨gam, hgam, ?_⟩
    by_cases hle : M <= (walshHat n f gam * walshHat n f gam) * intFinSum (fun x => f x * f x) (2 ^ n)
    · exact hle
    · exfalso
      have hgt : (walshHat n f gam * walshHat n f gam) * intFinSum (fun x => f x * f x) (2 ^ n) < M := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hgt h2n_pos
      omega

/-- Exact Parseval large-spectrum `L^2` cardinality bound on `F_2^n`:
    For any 0/1 indicator function `A : Nat → Bool` and threshold `eta : Int`,
      `specCardInt n A eta * (eta * eta) <= 2^n * cardA`. -/
def indInt (b : Bool) : Int := if b then 1 else 0

def specCardInt (n : Nat) (A : Nat → Bool) (eta : Int) : Int :=
  intFinSum (fun gam => if eta * eta <= walshHat n (fun x => indInt (A x)) gam * walshHat n (fun x => indInt (A x)) gam
                        then 1 else 0) (2 ^ n)

theorem f2_large_spectrum_bound (n : Nat) (A : Nat → Bool) (eta : Int) :
    specCardInt n A eta * (eta * eta) <=
      (2 ^ n : Int) * intFinSum (fun x => indInt (A x)) (2 ^ n) := by
  have hsq_eq : intFinSum (fun x => indInt (A x) * indInt (A x)) (2 ^ n) =
                intFinSum (fun x => indInt (A x)) (2 ^ n) := by
    apply intFinSum_congr (2 ^ n)
    intro x _
    cases A x <;> simp [indInt]
  rw [← hsq_eq, ← walsh_parseval n (fun x => indInt (A x))]
  unfold specCardInt
  rw [← intFinSum_mul_right (eta * eta)]
  apply intFinSum_mono (2 ^ n)
  intro gam _
  by_cases h : eta * eta <= walshHat n (fun x => indInt (A x)) gam * walshHat n (fun x => indInt (A x)) gam
  · simp [h]
  · simp [h]
    exact int_sq_nonneg _

/-! ### Part 5: Supplementary Sanity & Gowers `U^2` Box-Sum Equivalence Theorems -/

/-- Explicit 3-variable Gowers `U^2` additive-quadruple box sum on `F_2^n`:
    `∑_{x, h_1, h_2 < 2^n} f(x) f(x ⊕ h_1) f(x ⊕ h_2) f(x ⊕ h_1 ⊕ h_2)`. -/
def f2U2Box (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x =>
    intFinSum (fun h1 =>
      intFinSum (fun h2 =>
        f x * f (bitXor n x h1) * f (bitXor n x h2) * f (bitXor n (bitXor n x h1) h2))
      (2 ^ n))
    (2 ^ n))
  (2 ^ n)

/-- `f2U2` coincides identically with the explicit 3-variable Gowers `U^2` box sum on `F_2^n`. -/
theorem f2U2_eq_boxSum (n : Nat) (f : Nat → Int) :
    f2U2 n f = f2U2Box n f := by
  unfold f2U2 f2U2Box
  rw [intFinSum_swap]
  apply intFinSum_congr (2 ^ n)
  intro h1 _
  have hinner : ∀ x, x < 2 ^ n →
      intFinSum (fun h2 =>
        f x * f (bitXor n x h1) * f (bitXor n x h2) * f (bitXor n (bitXor n x h1) h2)) (2 ^ n) =
      (f x * f (bitXor n x h1)) * intFinSum (fun y => f y * f (bitXor n y h1)) (2 ^ n) := by
    intro x _
    have hre : ∀ h2, h2 < 2 ^ n →
        f x * f (bitXor n x h1) * f (bitXor n x h2) * f (bitXor n (bitXor n x h1) h2) =
        (f x * f (bitXor n x h1)) * (f (bitXor n h2 x) * f (bitXor n (bitXor n h2 x) h1)) := by
      intro h2 _
      have hb1 : bitXor n x h2 = bitXor n h2 x := bitXor_comm n x h2
      have hb2 : bitXor n (bitXor n x h1) h2 = bitXor n (bitXor n h2 x) h1 := by
        rw [bitXor_assoc, bitXor_comm n h1 h2, ← bitXor_assoc, bitXor_comm n x h2]
      rw [hb1, hb2]
      grind
    rw [intFinSum_congr (2 ^ n) hre, intFinSum_mul_left,
        intFinSum_xor_eq n (fun y => f y * f (bitXor n y h1)) x]
  rw [intFinSum_congr (2 ^ n) hinner, intFinSum_mul_right]

private theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c k]
    grind

private theorem natCast_two_pow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 ^ n : Int)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_two_pow n]
    rfl

/-- Non-vacuity and exact `2^(3n)` scaling witness for `f2_u2_inverse_exists`:
    for every `n : Nat`, the constant-1 function satisfies `0 < ∑ f(x)^2` and
    `(2^n)^3 = f2U2 n (fun _ => 1)`. -/
theorem nonvacuity_f2_u2_inverse (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let M : Int := (2 ^ n : Int) * (2 ^ n : Int) * (2 ^ n : Int)
    0 < intFinSum (fun x => f x * f x) (2 ^ n) ∧ M <= f2U2 n f := by
  have hsum1 : intFinSum (fun _ => (1 : Int)) (2 ^ n) = (2 ^ n : Int) := by
    rw [intFinSum_const 1 (2 ^ n), natCast_two_pow n]
    grind
  refine ⟨?_, ?_⟩
  · have hL2 : intFinSum (fun _ => (1 : Int) * 1) (2 ^ n) = (2 ^ n : Int) := by
      simpa using hsum1
    rw [hL2]
    exact two_pow_int_pos n
  · unfold f2U2
    have hinner : ∀ h, h < 2 ^ n →
        intFinSum (fun _ => (1 : Int) * 1) (2 ^ n) * intFinSum (fun _ => (1 : Int) * 1) (2 ^ n) =
        (2 ^ n : Int) * (2 ^ n : Int) := by
      intro h _
      have h1 : intFinSum (fun _ => (1 : Int) * 1) (2 ^ n) = (2 ^ n : Int) := by
        simpa using hsum1
      rw [h1]
    rw [intFinSum_congr (2 ^ n) hinner, intFinSum_const, natCast_two_pow n]
    have hre : (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) =
               (2 ^ n : Int) * (2 ^ n : Int) * (2 ^ n : Int) := by grind
    rw [hre]
    exact Int.le_refl _

end Erdos142.WalshF2
