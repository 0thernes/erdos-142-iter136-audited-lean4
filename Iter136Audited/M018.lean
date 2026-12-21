set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M018 — Exact Gowers `U^3` Shift-Coupling & 2D Derivative-Graph Energy on `F_2^n`

- **Original atlas filename:** `Gowers_U3_ShiftCouplingCore.lean`
- **Namespace:** `Erdos142.GowersU3Coupling`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/API incompatibilities (`simp [h, h.symm]` loop in
`bitXor_comm`, dependent `Decidable` rewrite after eager unfolding in `bitXor_assoc`,
`intFinSum_swap` zero-case rewrite, single-line `have ... := by omega; ...` parsing
in `intFinSum_xor_eq`/`walsh_sum_single`/`intFinSum_flat_eq`/`intFinSum_indicator_eq`,
let-bound `omega` visibility in `intFinSum_cauchy_schwarz`, rewrite ordering in
`gowers_u3_spectrum_expansion`, double rewrite in `psi_l4_eq_graphEnergy2D`,
renamed `Int.ofNat_pos` -> `Int.natCast_pos`, `let` reduction in `bestFreqBelow_spec`,
and left-hand/right-hand factor alignment in `gowers_u3_implies_large_graph_energy`).
No mathematical defects were found in any of the 40 original theorem statements. All
40 original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by a sharpness/non-vacuity check on the constant-1
function (`gowers_u3_coupling_sharp_const_one`) confirming that both main inequalities
hold with exact equality for every `n : Nat`.

**Exact formal boundary:** This module machine-checks the classical cleared-denominator
integer harmonic-analysis pipeline on `F_2^n` (for all `n : Nat` and arbitrary signed
functions `f : Nat -> Int`): bitwise XOR group laws, Walsh–Hadamard character
orthogonality, inversion, Parseval, autocorrelation–Fourier identity, the `U^2 = L^4`
identity, the Gowers 4-corner symmetry spectrum expansion
(`gowers_u3_spectrum_expansion`), the exact 4th-moment 2D derivative-graph energy
identity (`psi_l4_eq_graphEnergy2D`), the exact 2D shift-coupling inequality
(`gowers_u3_shift_coupling_energy`), and the end-to-end bound from `f2U3 n f` to the
2D additive energy of the canonical argmax frequency graph `{(h, phiStar n f h)}`
(`gowers_u3_implies_large_graph_energy`). Subsequent Balog–Szemerédi–Gowers,
Freiman/Bogolyubov, symmetry, and quadratic-phase inverse steps are external to this
standalone module.
-/

namespace Erdos142.GowersU3Coupling

/-! ### Part 1: Bitwise XOR, Walsh Characters & Signed Sums on `F_2^n` -/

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
    simp only [h1, h2, h3, h4, bitXor_assoc n (a / 2) (b / 2) (c / 2)]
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
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} :
    ∀ k, (∀ i, i < k → 0 <= f i) → 0 <= intFinSum f k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_nonneg k (fun i hi => h i (Nat.lt_succ_of_lt hi))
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
        simp only [h1, hd]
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
        simp only [h1, hd]
        simp [Nat.add_comm]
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

/-! ### Part 2: Exact 1D & 2D Cauchy-Schwarz + Walsh Transform & Gowers `U^2, U^3` -/

theorem lagrange_step (a b : Nat → Int) (an bn : Int) :
    ∀ k, 2 * an * bn * intFinSum (fun i => a i * b i) k <=
         (an * an) * intFinSum (fun i => b i * b i) k +
         (bn * bn) * intFinSum (fun i => a i * a i) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have ih := lagrange_step a b an bn k
    simp only [intFinSum]
    have hsq : 0 <= (an * b k - bn * a k) * (an * b k - bn * a k) := int_sq_nonneg _
    have hid : (an * an) * (b k * b k) + (bn * bn) * (a k * a k) - 2 * an * bn * (a k * b k) =
               (an * b k - bn * a k) * (an * b k - bn * a k) := by grind
    have hl : 2 * an * bn * (intFinSum (fun i => a i * b i) k + a k * b k) =
              2 * an * bn * intFinSum (fun i => a i * b i) k + 2 * an * bn * (a k * b k) := by grind
    have hr1 : (an * an) * (intFinSum (fun i => b i * b i) k + b k * b k) =
               (an * an) * intFinSum (fun i => b i * b i) k + (an * an) * (b k * b k) := by grind
    have hr2 : (bn * bn) * (intFinSum (fun i => a i * a i) k + a k * a k) =
               (bn * bn) * intFinSum (fun i => a i * a i) k + (bn * bn) * (a k * a k) := by grind
    omega

theorem intFinSum_cauchy_schwarz (a b : Nat → Int) :
    ∀ k, intFinSum (fun i => a i * b i) k * intFinSum (fun i => a i * b i) k <=
         intFinSum (fun i => a i * a i) k * intFinSum (fun i => b i * b i) k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have ih := intFinSum_cauchy_schwarz a b k
    have hlag := lagrange_step a b (a k) (b k) k
    simp only [intFinSum]
    let S := intFinSum (fun i => a i * b i) k
    let A := intFinSum (fun i => a i * a i) k
    let B := intFinSum (fun i => b i * b i) k
    have hl : (S + a k * b k) * (S + a k * b k) =
              S * S + 2 * a k * b k * S + (a k * a k) * (b k * b k) := by grind
    have hr : (A + a k * a k) * (B + b k * b k) =
              A * B + (a k * a k) * B + (b k * b k) * A + (a k * a k) * (b k * b k) := by grind
    change (S + a k * b k) * (S + a k * b k) <= (A + a k * a k) * (B + b k * b k)
    rw [hl, hr]
    have ih' : S * S <= A * B := ih
    have hlag' : 2 * a k * b k * S <= (a k * a k) * B + (b k * b k) * A := hlag
    omega

theorem intFinSum_flat_eq (F : Nat → Nat → Int) (k : Nat) (hk : 0 < k) :
    ∀ m, intFinSum (fun idx => F (idx / k) (idx % k)) (m * k) =
         intFinSum (fun i => intFinSum (fun j => F i j) k) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    rw [Nat.succ_mul]
    have hsp : ∀ a b (g : Nat → Int), intFinSum g (a + b) = intFinSum g a + intFinSum (fun j => g (a + j)) b := by
      intro a b g
      induction b with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : a + (r + 1) = (a + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr]
        omega
    rw [hsp (m * k) k, intFinSum_flat_eq F k hk m]
    simp only [intFinSum]
    have hrow : intFinSum (fun j => F ((m * k + j) / k) ((m * k + j) % k)) k = intFinSum (fun j => F m j) k := by
      apply intFinSum_congr k
      intro j hj
      rw [Nat.add_comm, Nat.add_mul_div_right j m hk, Nat.div_eq_of_lt hj, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hrow]

theorem intFinSum2_cauchy_schwarz (A B : Nat → Nat → Int) (m k : Nat) (hk : 0 < k) :
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) k) m) <=
    intFinSum (fun i => intFinSum (fun j => A i j * A i j) k) m *
    intFinSum (fun i => intFinSum (fun j => B i j * B i j) k) m := by
  rw [← intFinSum_flat_eq (fun i j => A i j * B i j) k hk m,
      ← intFinSum_flat_eq (fun i j => A i j * A i j) k hk m,
      ← intFinSum_flat_eq (fun i j => B i j * B i j) k hk m]
  exact intFinSum_cauchy_schwarz (fun idx => A (idx / k) (idx % k)) (fun idx => B (idx / k) (idx % k)) (m * k)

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
      (2 ^ n : Int) * L2sq n f := by
  unfold L2sq
  have h1 : ∀ gam, gam < 2 ^ n →
      walshHat n f gam * walshHat n f gam =
      intFinSum (fun x => f x * (walshHat n f gam * walshChi n gam x)) (2 ^ n) := by
    intro gam _
    unfold walshHat
    conv => lhs; rw [← intFinSum_mul_left]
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

/-- Exact autocorrelation-Fourier identity:
    `2^n * ∑_x g(x) g(x ⊕ h) = ∑_ξ walshHat(g, ξ)^2 * χ_n(ξ, h)`. -/
theorem f2_autocorr_fourier (n h : Nat) (g : Nat → Int) (hh : h < 2 ^ n) :
    (2 ^ n : Int) * intFinSum (fun x => g x * g (bitXor n x h)) (2 ^ n) =
      intFinSum (fun xi => (walshHat n g xi * walshHat n g xi) * walshChi n xi h) (2 ^ n) := by
  let conv_gg : Nat → Int := fun z => intFinSum (fun x => g x * g (bitXor n z x)) (2 ^ n)
  have hhat_c : ∀ xi, walshHat n conv_gg xi = walshHat n g xi * walshHat n g xi := by
    intro xi
    unfold walshHat conv_gg
    have h1 : ∀ z, z < 2 ^ n →
        intFinSum (fun x => g x * g (bitXor n z x)) (2 ^ n) * walshChi n xi z =
        intFinSum (fun x => g x * walshChi n xi x * (g (bitXor n z x) * walshChi n xi (bitXor n z x))) (2 ^ n) := by
      intro z hz
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (2 ^ n)
      intro x _
      have hc : walshChi n xi x * walshChi n xi (bitXor n z x) = walshChi n xi z := by
        rw [← walshChi_xor_right, bitXor_comm n z x, bitXor_cancel_left n x z hz]
      grind
    rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
    have h2 : ∀ x, x < 2 ^ n →
        intFinSum (fun z => g x * walshChi n xi x * (g (bitXor n z x) * walshChi n xi (bitXor n z x))) (2 ^ n) =
        (g x * walshChi n xi x) * intFinSum (fun y => g y * walshChi n xi y) (2 ^ n) := by
      intro x _
      rw [intFinSum_mul_left, intFinSum_xor_eq n (fun y => g y * walshChi n xi y) x]
    rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_right]
  have hinv := walsh_inversion n h conv_gg hh
  have hcomm : conv_gg h = intFinSum (fun x => g x * g (bitXor n x h)) (2 ^ n) := by
    unfold conv_gg
    apply intFinSum_congr (2 ^ n)
    intro x _
    rw [bitXor_comm]
  rw [hcomm] at hinv
  rw [← hinv]
  apply intFinSum_congr (2 ^ n)
  intro xi _
  rw [hhat_c xi]

theorem walsh_u2_eq_l4 (n : Nat) (f : Nat → Int) :
    (2 ^ n : Int) * f2U2 n f =
      intFinSum (fun xi => (walshHat n f xi * walshHat n f xi) * (walshHat n f xi * walshHat n f xi)) (2 ^ n) := by
  let conv_ff : Nat → Int := fun z => intFinSum (fun x => f x * f (bitXor n z x)) (2 ^ n)
  have hhat_c : ∀ xi, walshHat n conv_ff xi = walshHat n f xi * walshHat n f xi := by
    intro xi
    unfold walshHat conv_ff
    have h1 : ∀ z, z < 2 ^ n →
        intFinSum (fun x => f x * f (bitXor n z x)) (2 ^ n) * walshChi n xi z =
        intFinSum (fun x => f x * walshChi n xi x * (f (bitXor n z x) * walshChi n xi (bitXor n z x))) (2 ^ n) := by
      intro z hz
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (2 ^ n)
      intro x _
      have hc : walshChi n xi x * walshChi n xi (bitXor n z x) = walshChi n xi z := by
        rw [← walshChi_xor_right, bitXor_comm n z x, bitXor_cancel_left n x z hz]
      grind
    rw [intFinSum_congr (2 ^ n) h1, intFinSum_swap]
    have h2 : ∀ x, x < 2 ^ n →
        intFinSum (fun z => f x * walshChi n xi x * (f (bitXor n z x) * walshChi n xi (bitXor n z x))) (2 ^ n) =
        (f x * walshChi n xi x) * intFinSum (fun y => f y * walshChi n xi y) (2 ^ n) := by
      intro x _
      rw [intFinSum_mul_left, intFinSum_xor_eq n (fun y => f y * walshChi n xi y) x]
    rw [intFinSum_congr (2 ^ n) h2, intFinSum_mul_right]
  have hceq : f2U2 n f = L2sq n conv_ff := by
    unfold f2U2 L2sq conv_ff f2Deriv
    apply intFinSum_congr (2 ^ n)
    intro h _
    have hc : intFinSum (fun x => f x * f (bitXor n x h)) (2 ^ n) =
              intFinSum (fun x => f x * f (bitXor n h x)) (2 ^ n) :=
      intFinSum_congr (2 ^ n) (fun x _ => by rw [bitXor_comm])
    rw [hc]
  rw [hceq, ← walsh_parseval n conv_ff]
  apply intFinSum_congr (2 ^ n)
  intro xi _
  rw [hhat_c xi]

/-! ### Part 3: Gowers 4-Corner Symmetry Expansion & 2D Graph Additive Energy -/

def shiftSpecSum (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat) : Int :=
  intFinSum (fun h => indInt (H h) * (walshHat n (f2Deriv n f h) (phi h) * walshHat n (f2Deriv n f h) (phi h))) (2 ^ n)

def psiKernel (n : Nat) (H : Nat → Bool) (phi : Nat → Nat) (a xi : Nat) : Int :=
  intFinSum (fun h => indInt (H h) * (walshChi n (phi h) a * walshChi n xi h)) (2 ^ n)

/-- Exact 2D additive quadruple energy of the shift-frequency graph `Γ_φ = {(h, φ h) : h ∈ H}`. -/
def graphEnergy2D (n : Nat) (H : Nat → Bool) (phi : Nat → Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
    if H h1 && H h2 && H h3 && H h4 &&
       decide (bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0) &&
       decide (bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4)) = 0)
    then 1 else 0) (2 ^ n)) (2 ^ n)) (2 ^ n)) (2 ^ n)

/-- **LEMMA 1 (EXACT GOWERS 4-CORNER SYMMETRY & PARSEVAL SPECTRUM EXPANSION)**:
    `(2^n) * shiftSpecSum n f H phi = ∑_{a, xi} walshHat(∂_a f, xi)^2 * psiKernel n H phi a xi`. -/
theorem gowers_u3_spectrum_expansion (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat) :
    (2 ^ n : Int) * shiftSpecSum n f H phi =
      intFinSum (fun a => intFinSum (fun xi =>
        (walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi) *
        psiKernel n H phi a xi) (2 ^ n)) (2 ^ n) := by
  have hexp_h : ∀ h, h < 2 ^ n →
      walshHat n (f2Deriv n f h) (phi h) * walshHat n (f2Deriv n f h) (phi h) =
      intFinSum (fun a => walshChi n (phi h) a *
        intFinSum (fun x => f2Deriv n f a x * f2Deriv n f a (bitXor n x h)) (2 ^ n)) (2 ^ n) := by
    intro h _
    unfold walshHat
    rw [← intFinSum_mul_right]
    have hinner : ∀ x, x < 2 ^ n →
        (f2Deriv n f h x * walshChi n (phi h) x) *
        intFinSum (fun y => f2Deriv n f h y * walshChi n (phi h) y) (2 ^ n) =
        intFinSum (fun a => walshChi n (phi h) a * (f2Deriv n f a x * f2Deriv n f a (bitXor n x h))) (2 ^ n) := by
      intro x _
      rw [← intFinSum_xor_eq n (fun y => f2Deriv n f h y * walshChi n (phi h) y) x,
          ← intFinSum_mul_left]
      apply intFinSum_congr (2 ^ n)
      intro a ha
      have hchi : walshChi n (phi h) x * walshChi n (phi h) (bitXor n a x) = walshChi n (phi h) a := by
        rw [← walshChi_xor_right, bitXor_comm n a x, bitXor_cancel_left n x a ha]
      have h4c : f2Deriv n f h x * f2Deriv n f h (bitXor n a x) =
                 f2Deriv n f a x * f2Deriv n f a (bitXor n x h) := by
        unfold f2Deriv
        have hm1 : bitXor n a x = bitXor n x a := bitXor_comm n a x
        have hm2 : bitXor n (bitXor n a x) h = bitXor n (bitXor n x h) a := by
          rw [bitXor_comm n a x, bitXor_assoc, bitXor_comm n a h, ← bitXor_assoc]
        rw [hm2, hm1]
        grind
      grind
    rw [intFinSum_congr (2 ^ n) hinner, intFinSum_swap]
    apply intFinSum_congr (2 ^ n)
    intro a _
    rw [intFinSum_mul_left]
  unfold shiftSpecSum
  rw [← intFinSum_mul_left (2 ^ n : Int)]
  have hstep1 :
      intFinSum (fun h => (2 ^ n : Int) * (indInt (H h) * (walshHat n (f2Deriv n f h) (phi h) * walshHat n (f2Deriv n f h) (phi h)))) (2 ^ n) =
      intFinSum (fun h => intFinSum (fun a =>
        indInt (H h) * walshChi n (phi h) a *
        ((2 ^ n : Int) * intFinSum (fun x => f2Deriv n f a x * f2Deriv n f a (bitXor n x h)) (2 ^ n))) (2 ^ n)) (2 ^ n) := by
    apply intFinSum_congr (2 ^ n)
    intro h hh
    rw [hexp_h h hh, ← intFinSum_mul_left (indInt (H h)), ← intFinSum_mul_left (2 ^ n : Int)]
    apply intFinSum_congr (2 ^ n)
    intro a _
    grind
  rw [hstep1, intFinSum_swap]
  apply intFinSum_congr (2 ^ n)
  intro a _
  have hstep2 :
      intFinSum (fun h => indInt (H h) * walshChi n (phi h) a *
        ((2 ^ n : Int) * intFinSum (fun x => f2Deriv n f a x * f2Deriv n f a (bitXor n x h)) (2 ^ n))) (2 ^ n) =
      intFinSum (fun h => intFinSum (fun xi =>
        (walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi) *
        (indInt (H h) * (walshChi n (phi h) a * walshChi n xi h))) (2 ^ n)) (2 ^ n) := by
    apply intFinSum_congr (2 ^ n)
    intro h hh
    rw [f2_autocorr_fourier n h (f2Deriv n f a) hh, ← intFinSum_mul_left]
    apply intFinSum_congr (2 ^ n)
    intro xi _
    grind
  rw [hstep2, intFinSum_swap]
  apply intFinSum_congr (2 ^ n)
  intro xi _
  rw [intFinSum_mul_left]
  rfl

/-- **LEMMA 2 (EXACT 4TH-MOMENT 2D GRAPH-ENERGY IDENTITY)**:
    `∑_{a < 2^n} ∑_{xi < 2^n} (psiKernel n H phi a xi)^4 = (2^n)^2 * graphEnergy2D n H phi`. -/
theorem psi_l4_eq_graphEnergy2D (n : Nat) (H : Nat → Bool) (phi : Nat → Nat)
    (hphi : ∀ h, h < 2 ^ n → phi h < 2 ^ n) :
    intFinSum (fun a => intFinSum (fun xi =>
      (psiKernel n H phi a xi * psiKernel n H phi a xi) *
      (psiKernel n H phi a xi * psiKernel n H phi a xi)) (2 ^ n)) (2 ^ n) =
    ((2 ^ n : Int) * (2 ^ n : Int)) * graphEnergy2D n H phi := by
  let _ := hphi
  let M := 2 ^ n
  let term : Nat → Nat → Nat → Nat → Nat → Nat → Int := fun a xi h1 h2 h3 h4 =>
    indInt (H h1 && H h2 && H h3 && H h4) *
    walshChi n (bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4))) a *
    walshChi n (bitXor n (bitXor n h1 h2) (bitXor n h3 h4)) xi
  have hexp : ∀ a xi, a < M → xi < M →
      (psiKernel n H phi a xi * psiKernel n H phi a xi) *
      (psiKernel n H phi a xi * psiKernel n H phi a xi) =
      intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
        term a xi h1 h2 h3 h4) M) M) M) M := by
    intro a xi _ _
    let g : Nat → Int := fun h => indInt (H h) * (walshChi n (phi h) a * walshChi n xi h)
    have h4fold : (intFinSum g M * intFinSum g M) * (intFinSum g M * intFinSum g M) =
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
          g h1 * g h2 * g h3 * g h4) M) M) M) M := by
      have hf3 : ∀ c1 c2 c3 : Int,
          intFinSum (fun h4 => c1 * c2 * c3 * g h4) M = c1 * c2 * c3 * intFinSum g M :=
        fun c1 c2 c3 => intFinSum_mul_left (c1 * c2 * c3) g M
      have hf2 : ∀ c1 c2 : Int,
          intFinSum (fun h3 => intFinSum (fun h4 => c1 * c2 * g h3 * g h4) M) M =
          c1 * c2 * (intFinSum g M * intFinSum g M) := by
        intro c1 c2
        rw [intFinSum_congr M (fun h3 _ => hf3 c1 c2 (g h3))]
        rw [intFinSum_mul_right (intFinSum g M) (fun h3 => c1 * c2 * g h3) M,
            intFinSum_mul_left (c1 * c2) g M]
        grind
      have hf1 : ∀ c1 : Int,
          intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 => c1 * g h2 * g h3 * g h4) M) M) M =
          c1 * intFinSum g M * (intFinSum g M * intFinSum g M) := by
        intro c1
        rw [intFinSum_congr M (fun h2 _ => hf2 c1 (g h2))]
        rw [intFinSum_mul_right (intFinSum g M * intFinSum g M) (fun h2 => c1 * g h2) M,
            intFinSum_mul_left c1 g M]
      symm
      rw [intFinSum_congr M (fun h1 _ => hf1 (g h1))]
      rw [intFinSum_mul_right (intFinSum g M * intFinSum g M) (fun h1 => g h1 * intFinSum g M) M,
          intFinSum_mul_right (intFinSum g M) g M]
    change (intFinSum g M * intFinSum g M) * (intFinSum g M * intFinSum g M) = _
    rw [h4fold]
    apply intFinSum_congr M
    intro h1 _
    apply intFinSum_congr M
    intro h2 _
    apply intFinSum_congr M
    intro h3 _
    apply intFinSum_congr M
    intro h4 _
    unfold g term
    have hc1 : walshChi n (bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4))) a =
               walshChi n (phi h1) a * walshChi n (phi h2) a * walshChi n (phi h3) a * walshChi n (phi h4) a := by
      rw [walshChi_xor_left, walshChi_xor_left, walshChi_xor_left]
      grind
    have hc2 : walshChi n (bitXor n (bitXor n h1 h2) (bitXor n h3 h4)) xi =
               walshChi n xi h1 * walshChi n xi h2 * walshChi n xi h3 * walshChi n xi h4 := by
      rw [walshChi_comm, walshChi_xor_right, walshChi_xor_right, walshChi_xor_right]
      grind
    rw [hc1, hc2]
    cases H h1 <;> cases H h2 <;> cases H h3 <;> cases H h4 <;> simp [indInt] <;> grind
  have hrew :
      intFinSum (fun a => intFinSum (fun xi =>
        (psiKernel n H phi a xi * psiKernel n H phi a xi) *
        (psiKernel n H phi a xi * psiKernel n H phi a xi)) M) M =
      intFinSum (fun a => intFinSum (fun xi =>
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
          term a xi h1 h2 h3 h4) M) M) M) M) M) M := by
    apply intFinSum_congr M
    intro a ha
    apply intFinSum_congr M
    intro xi hxi
    exact hexp a xi ha hxi
  rw [hrew]
  have hswap_xi : ∀ a, a < M →
      intFinSum (fun xi => intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
        term a xi h1 h2 h3 h4) M) M) M) M) M =
      intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
        intFinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M := by
    intro a _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h1 _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h2 _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h3 _
    rw [intFinSum_swap]
  rw [intFinSum_congr M hswap_xi]
  rw [intFinSum_swap]
  have hswap_a : ∀ h1, h1 < M →
      intFinSum (fun a => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
        intFinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M =
      intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
        intFinSum (fun a => intFinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M := by
    intro h1 _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h2 _
    rw [intFinSum_swap]
    apply intFinSum_congr M
    intro h3 _
    rw [intFinSum_swap]
  rw [intFinSum_congr M hswap_a]
  unfold graphEnergy2D
  rw [← intFinSum_mul_left]
  apply intFinSum_congr M
  intro h1 _
  rw [← intFinSum_mul_left]
  apply intFinSum_congr M
  intro h2 _
  rw [← intFinSum_mul_left]
  apply intFinSum_congr M
  intro h3 _
  rw [← intFinSum_mul_left]
  apply intFinSum_congr M
  intro h4 _
  have hxi_eval : ∀ a, a < M →
      intFinSum (fun xi => term a xi h1 h2 h3 h4) M =
      indInt (H h1 && H h2 && H h3 && H h4) *
      walshChi n (bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4))) a *
      (if bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0 then (2 ^ n : Int) else 0) := by
    intro a _
    unfold term
    rw [intFinSum_mul_left]
    rw [walsh_sum_single n (bitXor n (bitXor n h1 h2) (bitXor n h3 h4)) (bitXor_lt n _ _)]
  rw [intFinSum_congr M hxi_eval, intFinSum_mul_right, intFinSum_mul_left,
      walsh_sum_single n (bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4))) (bitXor_lt n _ _)]
  cases H h1 <;> cases H h2 <;> cases H h3 <;> cases H h4 <;>
    by_cases hH : bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0 <;>
    by_cases hP : bitXor n (bitXor n (phi h1) (phi h2)) (bitXor n (phi h3) (phi h4)) = 0 <;>
    simp [indInt, hH, hP] <;> grind

/-- Exact Parseval-sum over derivatives:
    `∑_{a, xi} walshHat(∂_a f, xi)^2 = 2^n * (L2sq n f)^2`. -/
theorem sum_deriv_hat_sq_eq (n : Nat) (f : Nat → Int) :
    intFinSum (fun a => intFinSum (fun xi =>
      walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi) (2 ^ n)) (2 ^ n) =
    (2 ^ n : Int) * (L2sq n f * L2sq n f) := by
  have h1 : ∀ a, a < 2 ^ n →
      intFinSum (fun xi => walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi) (2 ^ n) =
      (2 ^ n : Int) * L2sq n (f2Deriv n f a) := fun a _ => walsh_parseval n (f2Deriv n f a)
  rw [intFinSum_congr (2 ^ n) h1, intFinSum_mul_left]
  have h2 : intFinSum (fun a => L2sq n (f2Deriv n f a)) (2 ^ n) = L2sq n f * L2sq n f := by
    unfold L2sq f2Deriv
    rw [intFinSum_swap]
    have hin : ∀ x, x < 2 ^ n →
        intFinSum (fun a => (f x * f (bitXor n x a)) * (f x * f (bitXor n x a))) (2 ^ n) =
        (f x * f x) * intFinSum (fun y => f y * f y) (2 ^ n) := by
      intro x _
      have hc : ∀ a, a < 2 ^ n →
          (f x * f (bitXor n x a)) * (f x * f (bitXor n x a)) =
          (f x * f x) * (f (bitXor n a x) * f (bitXor n a x)) := by
        intro a _
        rw [bitXor_comm n x a]
        grind
      rw [intFinSum_congr (2 ^ n) hc, intFinSum_mul_left, intFinSum_xor_eq n (fun y => f y * f y) x]
    rw [intFinSum_congr (2 ^ n) hin, intFinSum_mul_right]
  rw [h2]

/-- Exact 4th-moment over derivatives: `∑_{a, xi} walshHat(∂_a f, xi)^4 = 2^n * f2U3 n f`. -/
theorem sum_deriv_hat_pow4_eq (n : Nat) (f : Nat → Int) :
    intFinSum (fun a => intFinSum (fun xi =>
      (walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi) *
      (walshHat n (f2Deriv n f a) xi * walshHat n (f2Deriv n f a) xi)) (2 ^ n)) (2 ^ n) =
    (2 ^ n : Int) * f2U3 n f := by
  unfold f2U3
  rw [← intFinSum_mul_left]
  apply intFinSum_congr (2 ^ n)
  intro a _
  exact (walsh_u2_eq_l4 n (f2Deriv n f a)).symm

/-- **MAIN THEOREM 1 (EXACT GOWERS U^3 SHIFT-COUPLING 2D ENERGY THEOREM ON `F_2^n`)**:
    For EVERY `n : Nat`, EVERY signed `f : Nat → Int`, EVERY `H : Nat → Bool`, and EVERY `phi : Nat → Nat`
    (`∀ h < 2^n, phi h < 2^n`):
      `(shiftSpecSum n f H phi)^4 <= (2^n : Int) * (L2sq n f)^4 * f2U3 n f * graphEnergy2D n H phi`. -/
theorem gowers_u3_shift_coupling_energy (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat)
    (hphi : ∀ h, h < 2 ^ n → phi h < 2 ^ n) :
    let S := shiftSpecSum n f H phi
    let L2 := L2sq n f
    (S * S) * (S * S) <= (2 ^ n : Int) * ((L2 * L2) * (L2 * L2)) * f2U3 n f * graphEnergy2D n H phi := by
  dsimp only
  let M : Int := (2 ^ n : Int)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  let W : Nat → Nat → Int := fun a xi => walshHat n (f2Deriv n f a) xi
  let P : Nat → Nat → Int := fun a xi => psiKernel n H phi a xi
  have hcs1 : (M * shiftSpecSum n f H phi) * (M * shiftSpecSum n f H phi) <=
      (M * (L2sq n f * L2sq n f)) *
      intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n) := by
    have hexp := gowers_u3_spectrum_expansion n f H phi
    have hrew : M * shiftSpecSum n f H phi =
        intFinSum (fun a => intFinSum (fun xi => W a xi * (W a xi * P a xi)) (2 ^ n)) (2 ^ n) := by
      rw [hexp]
      apply intFinSum_congr (2 ^ n)
      intro a _
      apply intFinSum_congr (2 ^ n)
      intro xi _
      grind
    rw [hrew]
    have hcs := intFinSum2_cauchy_schwarz W (fun a xi => W a xi * P a xi) (2 ^ n) (2 ^ n) (Nat.two_pow_pos n)
    rw [sum_deriv_hat_sq_eq n f] at hcs
    have hr : intFinSum (fun a => intFinSum (fun xi => (W a xi * P a xi) * (W a xi * P a xi)) (2 ^ n)) (2 ^ n) =
              intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n) := by
      apply intFinSum_congr (2 ^ n)
      intro a _
      apply intFinSum_congr (2 ^ n)
      intro xi _
      grind
    rw [hr] at hcs
    exact hcs
  have hcs2 :
      (intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n)) *
      (intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n)) <=
      (M * f2U3 n f) * ((M * M) * graphEnergy2D n H phi) := by
    have hcs := intFinSum2_cauchy_schwarz (fun a xi => W a xi * W a xi) (fun a xi => P a xi * P a xi)
                  (2 ^ n) (2 ^ n) (Nat.two_pow_pos n)
    rw [sum_deriv_hat_pow4_eq n f, psi_l4_eq_graphEnergy2D n H phi hphi] at hcs
    exact hcs
  have hnn1 : 0 <= (M * shiftSpecSum n f H phi) * (M * shiftSpecSum n f H phi) := int_sq_nonneg _
  have hsq1 := Int.mul_le_mul hcs1 hcs1 hnn1 (Int.le_trans hnn1 hcs1)
  have hre_l : ((M * shiftSpecSum n f H phi) * (M * shiftSpecSum n f H phi)) *
               ((M * shiftSpecSum n f H phi) * (M * shiftSpecSum n f H phi)) =
               ((M * M) * (M * M)) *
               ((shiftSpecSum n f H phi * shiftSpecSum n f H phi) *
                (shiftSpecSum n f H phi * shiftSpecSum n f H phi)) := by grind
  have hre_r : ((M * (L2sq n f * L2sq n f)) *
                intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n)) *
               ((M * (L2sq n f * L2sq n f)) *
                intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n)) =
               ((M * M) * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f))) *
               (intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n) *
                intFinSum (fun a => intFinSum (fun xi => (W a xi * W a xi) * (P a xi * P a xi)) (2 ^ n)) (2 ^ n)) := by grind
  rw [hre_l, hre_r] at hsq1
  have hnn_pref : 0 <= (M * M) * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) :=
    Int.mul_nonneg (int_sq_nonneg M) (int_sq_nonneg _)
  have hchain := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left hcs2 hnn_pref)
  have hre_fin :
      ((M * M) * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f))) *
      ((M * f2U3 n f) * ((M * M) * graphEnergy2D n H phi)) =
      ((M * M) * (M * M)) *
      (M * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) * f2U3 n f * graphEnergy2D n H phi) := by grind
  rw [hre_fin] at hchain
  have hM4_pos : 0 < (M * M) * (M * M) := Int.mul_pos (Int.mul_pos hM_pos hM_pos) (Int.mul_pos hM_pos hM_pos)
  by_cases hle :
      (shiftSpecSum n f H phi * shiftSpecSum n f H phi) * (shiftSpecSum n f H phi * shiftSpecSum n f H phi) <=
      M * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) * f2U3 n f * graphEnergy2D n H phi
  · exact hle
  · exfalso
    have hgt : M * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) * f2U3 n f * graphEnergy2D n H phi <
               (shiftSpecSum n f H phi * shiftSpecSum n f H phi) * (shiftSpecSum n f H phi * shiftSpecSum n f H phi) := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hgt hM4_pos
    omega

/-! ### Part 4: Canonical Argmax Frequency Map & End-to-End `U^3 => Large 2D Graph Energy` -/

def bestFreqBelow (n : Nat) (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let b := bestFreqBelow n g k
    if walshHat n g b * walshHat n g b < walshHat n g k * walshHat n g k then k else b

theorem bestFreqBelow_spec (n : Nat) (g : Nat → Int) :
    ∀ k, 0 < k →
      bestFreqBelow n g k < k ∧
      ∀ gam, gam < k →
        walshHat n g gam * walshHat n g gam <=
        walshHat n g (bestFreqBelow n g k) * walshHat n g (bestFreqBelow n g k)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    refine ⟨by simp [bestFreqBelow], ?_⟩
    intro gam hg
    have hg0 : gam = 0 := by omega
    subst hg0
    simp [bestFreqBelow]
  | k + 2, _ => by
    have ih := bestFreqBelow_spec n g (k + 1) (Nat.succ_pos k)
    have hdef : bestFreqBelow n g (k + 2) =
        if walshHat n g (bestFreqBelow n g (k + 1)) * walshHat n g (bestFreqBelow n g (k + 1)) <
           walshHat n g (k + 1) * walshHat n g (k + 1)
        then k + 1 else bestFreqBelow n g (k + 1) := rfl
    rw [hdef]
    by_cases hlt : walshHat n g (bestFreqBelow n g (k + 1)) * walshHat n g (bestFreqBelow n g (k + 1)) <
                   walshHat n g (k + 1) * walshHat n g (k + 1)
    · simp only [hlt, ite_true]
      refine ⟨Nat.lt_succ_self (k + 1), ?_⟩
      intro gam hg
      by_cases heq : gam = k + 1
      · subst heq
        exact Int.le_refl _
      · exact Int.le_trans (ih.2 gam (by omega)) (Int.le_of_lt hlt)
    · simp only [hlt, ite_false]
      refine ⟨Nat.lt_succ_of_lt ih.1, ?_⟩
      intro gam hg
      by_cases heq : gam = k + 1
      · subst heq
        omega
      · exact ih.2 gam (by omega)

/-- Canonical Gowers argmax frequency selector `phiStar n f h < 2^n`. -/
def phiStar (n : Nat) (f : Nat → Int) (h : Nat) : Nat :=
  bestFreqBelow n (f2Deriv n f h) (2 ^ n)

/-- **MAIN THEOREM 2 (END-TO-END GOWERS `U^3 => LARGE 2D DERIVATIVE-GRAPH ADDITIVE ENERGY`)**:
    For ANY `n : Nat`, ANY bounded signed `f : Nat → Int` (`∀ x < 2^n, f x * f x <= B`, `0 <= B`),
    the canonical shift-frequency map `phiStar n f` automatically satisfies:
      `(f2U3 n f)^3 <= (2^n : Int)^5 * B^8 * (L2sq n f)^4 * graphEnergy2D n (fun _ => true) (phiStar n f)`.
    (In particular, for `|f(x)| <= 1` (`B = 1`) and `U^3(f) >= δ * 2^{4n}`, since `L2sq n f <= 2^n`,
    this forces `graphEnergy2D >= δ^3 * 2^{3n}`.) -/
theorem gowers_u3_implies_large_graph_energy (n : Nat) (f : Nat → Int) (B : Int)
    (hB : 0 <= B) (hbnd : ∀ x, x < 2 ^ n → f x * f x <= B) :
    let U3 := f2U3 n f
    let L2 := L2sq n f
    let M : Int := (2 ^ n : Int)
    let M5 := (M * M) * (M * M) * M
    let B4 := (B * B) * (B * B)
    let B8 := B4 * B4
    U3 * U3 * U3 <= M5 * B8 * ((L2 * L2) * (L2 * L2)) * graphEnergy2D n (fun _ => true) (phiStar n f) := by
  dsimp only
  let M : Int := (2 ^ n : Int)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  let S := shiftSpecSum n f (fun _ => true) (phiStar n f)
  have hU3_le : f2U3 n f <= (M * (B * B)) * S := by
    have hM_U3 : M * f2U3 n f <= M * ((M * (B * B)) * S) := by
      unfold f2U3 S shiftSpecSum
      have hlhs_eq :
          M * intFinSum (fun h => f2U2 n (f2Deriv n f h)) (2 ^ n) =
          intFinSum (fun h => intFinSum (fun xi =>
            (walshHat n (f2Deriv n f h) xi * walshHat n (f2Deriv n f h) xi) *
            (walshHat n (f2Deriv n f h) xi * walshHat n (f2Deriv n f h) xi)) (2 ^ n)) (2 ^ n) := by
        rw [← intFinSum_mul_left M]
        apply intFinSum_congr (2 ^ n)
        intro h _
        exact walsh_u2_eq_l4 n (f2Deriv n f h)
      have hrhs_eq :
          M * ((M * (B * B)) * intFinSum (fun h => indInt true *
            (walshHat n (f2Deriv n f h) (phiStar n f h) * walshHat n (f2Deriv n f h) (phiStar n f h))) (2 ^ n)) =
          intFinSum (fun h => (M * (M * (B * B))) *
            (walshHat n (f2Deriv n f h) (phiStar n f h) * walshHat n (f2Deriv n f h) (phiStar n f h))) (2 ^ n) := by
        rw [← Int.mul_assoc, ← intFinSum_mul_left]
        apply intFinSum_congr (2 ^ n)
        intro h _
        simp [indInt]
      rw [hlhs_eq, hrhs_eq]
      apply intFinSum_mono (2 ^ n)
      intro h _
      let g := f2Deriv n f h
      let maxH := walshHat n g (phiStar n f h) * walshHat n g (phiStar n f h)
      have hspec := bestFreqBelow_spec n g (2 ^ n) (Nat.two_pow_pos n)
      have h1 : intFinSum (fun xi => (walshHat n g xi * walshHat n g xi) * (walshHat n g xi * walshHat n g xi)) (2 ^ n) <=
                maxH * intFinSum (fun xi => walshHat n g xi * walshHat n g xi) (2 ^ n) := by
        rw [← intFinSum_mul_left]
        apply intFinSum_mono (2 ^ n)
        intro xi hxi
        exact Int.mul_le_mul_of_nonneg_right (hspec.2 xi hxi) (int_sq_nonneg _)
      rw [walsh_parseval n g] at h1
      have hL2g : L2sq n g <= M * (B * B) := by
        unfold L2sq g f2Deriv
        have h1sum : M * (B * B) = intFinSum (fun _ => B * B) (2 ^ n) := by
          have hk : ∀ k, intFinSum (fun _ => B * B) k = (k : Int) * (B * B) := by
            intro k
            induction k with
            | zero => simp [intFinSum]
            | succ r ihr =>
              simp [intFinSum, ihr]
              grind
          exact (hk (2 ^ n)).symm
        rw [h1sum]
        apply intFinSum_mono (2 ^ n)
        intro x hx
        have hfx := hbnd x hx
        have hfxh := hbnd (bitXor n x h) (bitXor_lt n x h)
        have hre : (f x * f (bitXor n x h)) * (f x * f (bitXor n x h)) =
                   (f x * f x) * (f (bitXor n x h) * f (bitXor n x h)) := by grind
        rw [hre]
        exact Int.mul_le_mul hfx hfxh (int_sq_nonneg _) hB
      have h2 : maxH * (M * L2sq n g) <= (M * (M * (B * B))) * maxH := by
        have hm := Int.mul_le_mul_of_nonneg_left
          (Int.mul_le_mul_of_nonneg_left hL2g (Int.le_of_lt hM_pos))
          (int_sq_nonneg (walshHat n g (phiStar n f h)))
        have hre : maxH * (M * (M * (B * B))) = (M * (M * (B * B))) * maxH := by grind
        rw [hre] at hm
        exact hm
      exact Int.le_trans h1 h2
    by_cases hle : f2U3 n f <= (M * (B * B)) * S
    · exact hle
    · exfalso
      have hgt : (M * (B * B)) * S < f2U3 n f := by omega
      have hm := Int.mul_lt_mul_of_pos_left hgt hM_pos
      omega
  have hU3_nn : 0 <= f2U3 n f := by
    unfold f2U3
    apply intFinSum_nonneg (2 ^ n)
    intro h _
    unfold f2U2
    apply intFinSum_nonneg (2 ^ n)
    intro _ _
    exact int_sq_nonneg _
  by_cases hU3_zero : f2U3 n f = 0
  · rw [hU3_zero]
    simp only [Int.mul_zero]
    have hE_nn : 0 <= graphEnergy2D n (fun _ => true) (phiStar n f) := by
      unfold graphEnergy2D
      apply intFinSum_nonneg (2 ^ n)
      intro _ _
      apply intFinSum_nonneg (2 ^ n)
      intro _ _
      apply intFinSum_nonneg (2 ^ n)
      intro _ _
      apply intFinSum_nonneg (2 ^ n)
      intro _ _
      split <;> omega
    have hM5_nn : 0 <= (M * M) * (M * M) * M :=
      Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg M) (int_sq_nonneg M)) (Int.le_of_lt hM_pos)
    have hB8_nn : 0 <= ((B * B) * (B * B)) * ((B * B) * (B * B)) := int_sq_nonneg _
    have hL4_nn : 0 <= (L2sq n f * L2sq n f) * (L2sq n f * L2sq n f) := int_sq_nonneg _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hM5_nn hB8_nn) hL4_nn) hE_nn
  · have hU3_pos : 0 < f2U3 n f := by omega
    have hphi_lt : ∀ h, h < 2 ^ n → phiStar n f h < 2 ^ n :=
      fun h _ => (bestFreqBelow_spec n (f2Deriv n f h) (2 ^ n) (Nat.two_pow_pos n)).1
    have hcoup := gowers_u3_shift_coupling_energy n f (fun _ => true) (phiStar n f) hphi_lt
    have hsq2 := Int.mul_le_mul hU3_le hU3_le hU3_nn (Int.le_trans hU3_nn hU3_le)
    have hsq4 := Int.mul_le_mul hsq2 hsq2 (int_sq_nonneg _) (Int.le_trans (int_sq_nonneg _) hsq2)
    have hre_rhs : (((M * (B * B)) * S) * ((M * (B * B)) * S)) * (((M * (B * B)) * S) * ((M * (B * B)) * S)) =
                   (((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B)))) * ((S * S) * (S * S)) := by grind
    rw [hre_rhs] at hsq4
    have hpref_nn : 0 <= ((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B))) :=
      Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have hcomb := Int.le_trans hsq4 (Int.mul_le_mul_of_nonneg_left hcoup hpref_nn)
    have hl_re : (f2U3 n f * f2U3 n f) * (f2U3 n f * f2U3 n f) =
                 f2U3 n f * (f2U3 n f * f2U3 n f * f2U3 n f) := by grind
    have hr_re : (((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B)))) *
                 (M * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) * f2U3 n f *
                  graphEnergy2D n (fun _ => true) (phiStar n f)) =
                 f2U3 n f * (((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
                  ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) *
                  graphEnergy2D n (fun _ => true) (phiStar n f)) := by grind
    rw [hl_re, hr_re] at hcomb
    by_cases hfin :
        f2U3 n f * f2U3 n f * f2U3 n f <=
        ((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
        ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) *
        graphEnergy2D n (fun _ => true) (phiStar n f)
    · exact hfin
    · exfalso
      have hgt :
          ((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
          ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) *
          graphEnergy2D n (fun _ => true) (phiStar n f) <
          f2U3 n f * f2U3 n f * f2U3 n f := by omega
      have hm := Int.mul_lt_mul_of_pos_left hgt hU3_pos
      omega

/-! ### Part 5: Sharpness & Non-Vacuity Check on the Constant-1 Function -/

/-- Exact sharpness and non-vacuity sanity check: for every `n : Nat`, the constant-1
    function `f := fun _ => 1` (`B = 1`, `H := fun _ => true`) satisfies all hypotheses
    of `gowers_u3_shift_coupling_energy` and `gowers_u3_implies_large_graph_energy`
    and attains exact equality in both inequalities (`phiStar = 0`, `L2sq = M`,
    `shiftSpecSum = M^3`, `f2U3 = M^4`, `graphEnergy2D = M^3`). -/
theorem gowers_u3_coupling_sharp_const_one (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let M : Int := (2 ^ n : Int)
    let M5 := (M * M) * (M * M) * M
    let L2 := L2sq n f
    let S := shiftSpecSum n f (fun _ => true) (phiStar n f)
    let U3 := f2U3 n f
    let E2 := graphEnergy2D n (fun _ => true) (phiStar n f)
    (∀ x, x < 2 ^ n → f x * f x <= (1 : Int)) ∧
    (∀ h, h < 2 ^ n → phiStar n f h = 0) ∧
    (S * S) * (S * S) = M * ((L2 * L2) * (L2 * L2)) * U3 * E2 ∧
    U3 * U3 * U3 = M5 * (1 : Int) * ((L2 * L2) * (L2 * L2)) * E2 := by
  dsimp only
  let f : Nat → Int := fun _ => 1
  let M : Int := (2 ^ n : Int)
  have hconst : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
    intro c k
    induction k with
    | zero => simp [intFinSum]
    | succ r ihr =>
      simp only [intFinSum, ihr]
      grind
  have hconst2 : ∀ c : Int, intFinSum (fun _ => c) (2 ^ n) = M * c := by
    intro c
    rw [hconst c (2 ^ n)]
    simp [M]
  have hderiv : ∀ h x, f2Deriv n f h x = 1 := fun _ _ => by simp [f2Deriv, f]
  have hhat1 : ∀ g : Nat → Int, (∀ x, g x = 1) → ∀ gam, gam < 2 ^ n →
      walshHat n g gam = if gam = 0 then M else 0 := by
    intro g hg gam hgam
    unfold walshHat
    have hc : ∀ x, x < 2 ^ n → g x * walshChi n gam x = walshChi n gam x := by
      intro x _
      rw [hg x]
      simp
    rw [intFinSum_congr (2 ^ n) hc, walsh_sum_single n gam hgam]
  have hbest0 : ∀ g : Nat → Int, (∀ x, g x = 1) → ∀ k, 0 < k → k <= 2 ^ n →
      bestFreqBelow n g k = 0 := by
    intro g hg k hk hkle
    induction k with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero => simp [bestFreqBelow]
      | succ r' =>
        have hb : bestFreqBelow n g (r' + 1) = 0 := ihr (Nat.succ_pos r') (by omega)
        have hdef : bestFreqBelow n g (r' + 2) =
            if walshHat n g (bestFreqBelow n g (r' + 1)) * walshHat n g (bestFreqBelow n g (r' + 1)) <
               walshHat n g (r' + 1) * walshHat n g (r' + 1)
            then r' + 1 else bestFreqBelow n g (r' + 1) := rfl
        rw [hdef, hb]
        have h0 := hhat1 g hg 0 (Nat.two_pow_pos n)
        have hne : r' + 1 ≠ 0 := by omega
        have hr := hhat1 g hg (r' + 1) (by omega)
        rw [h0, hr]
        simp only [ite_true, hne, ite_false, Int.mul_zero]
        have hsq_nn : 0 <= M * M := int_sq_nonneg M
        have hnot : ¬ (M * M < 0) := by omega
        simp only [hnot, ite_false]
  have hphi0 : ∀ h, h < 2 ^ n → phiStar n f h = 0 := by
    intro h _
    unfold phiStar
    exact hbest0 (f2Deriv n f h) (hderiv h) (2 ^ n) (Nat.two_pow_pos n) (Nat.le_refl _)
  have hL2 : L2sq n f = M := by
    unfold L2sq
    have hc : ∀ x, x < 2 ^ n → f x * f x = 1 := fun _ _ => by simp [f]
    rw [intFinSum_congr (2 ^ n) hc, hconst2 1]
    simp
  have hU3 : f2U3 n f = (M * M) * (M * M) := by
    unfold f2U3 f2U2
    have hinner : ∀ h, h < 2 ^ n →
        intFinSum (fun h2 =>
          intFinSum (fun x => f2Deriv n (f2Deriv n f h) h2 x) (2 ^ n) *
          intFinSum (fun x => f2Deriv n (f2Deriv n f h) h2 x) (2 ^ n)) (2 ^ n) =
        M * (M * M) := by
      intro h _
      have hc2 : ∀ h2, h2 < 2 ^ n →
          intFinSum (fun x => f2Deriv n (f2Deriv n f h) h2 x) (2 ^ n) *
          intFinSum (fun x => f2Deriv n (f2Deriv n f h) h2 x) (2 ^ n) = M * M := by
        intro h2 _
        have hc3 : ∀ x, x < 2 ^ n → f2Deriv n (f2Deriv n f h) h2 x = 1 := by
          intro x _
          simp [f2Deriv, f]
        rw [intFinSum_congr (2 ^ n) hc3, hconst2 1]
        simp
      rw [intFinSum_congr (2 ^ n) hc2, hconst2 (M * M)]
    rw [intFinSum_congr (2 ^ n) hinner, hconst2 (M * (M * M))]
    grind
  have hS : shiftSpecSum n f (fun _ => true) (phiStar n f) = M * (M * M) := by
    unfold shiftSpecSum
    have hc : ∀ h, h < 2 ^ n →
        indInt true * (walshHat n (f2Deriv n f h) (phiStar n f h) *
          walshHat n (f2Deriv n f h) (phiStar n f h)) = M * M := by
      intro h hh
      rw [hphi0 h hh, hhat1 (f2Deriv n f h) (hderiv h) 0 (Nat.two_pow_pos n)]
      simp [indInt]
    rw [intFinSum_congr (2 ^ n) hc, hconst2 (M * M)]
  have hE : graphEnergy2D n (fun _ => true) (phiStar n f) = M * (M * M) := by
    unfold graphEnergy2D
    have h4 : ∀ h1 h2 h3, h1 < 2 ^ n → h2 < 2 ^ n → h3 < 2 ^ n →
        intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0) &&
             decide (bitXor n (bitXor n (phiStar n f h1) (phiStar n f h2))
               (bitXor n (phiStar n f h3) (phiStar n f h4)) = 0)
          then (1 : Int) else 0) (2 ^ n) = 1 := by
      intro h1 h2 h3 hh1 hh2 hh3
      let target := bitXor n (bitXor n h1 h2) h3
      have htarget : target < 2 ^ n := bitXor_lt n _ _
      have hc : ∀ h4, h4 < 2 ^ n →
          (if true && true && true && true &&
             decide (bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0) &&
             decide (bitXor n (bitXor n (phiStar n f h1) (phiStar n f h2))
               (bitXor n (phiStar n f h3) (phiStar n f h4)) = 0)
          then (1 : Int) else 0) = (if h4 = target then 1 else 0) := by
        intro h4 hh4
        rw [hphi0 h1 hh1, hphi0 h2 hh2, hphi0 h3 hh3, hphi0 h4 hh4, bitXor_self]
        have hiff : bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0 ↔ h4 = target := by
          constructor
          · intro hz
            have hstep : bitXor n (bitXor n h1 h2) (bitXor n (bitXor n h1 h2) (bitXor n h3 h4)) =
                         bitXor n (bitXor n h1 h2) 0 := by rw [hz]
            rw [bitXor_cancel_left n _ _ (bitXor_lt n h3 h4),
                bitXor_zero_right n _ (bitXor_lt n h1 h2)] at hstep
            have hstep2 : bitXor n h3 (bitXor n h3 h4) = bitXor n h3 (bitXor n h1 h2) := by
              rw [hstep]
            rw [bitXor_cancel_left n h3 h4 hh4, bitXor_comm n h3] at hstep2
            exact hstep2
          · intro heq
            subst heq
            change bitXor n (bitXor n h1 h2) (bitXor n h3 (bitXor n (bitXor n h1 h2) h3)) = 0
            rw [bitXor_comm n (bitXor n h1 h2) h3,
                bitXor_cancel_left n h3 (bitXor n h1 h2) (bitXor_lt n h1 h2),
                bitXor_self]
        by_cases he : h4 = target
        · have hz := hiff.mpr he
          rw [hz]
          simp [he]
        · have hnz : bitXor n (bitXor n h1 h2) (bitXor n h3 h4) ≠ 0 := fun hz => he (hiff.mp hz)
          simp [he, hnz]
      rw [intFinSum_congr (2 ^ n) hc, intFinSum_indicator_eq (fun _ => (1 : Int)) target (2 ^ n) htarget]
    have h3 : ∀ h1 h2, h1 < 2 ^ n → h2 < 2 ^ n →
        intFinSum (fun h3 => intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0) &&
             decide (bitXor n (bitXor n (phiStar n f h1) (phiStar n f h2))
               (bitXor n (phiStar n f h3) (phiStar n f h4)) = 0)
          then (1 : Int) else 0) (2 ^ n)) (2 ^ n) = M := by
      intro h1 h2 hh1 hh2
      rw [intFinSum_congr (2 ^ n) (fun h3 hh3 => h4 h1 h2 h3 hh1 hh2 hh3), hconst2 1]
      simp
    have h2 : ∀ h1, h1 < 2 ^ n →
        intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (bitXor n (bitXor n h1 h2) (bitXor n h3 h4) = 0) &&
             decide (bitXor n (bitXor n (phiStar n f h1) (phiStar n f h2))
               (bitXor n (phiStar n f h3) (phiStar n f h4)) = 0)
          then (1 : Int) else 0) (2 ^ n)) (2 ^ n)) (2 ^ n) = M * M := by
      intro h1 hh1
      rw [intFinSum_congr (2 ^ n) (fun h2 hh2 => h3 h1 h2 hh1 hh2), hconst2 M]
    rw [intFinSum_congr (2 ^ n) h2, hconst2 (M * M)]
  refine ⟨fun _ _ => by simp, hphi0, ?_, ?_⟩
  · change (shiftSpecSum n f (fun _ => true) (phiStar n f) *
            shiftSpecSum n f (fun _ => true) (phiStar n f)) *
           (shiftSpecSum n f (fun _ => true) (phiStar n f) *
            shiftSpecSum n f (fun _ => true) (phiStar n f)) =
           M * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) * f2U3 n f *
           graphEnergy2D n (fun _ => true) (phiStar n f)
    rw [hS, hL2, hU3, hE]
    grind
  · change f2U3 n f * f2U3 n f * f2U3 n f =
           ((M * M) * (M * M) * M) * 1 * ((L2sq n f * L2sq n f) * (L2sq n f * L2sq n f)) *
           graphEnergy2D n (fun _ => true) (phiStar n f)
    rw [hU3, hL2, hE]
    grind

end Erdos142.GowersU3Coupling
