set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M063 — Universal All-`k` Gowers (2001) Generalized von Neumann & Popular-Shift Bridge on `Z/NZ`

- **Original atlas filename:** `Z_Gowers01_Inductive_kAP_Bridge.lean`
- **Namespace:** `Erdos142.ZGowers01InductiveBridge`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to Lean 4 proof-script and syntax issues: single-line `:= by ...; ...`
sequencing (where trailing tactics parsed inside `by omega`/`by grind`), the
`intFinSum_swap` zero-case rewrite, the `Int.le_total 1 S` split inside `int_cs_1d`
(repaired via `Int.le_total 0 S`), rewrite direction in `int_sum_pow2p_le`, explicit
argument synthesis in `hbd`/`Uk1`, and deprecated `Int.ofNat_*` names. No mathematical
defects were found in any of the 29 original theorem statements. All 29 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0
Core, accompanied by supplementary non-vacuity and sharpness theorems confirming that
the factorial coprimality hypothesis is satisfiable for every `r : Nat` (via
`N = (r + 1)! + 1`) and that the all-`k` Generalized von Neumann bound attains exact
constant-1 equality on the constant function `fs _ _ := 1`.

**Exact formal boundary:** This module machine-checks exact integer versions of
classical Gowers (2001) uniformity inequalities on `Z/NZ` for signed functions
`Nat → Int`: (1) the power-of-2 Jensen / Cauchy-Schwarz inequality
`(∑ g)^(2^p) <= N^(2^p - 1) * ∑ g^(2^p)`; (2) one-step last-factor elimination
for `(k + 2)`-term arithmetic progressions (`z_kAP_step_elim`); (3) the universal
all-`r` sharp constant-1 Generalized von Neumann inequality for `(r + 2)`-term
arithmetic progressions (`T_kAP_Z N (r + 1) fs`) controlled by the unnormalized
Gowers `U^{r + 1}` norm (`Uk1 N r (fs 0)`) whenever `N > 0` is coprime to `(r + 1)!`
and `|fs j| <= 1` for `1 <= j <= r + 1`; and (4) universal all-`r` derivative
pigeonhole (`z_uk1_exists_dense_deriv`), boundedness (`Uk1_bounded_le`), and
reverse-Markov popular-shift extraction (`z_uk1_popular_shifts`). This module does
not formalize Gowers inverse theorems for `U^s`, density-increment iterations, or
any resolution of Erdős Problem #142.
-/

namespace Erdos142.ZGowers01InductiveBridge

/-! ### Part 1: Finite Sums, Power-of-2 Jensen CS & Modular Bijections on `Z/NZ` -/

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
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then g i else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_pow_nonneg {x : Int} (hx : 0 <= x) : ∀ p, 0 <= x ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx p) hx

theorem int_pow_le_pow {a b : Int} (ha : 0 <= a) (hab : a <= b) : ∀ p, a ^ p <= b ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_le_pow ha hab p) hab ha (int_pow_nonneg (by omega) p)

theorem int_pow2p_nonneg (x : Int) : ∀ p, 0 <= x ^ (2 ^ (p + 1))
  | 0 => by
    have h2 : x ^ 2 = x * x := by grind
    rw [show 2 ^ 1 = 2 by rfl, h2]
    exact int_sq_nonneg x
  | p + 1 => by
    have he : 2 ^ (p + 2) = 2 ^ (p + 1) + 2 ^ (p + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [he, Int.pow_add]
    exact int_sq_nonneg _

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

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m <= (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

/-- Power-of-2 Jensen / Cauchy-Schwarz inequality:
    For every `p : Nat` and `g : Nat → Int`,
    `(∑_{h < N} g h) ^ (2^p) <= N ^ (2^p - 1) * ∑_{h < N} (g h) ^ (2^p)`. -/
theorem int_sum_pow2p_le (N : Nat) :
    ∀ p (g : Nat → Int),
      (intFinSum g N) ^ (2 ^ p) <= ((N : Int) ^ (2 ^ p - 1)) * intFinSum (fun h => (g h) ^ (2 ^ p)) N
  | 0, g => by
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.pow_one]
    exact Int.le_refl _
  | p + 1, g => by
    have hcs := int_cs_1d_const g N
    have hpow := int_pow_le_pow (int_sq_nonneg (intFinSum g N)) hcs (2 ^ p)
    have ih := int_sum_pow2p_le N p (fun h => g h * g h)
    have hl : (intFinSum g N) ^ (2 ^ (p + 1)) = (intFinSum g N * intFinSum g N) ^ (2 ^ p) := by
      have he : 2 ^ (p + 1) = 2 * 2 ^ p := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_mul]
      congr 1
      grind
    rw [← hl, Int.mul_pow] at hpow
    have hcomb := Int.le_trans hpow
      (Int.mul_le_mul_of_nonneg_left ih (int_pow_nonneg (Int.natCast_nonneg N) (2 ^ p)))
    have hNpow : (N : Int) ^ (2 ^ p) * (N : Int) ^ (2 ^ p - 1) = (N : Int) ^ (2 ^ (p + 1) - 1) := by
      rw [← Int.pow_add]
      congr 1
      have hpos : 1 <= 2 ^ p := Nat.one_le_pow p 2 (by omega)
      rw [Nat.pow_succ]
      omega
    rw [← Int.mul_assoc, hNpow] at hcomb
    have hcon : intFinSum (fun h => (g h * g h) ^ (2 ^ p)) N =
                intFinSum (fun h => (g h) ^ (2 ^ (p + 1))) N := by
      apply intFinSum_congr N
      intro h _
      have he : 2 ^ (p + 1) = 2 * 2 ^ p := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_mul]
      congr 1
      grind
    rw [hcon] at hcomb
    exact hcomb

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    unfold r
    simp [Nat.add_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hsp1 := intFinSum_split (fun x => f ((x + r) % N)) a r
  rw [← hsplit] at hsp1
  rw [hsp1]
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [h1, h2, Int.add_comm]
  have hsp2 := intFinSum_split f r a
  rw [(by omega : r + a = N)] at hsp2
  rw [hsp2]

theorem intFinSum_mod_scale_eq (N c inv : Nat) (hN : 0 < N) (hinv : (c * inv) % N = 1) (f : Nat → Int) :
    intFinSum (fun x => f ((c * x) % N)) N = intFinSum f N := by
  have hbij : ∀ x y, x < N → y < N → ((c * x) % N = y ↔ x = (inv * y) % N) := by
    intro x y hx hy
    constructor
    · intro heq
      have h1 : (inv * (c * x)) % N = (inv * y) % N := by
        rw [Nat.mul_mod inv (c * x), heq, Nat.mul_mod inv y, Nat.mod_eq_of_lt hy]
      have h2 : (inv * (c * x)) % N = x := by
        have hass : inv * (c * x) = (c * inv) * x := by grind
        rw [hass, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
      rw [h2] at h1
      exact h1
    · intro heq
      subst heq
      rw [Nat.mul_mod c ((inv * y) % N), Nat.mod_mod, ← Nat.mul_mod]
      have hass : c * (inv * y) = (c * inv) * y := by grind
      rw [hass, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  have h1 : intFinSum (fun x => f ((c * x) % N)) N =
            intFinSum (fun x => intFinSum (fun y => if y = (c * x) % N then f y else 0) N) N := by
    apply intFinSum_congr N
    intro x _
    exact (intFinSum_indicator f ((c * x) % N) N (Nat.mod_lt _ hN)).symm
  rw [h1, intFinSum_swap]
  apply intFinSum_congr N
  intro y hy
  have h2 : ∀ x, x < N → (if y = (c * x) % N then f y else 0) = if x = (inv * y) % N then f y else 0 := by
    intro x hx
    by_cases heq : (c * x) % N = y
    · have hxy := (hbij x y hx hy).mp heq
      have hL : (if y = (c * x) % N then f y else 0) = f y := by simp [heq.symm]
      have hR : (if x = (inv * y) % N then f y else 0) = f y := by simp [hxy]
      rw [hL, hR]
    · have hne : x ≠ (inv * y) % N := fun h => heq ((hbij x y hx hy).mpr h)
      have hne2 : y ≠ (c * x) % N := fun h => heq h.symm
      simp [hne, hne2]
  rw [intFinSum_congr N h2, intFinSum_indicator (fun _ => f y) ((inv * y) % N) N (Nat.mod_lt _ hN)]

theorem intFinSum_mod_neg_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    intFinSum (fun x => f ((N - x % N) % N)) N = intFinSum f N := by
  by_cases hN1 : N = 1
  · subst hN1
    simp [intFinSum]
  · have hinv : ((N - 1) * (N - 1)) % N = 1 := by
      have he : (N - 1) * (N - 1) = 1 + (N - 2) * N := by
        have hi : (((N - 1) * (N - 1) : Nat) : Int) = ((1 + (N - 2) * N : Nat) : Int) := by
          have s1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := Int.natCast_sub (by omega)
          have s2 : ((N - 2 : Nat) : Int) = (N : Int) - 2 := Int.natCast_sub (by omega)
          push_cast
          rw [s1, s2]
          grind
        exact Int.ofNat.inj hi
      rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hcon : ∀ x, x < N → f ((N - x % N) % N) = f (((N - 1) * x) % N) := by
      intro x hx
      congr 1
      rw [Nat.mod_eq_of_lt hx]
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have he : (N - 1) * x = (N - x) + (x - 1) * N := by
          have hi : (((N - 1) * x : Nat) : Int) = (((N - x) + (x - 1) * N : Nat) : Int) := by
            have s1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := Int.natCast_sub (by omega)
            have s2 : ((N - x : Nat) : Int) = (N : Int) - x := Int.natCast_sub (by omega)
            have s3 : ((x - 1 : Nat) : Int) = (x : Int) - 1 := Int.natCast_sub (by omega)
            push_cast
            rw [s1, s2, s3]
            grind
          exact Int.ofNat.inj hi
        rw [he, Nat.add_mul_mod_self_right]
    rw [intFinSum_congr N hcon]
    exact intFinSum_mod_scale_eq N (N - 1) (N - 1) hN hinv f

/-! ### Part 2: Universal Inductive `U^{r+1}` Norm & All-`k` Gowers (2001) GvN on `Z/NZ` -/

def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

def derivZ (N : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f ((x + h) % N)

/-- Universal Inductive Gowers `U^{r+1}` Norm (unnormalized `2^(r+1)`-th power) on `Z/NZ`:
    `Uk1 N 0 f = (∑ f)^2`, `Uk1 N (r + 1) f = ∑_{h < N} Uk1 N r (Δ_h f)`. -/
def Uk1 (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => let s := intFinSum f N; s * s
  | r + 1, f => intFinSum (fun h => Uk1 N r (derivZ N f h)) N

theorem Uk1_congr (N : Nat) :
    ∀ r (f g : Nat → Int), (∀ x, x < N → f x = g x) → Uk1 N r f = Uk1 N r g
  | 0, f, g, hfg => by
    unfold Uk1
    rw [intFinSum_congr N hfg]
  | r + 1, f, g, hfg => by
    unfold Uk1
    apply intFinSum_congr N
    intro h _
    apply Uk1_congr N r
    intro x hx
    unfold derivZ
    have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
    rw [hfg x hx, hfg ((x + h) % N) (Nat.mod_lt _ hN)]

theorem Uk1_nonneg (N : Nat) : ∀ r (f : Nat → Int), 0 <= Uk1 N r f
  | 0, _ => int_sq_nonneg _
  | r + 1, f => intFinSum_nonneg N (fun h _ => Uk1_nonneg N r (derivZ N f h))

theorem Uk1_mod_shift (N : Nat) (hN : 0 < N) (r : Nat) (f : Nat → Int) (h : Nat) :
    Uk1 N r (derivZ N f (h % N)) = Uk1 N r (derivZ N f h) := by
  let _ := hN
  apply Uk1_congr N r
  intro x _
  unfold derivZ
  congr 2
  rw [Nat.add_mod x (h % N), Nat.mod_mod, ← Nat.add_mod]

/-- General `m`-term AP product `∏_{j < m} fs j ((x + j * d) % N)` on `Z/NZ`. -/
def apProd (N : Nat) (fs : Nat → Nat → Int) (x d : Nat) : Nat → Int
  | 0 => 1
  | m + 1 => apProd N fs x d m * fs m ((x + m * d) % N)

def T_kAP_Z (N k : Nat) (fs : Nat → Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d => apProd N fs x d (k + 1)) N) N

/-- Exact 1-step last-factor elimination lemma for `(k + 2)`-APs on `Z/NZ`. -/
theorem z_kAP_step_elim (N k : Nat) (hN : 0 < N) (fs : Nat → Nat → Int)
    (hlast : ∀ x, x < N → fs (k + 1) x * fs (k + 1) x <= 1) :
    T_kAP_Z N (k + 1) fs * T_kAP_Z N (k + 1) fs <=
      (N : Int) * intFinSum (fun h => T_kAP_Z N k (fun j => derivZ N (fs j) ((k + 1 - j) * h))) N := by
  have hcancel_mod : ∀ A B C, (A + C) % N = (B + C) % N → A % N = B % N := by
    intro A B C heq
    have hm : (A + C + (N - C % N)) % N = (B + C + (N - C % N)) % N := by
      rw [Nat.add_mod (A + C), heq, ← Nat.add_mod]
    have hc := Nat.mod_lt C hN
    have ea : A + C + (N - C % N) = A + (C / N + 1) * N := by
      have hdiv := Nat.div_add_mod C N
      grind
    have eb : B + C + (N - C % N) = B + (C / N + 1) * N := by
      have hdiv := Nat.div_add_mod C N
      grind
    rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm
    exact hm
  have hmod_add_left : ∀ a b, (a % N + b) % N = (a + b) % N := by
    intro a b
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsub_add : ∀ x d j, j <= k + 1 →
      zSub N ((x + (k + 1) * d) % N) ((k + 1 - j) * d) = (x + j * d) % N := by
    intro x d j hj
    unfold zSub
    have hd_lt := Nat.mod_lt ((k + 1 - j) * d) hN
    apply hcancel_mod _ _ ((k + 1 - j) * d)
    rw [Nat.add_assoc ((x + (k + 1) * d) % N), hmod_add_left, ← Nat.add_assoc]
    have h1 : x + (k + 1) * d + (N - ((k + 1 - j) * d) % N) + (k + 1 - j) * d =
              x + (k + 1) * d + (((k + 1 - j) * d) / N + 1) * N := by
      have hdiv := Nat.div_add_mod ((k + 1 - j) * d) N
      grind
    have h2 : x + j * d + (k + 1 - j) * d = x + (k + 1) * d := by
      have hmul : j * d + (k + 1 - j) * d = (k + 1) * d := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hj]
      omega
    rw [h1, Nat.add_mul_mod_self_right, h2]
  have hsub_shift : ∀ y d h c,
      zSub N y (c * ((d + (N - h % N)) % N)) = (zSub N y (c * d) + c * h) % N := by
    intro y d h c
    unfold zSub
    have hd_lt := Nat.mod_lt (c * d) hN
    have hh_lt := Nat.mod_lt h hN
    have h1' : ((c * ((d + (N - h % N)) % N)) + c * h) % N = (c * d) % N := by
      rw [Nat.add_mod, Nat.mul_mod c ((d + _) % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have he0 : d + (N - h % N) + h = d + (h / N + 1) * N := by
        have hdiv := Nat.div_add_mod h N
        have hmul : (h / N + 1) * N = N * (h / N) + N := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have he : c * (d + (N - h % N)) + c * h = c * d + (c * (h / N + 1)) * N := by
        calc c * (d + (N - h % N)) + c * h
            = c * (d + (N - h % N) + h) := by rw [← Nat.mul_add]
          _ = c * (d + (h / N + 1) * N) := by rw [he0]
          _ = c * d + (c * (h / N + 1)) * N := by rw [Nat.mul_add, Nat.mul_assoc]
      rw [he, Nat.add_mul_mod_self_right]
    have h2' : ((N - (c * ((d + (N - h % N)) % N)) % N) + c * d) % N = (c * h) % N := by
      have hlt2 := Nat.mod_lt (c * ((d + (N - h % N)) % N)) hN
      apply hcancel_mod _ _ ((c * ((d + (N - h % N)) % N)) % N)
      have hl : (N - (c * ((d + (N - h % N)) % N)) % N) + c * d +
                (c * ((d + (N - h % N)) % N)) % N = c * d + N := by omega
      rw [hl, Nat.add_mod_right, Nat.add_mod (c * h), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_comm (c * h), h1']
    rw [hmod_add_left]
    apply hcancel_mod _ _ (c * d)
    rw [Nat.add_assoc y, Nat.add_mod y, h2', ← Nat.add_mod]
    have hr : y + (N - (c * d) % N) + c * h + c * d = (y + c * h) + ((c * d) / N + 1) * N := by
      have hdiv := Nat.div_add_mod (c * d) N
      grind
    rw [hr, Nat.add_mul_mod_self_right]
  let subProd : Nat → Nat → Nat → Int := fun y d m =>
    Nat.rec (motive := fun _ => Int) 1 (fun j acc => acc * fs j (zSub N y ((k + 1 - j) * d))) m
  have hsubProd_succ : ∀ y d m,
      subProd y d (m + 1) = subProd y d m * fs m (zSub N y ((k + 1 - m) * d)) := fun _ _ _ => rfl
  have hsubProd_eq : ∀ x d m, m <= k + 1 →
      subProd ((x + (k + 1) * d) % N) d m = apProd N fs x d m := by
    intro x d m
    induction m with
    | zero => intro _; rfl
    | succ q ih =>
      intro hq
      rw [hsubProd_succ, apProd, ih (by omega), hsub_add x d q (by omega)]
  let A : Nat → Int := fun y => intFinSum (fun d => subProd y d (k + 1)) N
  have hT_eq : T_kAP_Z N (k + 1) fs = intFinSum (fun y => fs (k + 1) y * A y) N := by
    unfold T_kAP_Z
    rw [intFinSum_swap]
    have hd : ∀ d, d < N →
        intFinSum (fun x => apProd N fs x d (k + 2)) N =
        intFinSum (fun y => fs (k + 1) y * subProd y d (k + 1)) N := by
      intro d _
      rw [← intFinSum_mod_add_eq N hN (fun y => fs (k + 1) y * subProd y d (k + 1)) ((k + 1) * d)]
      apply intFinSum_congr N
      intro x _
      simp only [apProd]
      rw [hsubProd_eq x d (k + 1) (Nat.le_refl _)]
      grind
    rw [intFinSum_congr N hd, intFinSum_swap]
    apply intFinSum_congr N
    intro y _
    unfold A
    rw [intFinSum_mul_left]
  rw [hT_eq]
  have hcs := int_cs_1d (fs (k + 1)) A N
  have hL : intFinSum (fun y => fs (k + 1) y * fs (k + 1) y) N <= (N : Int) := by
    have hs := intFinSum_mono N hlast
    rw [intFinSum_const, Int.mul_one] at hs
    exact hs
  have hA_eq : intFinSum (fun y => A y * A y) N =
               intFinSum (fun h => T_kAP_Z N k (fun j => derivZ N (fs j) ((k + 1 - j) * h))) N := by
    have hprod_mul : ∀ y d h m,
        subProd y d m * subProd y ((d + (N - h % N)) % N) m =
        Nat.rec (motive := fun _ => Int) 1
          (fun j acc => acc * derivZ N (fs j) ((k + 1 - j) * h) (zSub N y ((k + 1 - j) * d))) m := by
      intro y d h m
      induction m with
      | zero => rfl
      | succ q ih =>
        simp only [hsubProd_succ]
        have hmul : (subProd y d q * fs q (zSub N y ((k + 1 - q) * d))) *
                    (subProd y ((d + (N - h % N)) % N) q *
                      fs q (zSub N y ((k + 1 - q) * ((d + (N - h % N)) % N)))) =
                    (subProd y d q * subProd y ((d + (N - h % N)) % N) q) *
                    (fs q (zSub N y ((k + 1 - q) * d)) *
                      fs q (zSub N y ((k + 1 - q) * ((d + (N - h % N)) % N)))) := by grind
        rw [hmul, ih, hsub_shift y d h (k + 1 - q)]
        rfl
    have hprod_shift : ∀ x d h m, m <= k + 1 →
        Nat.rec (motive := fun _ => Int) 1
          (fun j acc => acc * derivZ N (fs j) ((k + 1 - j) * h)
            (zSub N ((x + (k + 1) * d) % N) ((k + 1 - j) * d))) m =
        apProd N (fun j => derivZ N (fs j) ((k + 1 - j) * h)) x d m := by
      intro x d h m
      induction m with
      | zero => intro _; rfl
      | succ q ih =>
        intro hq
        simp only [apProd]
        rw [ih (by omega), hsub_add x d q (by omega)]
    have hexp : ∀ y, y < N →
        A y * A y = intFinSum (fun d => intFinSum (fun h =>
          Nat.rec (motive := fun _ => Int) 1
            (fun j acc => acc * derivZ N (fs j) ((k + 1 - j) * h) (zSub N y ((k + 1 - j) * d)))
            (k + 1)) N) N := by
      intro y _
      unfold A
      rw [← intFinSum_mul_right]
      apply intFinSum_congr N
      intro d _
      rw [← intFinSum_mul_left]
      rw [← intFinSum_mod_add_eq N hN (fun d2 => subProd y d (k + 1) * subProd y d2 (k + 1)) d]
      rw [← intFinSum_mod_neg_eq N hN]
      apply intFinSum_congr N
      intro h _
      have hc : ((N - h % N) % N + d) % N = (d + (N - h % N)) % N := by
        rw [Nat.add_mod ((N - h % N) % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      rw [hc, hprod_mul y d h (k + 1)]
    rw [intFinSum_congr N hexp, intFinSum_swap]
    have hsh : ∀ d, d < N →
        intFinSum (fun y => intFinSum (fun h =>
          Nat.rec (motive := fun _ => Int) 1
            (fun j acc => acc * derivZ N (fs j) ((k + 1 - j) * h) (zSub N y ((k + 1 - j) * d)))
            (k + 1)) N) N =
        intFinSum (fun x => intFinSum (fun h =>
          apProd N (fun j => derivZ N (fs j) ((k + 1 - j) * h)) x d (k + 1)) N) N := by
      intro d _
      rw [← intFinSum_mod_add_eq N hN (fun y => intFinSum (fun h =>
        Nat.rec (motive := fun _ => Int) 1
          (fun j acc => acc * derivZ N (fs j) ((k + 1 - j) * h) (zSub N y ((k + 1 - j) * d)))
          (k + 1)) N) ((k + 1) * d)]
      apply intFinSum_congr N
      intro x _
      apply intFinSum_congr N
      intro h _
      exact hprod_shift x d h (k + 1) (Nat.le_refl _)
    rw [intFinSum_congr N hsh, intFinSum_swap]
    rw [intFinSum_congr N (fun x _ => intFinSum_swap _ N N), intFinSum_swap]
    rfl
  have hAnn : 0 <= intFinSum (fun y => A y * A y) N := intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)
  have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL hAnn)
  rw [hA_eq] at hres
  exact hres

/-- Universal all-`r` sharp constant-1 Gowers (2001) Generalized von Neumann theorem on `Z/NZ`:
    For every `r : Nat` (controlling the `(r + 2)`-term AP count `T_kAP_Z N (r + 1) fs`),
    every `N > 0` coprime to `(r + 1)!`, and every `fs` with `|fs j| <= 1` (`1 <= j <= r + 1`):
      `(T_kAP_Z N (r + 1) fs) ^ (2 ^ (r + 1)) <= (N : Int) ^ (2 ^ (r + 2) - r - 2) * Uk1 N r (fs 0)`. -/
theorem z_kAP_uk_gvn_inductive (N : Nat) (hN : 0 < N) :
    ∀ r (fs : Nat → Nat → Int),
      (∀ c, 1 <= c ∧ c <= r + 1 → ∃ inv, (c * inv) % N = 1) →
      (∀ j, 1 <= j ∧ j <= r + 1 → ∀ x, x < N → fs j x * fs j x <= 1) →
      (T_kAP_Z N (r + 1) fs) ^ (2 ^ (r + 1)) <= ((N : Int) ^ (2 ^ (r + 2) - r - 2)) * Uk1 N r (fs 0)
  | 0, fs, _, hbd => by
    have hT2 : T_kAP_Z N 1 fs = intFinSum (fs 0) N * intFinSum (fs 1) N := by
      unfold T_kAP_Z
      have hx : ∀ x, x < N → intFinSum (fun d => apProd N fs x d 2) N = fs 0 x * intFinSum (fs 1) N := by
        intro x hx
        simp only [apProd, Int.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.mod_eq_of_lt hx]
        rw [intFinSum_mul_left]
        congr 1
        rw [intFinSum_congr N (fun d _ => by rw [Nat.add_comm]), intFinSum_mod_add_eq N hN (fs 1) x]
      rw [intFinSum_congr N hx, intFinSum_mul_right]
    rw [hT2]
    have hcs1 := int_cs_1d_const (fs 1) N
    have hL1 : intFinSum (fun i => fs 1 i * fs 1 i) N <= (N : Int) := by
      have hs := intFinSum_mono N (hbd 1 ⟨by omega, by omega⟩)
      rw [intFinSum_const, Int.mul_one] at hs
      exact hs
    have hf1_sq : intFinSum (fs 1) N * intFinSum (fs 1) N <= (N : Int) * (N : Int) :=
      Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_left hL1 (Int.natCast_nonneg N))
    simp only [show 2 ^ 2 - 0 - 2 = 2 by rfl, Uk1]
    have hl : (intFinSum (fs 0) N * intFinSum (fs 1) N) ^ 2 =
              (intFinSum (fs 0) N * intFinSum (fs 0) N) * (intFinSum (fs 1) N * intFinSum (fs 1) N) := by grind
    have hr : (N : Int) ^ 2 * (intFinSum (fs 0) N * intFinSum (fs 0) N) =
              (intFinSum (fs 0) N * intFinSum (fs 0) N) * ((N : Int) * (N : Int)) := by grind
    rw [hl, hr]
    exact Int.mul_le_mul_of_nonneg_left hf1_sq (int_sq_nonneg _)
  | r + 1, fs, hcop, hbd => by
    have helim := z_kAP_step_elim N (r + 1) hN fs (hbd (r + 2) ⟨by omega, by omega⟩)
    have hpow := int_pow_le_pow (int_sq_nonneg _) helim (2 ^ (r + 1))
    have hL : (T_kAP_Z N (r + 2) fs) ^ (2 ^ (r + 2)) =
              (T_kAP_Z N (r + 2) fs * T_kAP_Z N (r + 2) fs) ^ (2 ^ (r + 1)) := by
      have he : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_mul]
      congr 1
      grind
    rw [← hL, Int.mul_pow] at hpow
    have hjen := int_sum_pow2p_le N (r + 1)
      (fun h => T_kAP_Z N (r + 1) (fun j => derivZ N (fs j) ((r + 2 - j) * h)))
    have hih_pt : ∀ h, h < N →
        (T_kAP_Z N (r + 1) (fun j => derivZ N (fs j) ((r + 2 - j) * h))) ^ (2 ^ (r + 1)) <=
        ((N : Int) ^ (2 ^ (r + 2) - r - 2)) * Uk1 N r (derivZ N (fs 0) ((r + 2) * h)) := by
      intro h _
      apply z_kAP_uk_gvn_inductive N hN r (fun j => derivZ N (fs j) ((r + 2 - j) * h))
      · intro c hc
        exact hcop c ⟨hc.1, by omega⟩
      · intro j hj x hx
        unfold derivZ
        have h1 := hbd j ⟨hj.1, by omega⟩ x hx
        have h2 := hbd j ⟨hj.1, by omega⟩ ((x + (r + 2 - j) * h) % N) (Nat.mod_lt _ hN)
        have hre : (fs j x * fs j ((x + (r + 2 - j) * h) % N)) *
                   (fs j x * fs j ((x + (r + 2 - j) * h) % N)) =
                   (fs j x * fs j x) *
                   (fs j ((x + (r + 2 - j) * h) % N) * fs j ((x + (r + 2 - j) * h) % N)) := by grind
        rw [hre]
        have hmul := Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg (fs j x))
        omega
    have hih_sum := intFinSum_mono N hih_pt
    rw [intFinSum_mul_left] at hih_sum
    have hscale : intFinSum (fun h => Uk1 N r (derivZ N (fs 0) ((r + 2) * h))) N =
                  Uk1 N (r + 1) (fs 0) := by
      match hcop (r + 2) ⟨by omega, by omega⟩ with
      | ⟨inv, hinv⟩ =>
        change intFinSum (fun h => Uk1 N r (derivZ N (fs 0) ((r + 2) * h))) N =
               intFinSum (fun h => Uk1 N r (derivZ N (fs 0) h)) N
        rw [← intFinSum_mod_scale_eq N (r + 2) inv hN hinv (fun h => Uk1 N r (derivZ N (fs 0) h))]
        apply intFinSum_congr N
        intro h _
        exact (Uk1_mod_shift N hN r (fs 0) ((r + 2) * h)).symm
    rw [hscale] at hih_sum
    have hcomb1 := Int.le_trans hjen
      (Int.mul_le_mul_of_nonneg_left hih_sum (int_pow_nonneg (Int.natCast_nonneg N) _))
    have hcomb2 := Int.le_trans hpow
      (Int.mul_le_mul_of_nonneg_left hcomb1 (int_pow_nonneg (Int.natCast_nonneg N) _))
    have hexp_eq :
        (N : Int) ^ (2 ^ (r + 1)) *
          ((N : Int) ^ (2 ^ (r + 1) - 1) * ((N : Int) ^ (2 ^ (r + 2) - r - 2) * Uk1 N (r + 1) (fs 0))) =
        (N : Int) ^ (2 ^ (r + 3) - (r + 1) - 2) * Uk1 N (r + 1) (fs 0) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add, ← Int.pow_add]
      congr 2
      have hge1 : 1 <= 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
      have hge2 : r + 2 <= 2 ^ (r + 2) := by
        have hall : ∀ n, n + 2 <= 2 ^ (n + 2) := by
          intro n
          induction n with
          | zero => omega
          | succ q ih =>
            rw [Nat.pow_succ]
            omega
        exact hall r
      have hp3 : 2 ^ (r + 3) = 2 ^ (r + 2) + 2 ^ (r + 2) := by
        rw [Nat.pow_succ]
        omega
      have hp2 : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
        rw [Nat.pow_succ]
        omega
      omega
    rw [hexp_eq] at hcomb2
    exact hcomb2

/-! ### Part 3: Universal All-`r` Derivative Pigeonhole & Popular-Shift Extraction -/

/-- Universal all-`r` Gowers derivative pigeonhole on `Z/NZ`. -/
theorem z_uk1_exists_dense_deriv (N : Nat) (hN : 0 < N) (r : Nat) (f : Nat → Int) :
    ∃ h0, h0 < N ∧ Uk1 N (r + 1) f <= (N : Int) * Uk1 N r (derivZ N f h0) := by
  change ∃ h0, h0 < N ∧ intFinSum (fun h => Uk1 N r (derivZ N f h)) N <= (N : Int) * Uk1 N r (derivZ N f h0)
  have hmax : ∀ (g : Nat → Int) m, 0 < m → ∃ i, i < m ∧ intFinSum g m <= (m : Int) * g i := by
    intro g m
    induction m with
    | zero =>
      intro h
      omega
    | succ q ih =>
      intro _
      cases q with
      | zero => exact ⟨0, by omega, by simp [intFinSum]⟩
      | succ t =>
        match ih (by omega) with
        | ⟨i0, hi0, hle0⟩ =>
          by_cases hcmp : g i0 <= g (t + 1)
          · refine ⟨t + 1, by omega, ?_⟩
            change intFinSum g (t + 1) + g (t + 1) <= ((t + 1 + 1 : Nat) : Int) * g (t + 1)
            have h1 := Int.mul_le_mul_of_nonneg_left hcmp (Int.natCast_nonneg (t + 1))
            have hre : ((t + 1 + 1 : Nat) : Int) * g (t + 1) =
                       ((t + 1 : Nat) : Int) * g (t + 1) + g (t + 1) := by grind
            omega
          · refine ⟨i0, by omega, ?_⟩
            change intFinSum g (t + 1) + g (t + 1) <= ((t + 1 + 1 : Nat) : Int) * g i0
            have hre : ((t + 1 + 1 : Nat) : Int) * g i0 =
                       ((t + 1 : Nat) : Int) * g i0 + g i0 := by grind
            omega
  exact hmax (fun h => Uk1 N r (derivZ N f h)) N hN

theorem Uk1_bounded_le (N : Nat) (hN : 0 < N) :
    ∀ r (f : Nat → Int), (∀ x, x < N → f x * f x <= 1) → Uk1 N r f <= (N : Int) ^ (r + 2)
  | 0, f, hbd => by
    unfold Uk1
    have hcs := int_cs_1d_const f N
    have hL : intFinSum (fun x => f x * f x) N <= (N : Int) := by
      have hs := intFinSum_mono N hbd
      rw [intFinSum_const, Int.mul_one] at hs
      exact hs
    have h2 : (N : Int) ^ 2 = (N : Int) * (N : Int) := by grind
    rw [h2]
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hL (Int.natCast_nonneg N))
  | r + 1, f, hbd => by
    unfold Uk1
    have hpt : ∀ h, h < N → Uk1 N r (derivZ N f h) <= (N : Int) ^ (r + 2) := by
      intro h _
      apply Uk1_bounded_le N hN r (derivZ N f h)
      intro x hx
      unfold derivZ
      have h1 := hbd x hx
      have h2 := hbd ((x + h) % N) (Nat.mod_lt (x + h) hN)
      have hre : (f x * f ((x + h) % N)) * (f x * f ((x + h) % N)) =
                 (f x * f x) * (f ((x + h) % N) * f ((x + h) % N)) := by grind
      rw [hre]
      have hmul := Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg (f x))
      omega
    have hs := intFinSum_mono N hpt
    rw [intFinSum_const] at hs
    have hp : (N : Int) * (N : Int) ^ (r + 2) = (N : Int) ^ (r + 3) := by
      rw [Int.pow_succ (N : Int) (r + 2), Int.mul_comm]
    rw [hp] at hs
    exact hs

/-- Universal all-`r` Gowers (2001) reverse-Markov popular-shift extraction on `Z/NZ`:
    For every `r : Nat` and bounded `|f| <= 1`, letting
    `H_pop = {h < N : U^{r+2}(f) <= 2 * N * U^{r+1}(Δ_h f)}`:
      `U^{r+2}(f) <= 2 * N^(r + 2) * |H_pop|`. -/
theorem z_uk1_popular_shifts (N : Nat) (hN : 0 < N) (r : Nat) (f : Nat → Int)
    (hbd : ∀ x, x < N → f x * f x <= 1) :
    let Hpop : Nat → Bool := fun h => decide (Uk1 N (r + 1) f <= 2 * (N : Int) * Uk1 N r (derivZ N f h))
    Uk1 N (r + 1) f <= 2 * ((N : Int) ^ (r + 2)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N := by
  dsimp only
  let Hpop : Nat → Bool := fun h => decide (Uk1 N (r + 1) f <= 2 * (N : Int) * Uk1 N r (derivZ N f h))
  have hpt : ∀ h, h < N →
      2 * (N : Int) * Uk1 N r (derivZ N f h) <=
      2 * (N : Int) * ((N : Int) ^ (r + 2)) * (if Hpop h then (1 : Int) else 0) + Uk1 N (r + 1) f := by
    intro h _
    unfold Hpop
    by_cases hp : Uk1 N (r + 1) f <= 2 * (N : Int) * Uk1 N r (derivZ N f h)
    · simp only [hp, decide_true, ite_true, Int.mul_one]
      have hdb : ∀ x, x < N → derivZ N f h x * derivZ N f h x <= 1 := fun x hx => by
        unfold derivZ
        have h1 := hbd x hx
        have h2 := hbd ((x + h) % N) (Nat.mod_lt (x + h) hN)
        have hre : (f x * f ((x + h) % N)) * (f x * f ((x + h) % N)) =
                   (f x * f x) * (f ((x + h) % N) * f ((x + h) % N)) := by grind
        rw [hre]
        have hmul := Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg (f x))
        omega
      have hle := Uk1_bounded_le N hN r (derivZ N f h) hdb
      have hnn := Uk1_nonneg N (r + 1) f
      have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) <= 2 * (N : Int))
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_add]
      omega
  have hsum := intFinSum_mono N hpt
  rw [intFinSum_mul_left, intFinSum_add, intFinSum_mul_left, intFinSum_const] at hsum
  have hdef : intFinSum (fun h => Uk1 N r (derivZ N f h)) N = Uk1 N (r + 1) f := rfl
  rw [hdef] at hsum
  have hN_pos : (0 : Int) < (N : Int) := Int.natCast_pos.mpr hN
  have hre : (N : Int) * Uk1 N (r + 1) f <=
             (N : Int) * (2 * ((N : Int) ^ (r + 2)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N) := by
    grind
  by_cases hres : Uk1 N (r + 1) f <=
                  2 * ((N : Int) ^ (r + 2)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N
  · exact hres
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : 2 * ((N : Int) ^ (r + 2)) * intFinSum (fun h => if Hpop h then (1 : Int) else 0) N <
        Uk1 N (r + 1) f) hN_pos
    omega

/-! ### Part 4: Supplementary Non-Vacuity & Constant-1 Sharpness Checks -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by simp [natFact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

theorem dvd_natFact : ∀ n c, 1 <= c ∧ c <= n → ∃ q, natFact n = c * q
  | 0, _, hc => by omega
  | n + 1, c, hc => by
    by_cases heq : c = n + 1
    · refine ⟨natFact n, ?_⟩
      rw [heq]
      rfl
    · match dvd_natFact n c ⟨hc.1, by omega⟩ with
      | ⟨q, hq⟩ =>
        refine ⟨(n + 1) * q, ?_⟩
        simp only [natFact, hq]
        grind

/-- Non-vacuity of the factorial coprimality hypothesis in `z_kAP_uk_gvn_inductive`:
    for every `r : Nat`, `N = (r + 1)! + 1 > 0` admits a multiplicative inverse mod `N`
    for every `1 <= c <= r + 1`. -/
theorem nonvacuity_coprime_factorial (r : Nat) :
    ∃ N, 0 < N ∧ (∀ c, 1 <= c ∧ c <= r + 1 → ∃ inv, (c * inv) % N = 1) := by
  let F := natFact (r + 1)
  have hFpos : 0 < F := natFact_pos (r + 1)
  refine ⟨F + 1, by omega, ?_⟩
  intro c hc
  match dvd_natFact (r + 1) c hc with
  | ⟨q, hq⟩ =>
    have hq_le : q <= F := by
      have h1 : 1 * q <= c * q := Nat.mul_le_mul_right q hc.1
      omega
    refine ⟨F + 1 - q, ?_⟩
    have he : c * (F + 1 - q) = 1 + (c - 1) * (F + 1) := by
      have hi : ((c * (F + 1 - q) : Nat) : Int) = ((1 + (c - 1) * (F + 1) : Nat) : Int) := by
        have s1 : ((F + 1 - q : Nat) : Int) = (F : Int) + 1 - q := Int.natCast_sub (by omega)
        have s2 : ((c - 1 : Nat) : Int) = (c : Int) - 1 := Int.natCast_sub hc.1
        have hqi : (F : Int) = (c : Int) * (q : Int) := by exact_mod_cast hq
        push_cast
        rw [s1, s2, hqi]
        grind
      exact Int.ofNat.inj hi
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem apProd_const_one (N x d : Nat) : ∀ m, apProd N (fun _ _ => 1) x d m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [apProd, apProd_const_one N x d m, Int.mul_one]

theorem T_kAP_Z_const_one (N k : Nat) : T_kAP_Z N k (fun _ _ => 1) = (N : Int) * (N : Int) := by
  unfold T_kAP_Z
  have hi : ∀ x, x < N → intFinSum (fun d => apProd N (fun _ _ => 1) x d (k + 1)) N = (N : Int) := by
    intro x _
    rw [intFinSum_congr N (fun d _ => apProd_const_one N x d (k + 1)), intFinSum_const, Int.mul_one]
  rw [intFinSum_congr N hi, intFinSum_const]

theorem Uk1_const_one (N : Nat) : ∀ r, Uk1 N r (fun _ => 1) = (N : Int) ^ (r + 2)
  | 0 => by
    unfold Uk1
    rw [intFinSum_const, Int.mul_one]
    grind
  | r + 1 => by
    unfold Uk1
    have hcon : ∀ h, h < N → Uk1 N r (derivZ N (fun _ => 1) h) = (N : Int) ^ (r + 2) := by
      intro h _
      have heq : Uk1 N r (derivZ N (fun _ => 1) h) = Uk1 N r (fun _ => 1) := by
        apply Uk1_congr N r
        intro _ _
        simp [derivZ]
      rw [heq, Uk1_const_one N r]
    rw [intFinSum_congr N hcon, intFinSum_const, Int.mul_comm, ← Int.pow_succ]

/-- Constant-1 sharpness of `z_kAP_uk_gvn_inductive`:
    for every `N : Nat` and `r : Nat`, evaluating on `fs _ _ := 1` yields exact equality
    between the left-hand side and right-hand side of `z_kAP_uk_gvn_inductive`. -/
theorem z_kAP_uk_gvn_sharp_const_one (N r : Nat) :
    (T_kAP_Z N (r + 1) (fun _ _ => 1)) ^ (2 ^ (r + 1)) =
    ((N : Int) ^ (2 ^ (r + 2) - r - 2)) * Uk1 N r (fun _ => 1) := by
  rw [T_kAP_Z_const_one, Uk1_const_one, ← Int.pow_add]
  have hl : ((N : Int) * (N : Int)) ^ (2 ^ (r + 1)) = (N : Int) ^ (2 ^ (r + 2)) := by
    have h2 : (N : Int) * (N : Int) = (N : Int) ^ 2 := by grind
    rw [h2, ← Int.pow_mul]
    congr 1
    rw [Nat.pow_succ 2 (r + 1)]
    omega
  rw [hl]
  congr 1
  have hge : r + 2 <= 2 ^ (r + 2) := by
    have hall : ∀ n, n + 2 <= 2 ^ (n + 2) := by
      intro n
      induction n with
      | zero => omega
      | succ q ih =>
        rw [Nat.pow_succ]
        omega
    exact hall r
  omega

end Erdos142.ZGowers01InductiveBridge
