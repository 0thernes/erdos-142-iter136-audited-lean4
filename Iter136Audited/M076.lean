set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M076 — Strong Graph Product Supermultiplicativity, Odd-Cycle Strong-Square Independence Numbers, and Erdős #160 Coloring Bounds

- **Original atlas filename:** `M29_M31_Rainbow160_Shannon_Core.lean`
- **Namespace:** `Erdos142.M29M31RainbowShannon`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide (as do Erdős Problem #160 and the exact
Shannon capacities `Theta(C_{2m+1})` for all odd `2m + 1 >= 7`); nothing in this module
claims an asymptotic bound on `r_k(N)` or resolves any open conjecture.

**Raw-vs-audited distinction:** All 15 original theorem statements in the raw draft are
mathematically true and non-vacuous; every original definition and theorem signature is
preserved verbatim without weakening in standalone zero-import Lean 4.36.0 Core. The raw
draft failed Lean 4.36.0 compilation for syntactic and tactic reasons:
(1) `natFinSum_swap` simplified inside the inner lambda in the `0, k` case before
`rw [ihr]`;
(2) `natFinSum_base_split` looped `simp [natFinSum, ih]` at `m = 0` and chained `; rw`
on the same line after `by omega`;
(3) `strongProd_indep_product_is_indep` called `omega` on nonlinear products without
rewriting `em` and `ed`;
(4) `cycleAdj_diff_cases` chained `; rw` on the same line after `by omega` in four cases;
(5) `shannon_C4j1_square_optimal_indep` omitted introducing the goal's `let n := 4 * j + 1`
binder (shifting every subsequent `intro` variable) and contained an invalid tactic typo
`rcases_or : True := trivial`;
(6) `shannon_C4j1_square_card` similarly shadowed the goal's `let n := 4 * j + 1` binder;
(7) `erdos160_rainbow_k_residue_blocker` left `hk` unused; and
(8) `erdos160_color_class_pigeonhole_lb` chained `; simp [this]` on the same line after
`by omega`.

**Exact formal boundary & prose/completeness closures:**
1. **Part 1 (`M31`):** `strongProd_indep_product_is_indep` unconditionally proves
   strong-product independent-set supermultiplicativity `|I x J| = |I| * |J|` for any
   Boolean relations `adj1, adj2` (modeling the strong graph product `G ⊠ H` whenever
   `adj1, adj2` are reflexive and symmetric, verified for `cycleAdj` in `cycleAdj_refl`
   and `cycleAdj_symm`, with explicit non-vacuity and strict supermultiplicativity on
   `C_5 ⊠ C_5` in `nonvacuity_strongProd_indep_product` and
   `shannon_C5_strict_supermultiplicativity`).
2. **Part 2 (`M31`):** The raw draft constructed the independent sets `shannonC4j1Set j`
   in `C_{4j+1} ⊠ C_{4j+1}` (size `j * (4 * j + 1)`) and `c7SqWitness10` in `C_7 ⊠ C_7`
   (size `10`) and described both as "optimal" without proving matching upper bounds.
   This audited module closes that optimality gap unconditionally: `cycle_indep_card_ub`
   and `cycle_square_indep_card_ub` formalize the Rosenfeld/Hales consecutive-row bound
   `2 * |S| <= n * (n / 2)` for every `n >= 2`, yielding exact two-sided independence
   numbers `alpha(C_{4j+1} ⊠ C_{4j+1}) = j * (4 * j + 1)` for all `j >= 1`
   (`shannon_C4j1_square_exact_alpha`) and `alpha(C_7 ⊠ C_7) = 10`
   (`shannon_C7_square_exact_alpha`), while `c1_square_alpha_exceeds_j0` shows `j >= 1`
   is sharp (`alpha(C_1 ⊠ C_1) = 1 > 0`). These give lower bounds `Theta(C_n) >= sqrt(alpha(C_n ⊠ C_n))`
   only; `Theta(C_{2m+1})` for `2m + 1 >= 7` is not determined here.
3. **Part 3 (`M29`):** `erdos160_rainbow_k_residue_blocker` (strengthened to explicit
   non-rainbow `k`-AP blocking in `erdos160_rainbow_k_residue_no_rainbow_kAP`) shows that
   `x % (k - 1)` blocks rainbow `k`-APs for all `k >= 2`, and
   `erdos160_color_class_pigeonhole_lb` proves the abstract color-class counting bound
   `N <= C * R3` (paired with general sharpness witness
   `nonvacuity_erdos160_color_class_pigeonhole_lb`). Neither theorem formalizes the
   Erdős #160 4-AP `>= 3`-color predicate or proves `|c⁻¹(j)| <= r_3(N)`; indeed,
   `erdos160_N5_color_class_contains_3ap` verifies that on `{0..4}` a valid Erdős #160
   3-coloring can have a color class containing the non-extendable 3-AP `(0, 2, 4)`.
-/

namespace Erdos142.M29M31RainbowShannon

/-! ### Part 1: Finite Sums & Strong Graph Product Independent-Set Supermultiplicativity (`M31`) -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by
    simp only [natFinSum, natFinSum_zero k, Nat.add_zero]

theorem natFinSum_congr {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_mono {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_add (f g : Nat → Nat) : ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) : ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) : ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m = natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    exact (natFinSum_zero k).symm
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_split_add (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split_add f a b]
    omega

theorem natFinSum_mod_shift (n : Nat) (hn : 0 < n) (s : Nat) (g : Nat → Nat) :
    natFinSum (fun y => g ((y + s) % n)) n = natFinSum g n := by
  let r0 := s % n
  have hr0 : r0 < n := Nat.mod_lt s hn
  have hrew : ∀ y, y < n → g ((y + s) % n) = g ((y + r0) % n) := by
    intro y _
    congr 1
    dsimp only [r0]
    rw [Nat.add_mod y (s % n) n, Nat.mod_mod, ← Nat.add_mod]
  rw [natFinSum_congr n hrew]
  let a := n - r0
  have hna : n = a + r0 := by omega
  have hnr : n = r0 + a := by omega
  have hL : natFinSum (fun y => g ((y + r0) % n)) n =
            natFinSum (fun y => g ((y + r0) % n)) (a + r0) := by
    congr 1
  have hR : natFinSum g n = natFinSum g (r0 + a) := by
    congr 1
  rw [hL, natFinSum_split_add]
  have h1 : natFinSum (fun y => g ((y + r0) % n)) a = natFinSum (fun y => g (r0 + y)) a := by
    apply natFinSum_congr a
    intro y hy
    have hlt : y + r0 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have h2 : natFinSum (fun i => g ((a + i + r0) % n)) r0 = natFinSum g r0 := by
    apply natFinSum_congr r0
    intro i hi
    have he : a + i + r0 = i + n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr0)]
  rw [h1, h2, Nat.add_comm, hR, natFinSum_split_add]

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
    have _ := hb
    simp only [Nat.mul_zero, natFinSum]
    exact (natFinSum_zero b).symm
  | m + 1 => by
    have hsplit : natFinSum f (b * m + b) = natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) b := by
      rw [natFinSum_split_add f (b * m) b]
      congr 1
      apply natFinSum_congr b
      intro r _
      rw [Nat.add_comm]
    rw [Nat.mul_succ, hsplit, natFinSum_base_split b hb f m]
    rw [← natFinSum_add (fun r => natFinSum (fun q => f (r + b * q)) m) (fun r => f (r + b * m)) b]
    apply natFinSum_congr b
    intro r _
    simp [natFinSum]

/-- Reflexive adjacency relation on `{0 .. n-1}` (`adj u u = true`, symmetric). -/
def IsIndep (n : Nat) (adj : Nat → Nat → Bool) (I : Nat → Bool) : Prop :=
  ∀ u v, u < n → v < n → I u = true → I v = true → adj u v = true → u = v

def strongProdAdj (n1 : Nat) (adj1 adj2 : Nat → Nat → Bool) (u v : Nat) : Bool :=
  adj1 (u % n1) (v % n1) && adj2 (u / n1) (v / n1)

def prodSet (n1 : Nat) (I J : Nat → Bool) (u : Nat) : Bool := I (u % n1) && J (u / n1)

/-- **MAIN M31 THEOREM 1 (EXACT STRONG GRAPH PRODUCT SUPERMULTIPLICATIVITY: `α(G ⊠ H) >= α(G) * α(H)`)**: -/
theorem strongProd_indep_product_is_indep (n1 n2 : Nat) (hn1 : 0 < n1) (adj1 adj2 : Nat → Nat → Bool)
    (I J : Nat → Bool) (hI : IsIndep n1 adj1 I) (hJ : IsIndep n2 adj2 J) :
    IsIndep (n1 * n2) (strongProdAdj n1 adj1 adj2) (prodSet n1 I J) ∧
    natFinSum (fun u => if prodSet n1 I J u then 1 else 0) (n1 * n2) =
      natFinSum (fun x => if I x then 1 else 0) n1 * natFinSum (fun y => if J y then 1 else 0) n2 := by
  constructor
  · intro u v hu hv hPu hPv hadj
    have ⟨hIu, hJu⟩ := (Bool.and_eq_true _ _).mp hPu
    have ⟨hIv, hJv⟩ := (Bool.and_eq_true _ _).mp hPv
    have ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hadj
    have hdiv_lt : ∀ w, w < n1 * n2 → w / n1 < n2 := fun w hw => by
      rw [Nat.mul_comm] at hw
      exact (Nat.div_lt_iff_lt_mul hn1).mpr hw
    have em := hI (u % n1) (v % n1) (Nat.mod_lt u hn1) (Nat.mod_lt v hn1) hIu hIv ha1
    have ed := hJ (u / n1) (v / n1) (hdiv_lt u hu) (hdiv_lt v hv) hJu hJv ha2
    rw [← Nat.div_add_mod u n1, ← Nat.div_add_mod v n1, em, ed]
  · rw [natFinSum_base_split n1 hn1]
    have h1 : ∀ r, r < n1 →
        natFinSum (fun q => if prodSet n1 I J (r + n1 * q) then 1 else 0) n2 =
        (if I r then 1 else 0) * natFinSum (fun q => if J q then 1 else 0) n2 := by
      intro r hr
      have hc : ∀ q, q < n2 →
          (if prodSet n1 I J (r + n1 * q) then 1 else 0) =
          (if I r then 1 else 0) * (if J q then 1 else 0) := by
        intro q _
        unfold prodSet
        have hm : (r + n1 * q) % n1 = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + n1 * q) / n1 = q := by
          rw [Nat.add_mul_div_left _ _ hn1, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hm, hd]
        cases I r <;> cases J q <;> simp
      rw [natFinSum_congr n2 hc, natFinSum_mul_left]
    rw [natFinSum_congr n1 h1, natFinSum_mul_right]

/-! ### Part 2: Universal Optimal Odd-Cycle Strong-Square Independence Numbers (`M31`) -/

def cycleAdj (n u v : Nat) : Bool :=
  let d := if u <= v then v - u else u - v
  decide (d <= 1 ∨ d + 1 = n)

theorem cycleAdj_refl (n u : Nat) : cycleAdj n u u = true := by
  unfold cycleAdj
  simp

theorem cycleAdj_symm (n u v : Nat) : cycleAdj n u v = cycleAdj n v u := by
  unfold cycleAdj
  by_cases hle : u ≤ v
  · by_cases heq : u = v
    · subst heq; rfl
    · have hgt : ¬(v ≤ u) := by omega
      simp [hle, hgt]
  · have hle' : v ≤ u := by omega
    simp [hle, hle']

theorem cycleAdj_step_one (n : Nat) (hn : 0 < n) (u : Nat) (hu : u < n) :
    cycleAdj n u ((u + 1) % n) = true := by
  unfold cycleAdj
  by_cases hlt : u + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have hle : u ≤ u + 1 := by omega
    simp only [hle, ite_true]
    exact decide_eq_true (Or.inl (by omega))
  · have heq : u + 1 = n := by omega
    rw [heq, Nat.mod_self]
    by_cases hu0 : u = 0
    · subst hu0
      simp
    · have hnotle : ¬(u ≤ 0) := by omega
      simp only [hnotle, ite_false]
      exact decide_eq_true (Or.inr (by omega))

theorem cycleAdj_diff_cases (n u v : Nat) (hu : u < n) (hv : v < n) (h : cycleAdj n u v = true) :
    u = v ∨ (u + 1) % n = v ∨ (v + 1) % n = u := by
  unfold cycleAdj at h
  dsimp only at h
  have h1 := of_decide_eq_true h
  by_cases hle : u <= v
  · simp only [hle, ite_true] at h1
    cases h1 with
    | inl hd =>
      by_cases he : u = v
      · exact Or.inl he
      · right; left
        have hstep : u + 1 = v := by omega
        rw [hstep, Nat.mod_eq_of_lt hv]
    | inr hd =>
      right; right
      have hstep : v + 1 = u + n := by omega
      rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · simp only [hle, ite_false] at h1
    cases h1 with
    | inl hd =>
      right; right
      have hstep : v + 1 = u := by omega
      rw [hstep, Nat.mod_eq_of_lt hu]
    | inr hd =>
      right; left
      have hstep : u + 1 = v + n := by omega
      rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- Exact universal optimal independent set in `C_{4j+1} ⊠ C_{4j+1}` (`j >= 1`):
    `S_j = {(x, y) : (y + (n - (2*x) % n)) % n ∈ {0, 4, 8, ..., 4*(j-1)}}`. -/
def shannonC4j1Set (j u : Nat) : Bool :=
  let n := 4 * j + 1
  let x := u % n
  let y := u / n
  let r := (y + (n - (2 * x) % n)) % n
  decide (r % 4 = 0 ∧ r < 4 * j)

/-- **MAIN M31 THEOREM 2A (UNIVERSAL OPTIMAL INDEPENDENT SET IN `C_{4j+1} ⊠ C_{4j+1}` FOR EVERY `j >= 1`)**:
    Proves unconditionally that `shannonC4j1Set j` is independent in `C_{4j+1} ⊠ C_{4j+1}` for ALL `j >= 1`. -/
theorem shannon_C4j1_square_optimal_indep (j : Nat) (hj : 1 <= j) :
    let n := 4 * j + 1
    IsIndep (n * n) (strongProdAdj n (cycleAdj n) (cycleAdj n)) (shannonC4j1Set j) := by
  intro n u v hu hv hSu hSv hadj
  have _ : 5 ≤ n := by omega
  have hn : 0 < n := by omega
  let x1 := u % n
  let y1 := u / n
  let x2 := v % n
  let y2 := v / n
  have hx1 : x1 < n := Nat.mod_lt u hn
  have hx2 : x2 < n := Nat.mod_lt v hn
  have hy1 : y1 < n := by
    rw [Nat.mul_comm] at hu
    exact (Nat.div_lt_iff_lt_mul hn).mpr hu
  have hy2 : y2 < n := by
    rw [Nat.mul_comm] at hv
    exact (Nat.div_lt_iff_lt_mul hn).mpr hv
  have ⟨hax, hay⟩ := (Bool.and_eq_true _ _).mp hadj
  have hcx := cycleAdj_diff_cases n x1 x2 hx1 hx2 hax
  have hcy := cycleAdj_diff_cases n y1 y2 hy1 hy2 hay
  let r1 := (y1 + (n - (2 * x1) % n)) % n
  let r2 := (y2 + (n - (2 * x2) % n)) % n
  have ⟨hr1_m, hr1_lt⟩ : r1 % 4 = 0 ∧ r1 < 4 * j := of_decide_eq_true hSu
  have ⟨hr2_m, hr2_lt⟩ : r2 % 4 = 0 ∧ r2 < 4 * j := of_decide_eq_true hSv
  have hrec : ∀ x y, x < n → y < n → ((y + (n - (2 * x) % n)) % n + 2 * x) % n = y := by
    intro x y _ hy
    rw [Nat.add_mod ((y + _) % n), Nat.mod_mod, ← Nat.add_mod]
    have he : y + (n - (2 * x) % n) + 2 * x = y + ((2 * x) / n + 1) * n := by
      have hdm := Nat.div_add_mod (2 * x) n
      have hlt := Nat.mod_lt (2 * x) hn
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 * x) / n) n]
      omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have hrec1 : (r1 + 2 * x1) % n = y1 := hrec x1 y1 hx1 hy1
  have hrec2 : (r2 + 2 * x2) % n = y2 := hrec x2 y2 hx2 hy2
  have hadd1 : ∀ A y, A % n = y → (A + 1) % n = (y + 1) % n := by
    intro A y h
    rw [Nat.add_mod A 1 n, h, Nat.add_mod_mod]
  have hno_shift : ∀ s : Nat, 1 <= s → s <= 3 → (r1 + s) % n ≠ r2 ∧ (r2 + s) % n ≠ r1 := by
    intro s hs1 hs3
    have h1 : (r1 + s) % n ≠ r2 := by
      have hlt : r1 + s < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have h2 : (r2 + s) % n ≠ r1 := by
      have hlt : r2 + s < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    exact ⟨h1, h2⟩
  have hcancel : ∀ A B C, (A + C) % n = (B + C) % n → A % n = B % n := by
    intro A B C heq
    have hm : (A + C + (n - C % n)) % n = (B + C + (n - C % n)) % n := by
      rw [Nat.add_mod (A + C), heq, ← Nat.add_mod]
    have hc := Nat.mod_lt C hn
    have ea : A + C + (n - C % n) = A + (C / n + 1) * n := by
      have hdm := Nat.div_add_mod C n
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (C / n) n]
      omega
    have eb : B + C + (n - C % n) = B + (C / n + 1) * n := by
      have hdm := Nat.div_add_mod C n
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (C / n) n]
      omega
    rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm
    exact hm
  have hxy_eq : x1 = x2 ∧ y1 = y2 := by
    cases hcx with
    | inl ex =>
      cases hcy with
      | inl ey => exact ⟨ex, ey⟩
      | inr hcy' =>
        exfalso
        cases hcy' with
        | inl ey1 =>
          have h1 : (r1 + 1 + 2 * x1) % n = (r2 + 2 * x1) % n := by
            have ha : r1 + 1 + 2 * x1 = (r1 + 2 * x1) + 1 := by omega
            rw [ha, hadd1 _ _ hrec1, ey1, ex, ← hrec2]
          have h2 := hcancel (r1 + 1) r2 (2 * x1) h1
          rw [Nat.mod_eq_of_lt (by omega : r2 < n)] at h2
          exact (hno_shift 1 (by omega) (by omega)).1 h2
        | inr ey2 =>
          have h1 : (r2 + 1 + 2 * x1) % n = (r1 + 2 * x1) % n := by
            have ha : r2 + 1 + 2 * x1 = (r2 + 2 * x2) + 1 := by omega
            rw [ha, hadd1 _ _ hrec2, ey2, ← hrec1]
          have h2 := hcancel (r2 + 1) r1 (2 * x1) h1
          rw [Nat.mod_eq_of_lt (by omega : r1 < n)] at h2
          exact (hno_shift 1 (by omega) (by omega)).2 h2
    | inr hcx' =>
      exfalso
      cases hcx' with
      | inl ex1 =>
        have h2x : (r2 + 2 + 2 * x1) % n = y2 := by
          have ha : r2 + 2 + 2 * x1 = r2 + 2 * (x1 + 1) := by omega
          rw [ha, Nat.add_mod r2, Nat.mul_mod 2 (x1 + 1), ex1, Nat.mod_mul_mod, ← Nat.add_mod]
          exact hrec2
        cases hcy with
        | inl ey =>
          have h1 : (r2 + 2 + 2 * x1) % n = (r1 + 2 * x1) % n := by
            rw [h2x, ← ey, hrec1]
          have h2 := hcancel (r2 + 2) r1 (2 * x1) h1
          rw [Nat.mod_eq_of_lt (by omega : r1 < n)] at h2
          exact (hno_shift 2 (by omega) (by omega)).2 h2
        | inr hcy' =>
          cases hcy' with
          | inl ey1 =>
            have h1 : (r2 + 1 + 2 * x1) % n = (r1 + 2 * x1) % n := by
              have h3 : ((r2 + 1 + 2 * x1) + 1) % n = ((r1 + 2 * x1) + 1) % n := by
                have ea : (r2 + 1 + 2 * x1) + 1 = r2 + 2 + 2 * x1 := by omega
                rw [ea, h2x, hadd1 _ _ hrec1, ey1]
              exact hcancel _ _ 1 h3
            have h2 := hcancel (r2 + 1) r1 (2 * x1) h1
            rw [Nat.mod_eq_of_lt (by omega : r1 < n)] at h2
            exact (hno_shift 1 (by omega) (by omega)).2 h2
          | inr ey2 =>
            have h1 : (r2 + 3 + 2 * x1) % n = (r1 + 2 * x1) % n := by
              have ea : r2 + 3 + 2 * x1 = (r2 + 2 + 2 * x1) + 1 := by omega
              rw [ea, hadd1 _ _ h2x, ey2, hrec1]
            have h2 := hcancel (r2 + 3) r1 (2 * x1) h1
            rw [Nat.mod_eq_of_lt (by omega : r1 < n)] at h2
            exact (hno_shift 3 (by omega) (by omega)).2 h2
      | inr ex2 =>
        have h2x : (r1 + 2 + 2 * x2) % n = y1 := by
          have ha : r1 + 2 + 2 * x2 = r1 + 2 * (x2 + 1) := by omega
          rw [ha, Nat.add_mod r1, Nat.mul_mod 2 (x2 + 1), ex2, Nat.mod_mul_mod, ← Nat.add_mod]
          exact hrec1
        cases hcy with
        | inl ey =>
          have h1 : (r1 + 2 + 2 * x2) % n = (r2 + 2 * x2) % n := by
            rw [h2x, ey, hrec2]
          have h2 := hcancel (r1 + 2) r2 (2 * x2) h1
          rw [Nat.mod_eq_of_lt (by omega : r2 < n)] at h2
          exact (hno_shift 2 (by omega) (by omega)).1 h2
        | inr hcy' =>
          cases hcy' with
          | inl ey1 =>
            have h1 : (r1 + 3 + 2 * x2) % n = (r2 + 2 * x2) % n := by
              have ea : r1 + 3 + 2 * x2 = (r1 + 2 + 2 * x2) + 1 := by omega
              rw [ea, hadd1 _ _ h2x, ey1, hrec2]
            have h2 := hcancel (r1 + 3) r2 (2 * x2) h1
            rw [Nat.mod_eq_of_lt (by omega : r2 < n)] at h2
            exact (hno_shift 3 (by omega) (by omega)).1 h2
          | inr ey2 =>
            have h1 : (r1 + 1 + 2 * x2) % n = (r2 + 2 * x2) % n := by
              have h3 : ((r1 + 1 + 2 * x2) + 1) % n = ((r2 + 2 * x2) + 1) % n := by
                have ea : (r1 + 1 + 2 * x2) + 1 = r1 + 2 + 2 * x2 := by omega
                rw [ea, h2x, hadd1 _ _ hrec2, ey2]
              exact hcancel _ _ 1 h3
            have h2 := hcancel (r1 + 1) r2 (2 * x2) h1
            rw [Nat.mod_eq_of_lt (by omega : r2 < n)] at h2
            exact (hno_shift 1 (by omega) (by omega)).1 h2
  have hm : u % n = v % n := hxy_eq.1
  have hd : u / n = v / n := hxy_eq.2
  rw [← Nat.div_add_mod u n, ← Nat.div_add_mod v n, hm, hd]

/-- **MAIN M31 THEOREM 2B (EXACT OPTIMAL CARDINALITY `|S_j| = j * (4*j + 1)` FOR EVERY `j >= 1`)**: -/
theorem shannon_C4j1_square_card (j : Nat) :
    let n := 4 * j + 1
    natFinSum (fun u => if shannonC4j1Set j u then 1 else 0) (n * n) = j * n := by
  intro n
  have hn : 0 < n := by omega
  rw [natFinSum_base_split n hn]
  have hcol : ∀ x, x < n → natFinSum (fun y => if shannonC4j1Set j (x + n * y) then 1 else 0) n = j := by
    intro x hx
    let s := n - (2 * x) % n
    have hshift : natFinSum (fun y => if shannonC4j1Set j (x + n * y) then 1 else 0) n =
                  natFinSum (fun r => if decide (r % 4 = 0 ∧ r < 4 * j) then 1 else 0) n := by
      have hc : ∀ y, y < n →
          (if shannonC4j1Set j (x + n * y) then 1 else 0) =
          (if decide (((y + s) % n) % 4 = 0 ∧ (y + s) % n < 4 * j) then 1 else 0) := by
        intro y _
        unfold shannonC4j1Set
        dsimp only
        have hm : (x + n * y) % n = x := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
        have hd : (x + n * y) / n = y := by
          rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
        change (if decide (((x + n * y) / n + (n - 2 * ((x + n * y) % n) % n)) % n % 4 = 0 ∧
                           ((x + n * y) / n + (n - 2 * ((x + n * y) % n) % n)) % n < 4 * j) = true then 1 else 0) = _
        rw [hm, hd]
      rw [natFinSum_congr n hc]
      exact natFinSum_mod_shift n hn s (fun r => if decide (r % 4 = 0 ∧ r < 4 * j) then 1 else 0)
    rw [hshift]
    have hcnt : ∀ k, natFinSum (fun r => if decide (r % 4 = 0 ∧ r < 4 * k) then 1 else 0) (4 * k + 1) = k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ q ih =>
        have hstep : 4 * (q + 1) + 1 = (4 * q + 1) + 4 := by omega
        rw [hstep, natFinSum_split_add _ (4 * q + 1) 4]
        have hprev : natFinSum (fun r => if decide (r % 4 = 0 ∧ r < 4 * (q + 1)) then 1 else 0) (4 * q + 1) = q + 1 := by
          simp only [natFinSum]
          have hq4 : decide ((4 * q) % 4 = 0 ∧ 4 * q < 4 * (q + 1)) = true :=
            decide_eq_true ⟨Nat.mul_mod_right 4 q, by omega⟩
          have hq4_f : decide ((4 * q) % 4 = 0 ∧ 4 * q < 4 * q) = false :=
            decide_eq_false (fun h => Nat.lt_irrefl _ h.2)
          have hcon : natFinSum (fun r => if decide (r % 4 = 0 ∧ r < 4 * (q + 1)) then 1 else 0) (4 * q) =
                      natFinSum (fun r => if decide (r % 4 = 0 ∧ r < 4 * q) then 1 else 0) (4 * q) :=
            natFinSum_congr (4 * q) (fun r hr => by
              have hlt' : r < 4 * (q + 1) := by omega
              have hdec : decide (r % 4 = 0 ∧ r < 4 * (q + 1)) = decide (r % 4 = 0 ∧ r < 4 * q) := by
                cases hd : decide (r % 4 = 0 ∧ r < 4 * q) with
                | true => exact decide_eq_true ⟨(of_decide_eq_true hd).1, hlt'⟩
                | false => exact decide_eq_false (fun h => of_decide_eq_false hd ⟨h.1, hr⟩)
              rw [hdec])
          simp only [natFinSum, hq4_f, Bool.false_eq_true, ite_false, Nat.add_zero] at ih
          rw [hcon, ih, hq4]
          rfl
        have htail : natFinSum (fun i => if decide ((4 * q + 1 + i) % 4 = 0 ∧ 4 * q + 1 + i < 4 * (q + 1)) then 1 else 0) 4 = 0 := by
          have f0 : decide ((4 * q + 1 + 0) % 4 = 0 ∧ 4 * q + 1 + 0 < 4 * (q + 1)) = false :=
            decide_eq_false (fun h => by have := h.1; omega)
          have f1 : decide ((4 * q + 1 + 1) % 4 = 0 ∧ 4 * q + 1 + 1 < 4 * (q + 1)) = false :=
            decide_eq_false (fun h => by have := h.1; omega)
          have f2 : decide ((4 * q + 1 + 2) % 4 = 0 ∧ 4 * q + 1 + 2 < 4 * (q + 1)) = false :=
            decide_eq_false (fun h => by have := h.1; omega)
          have f3 : decide ((4 * q + 1 + 3) % 4 = 0 ∧ 4 * q + 1 + 3 < 4 * (q + 1)) = false :=
            decide_eq_false (fun h => by have := h.2; omega)
          simp only [natFinSum, f0, f1, f2, f3, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [hprev, htail, Nat.add_zero]
    exact hcnt j
  rw [natFinSum_congr n hcol, natFinSum_const, Nat.mul_comm]

/-- Universal cycle independence upper bound (`alpha(C_n) <= n / 2` for every `n >= 2`). -/
theorem cycle_indep_card_ub (n : Nat) (hn : 2 <= n) (I : Nat → Bool)
    (hI : IsIndep n (cycleAdj n) I) :
    2 * natFinSum (fun x => if I x then 1 else 0) n <= n := by
  have hn0 : 0 < n := by omega
  have hshift : natFinSum (fun x => if I ((x + 1) % n) then 1 else 0) n =
                natFinSum (fun x => if I x then 1 else 0) n :=
    natFinSum_mod_shift n hn0 1 (fun x => if I x then 1 else 0)
  have hpair : ∀ x, x < n →
      (if I x then 1 else 0) + (if I ((x + 1) % n) then 1 else 0) <= 1 := by
    intro x hx
    cases h1 : I x with
    | false =>
      cases I ((x + 1) % n) <;> simp
    | true =>
      cases h2 : I ((x + 1) % n) with
      | false => simp
      | true =>
        exfalso
        have hlt : (x + 1) % n < n := Nat.mod_lt (x + 1) hn0
        have hadj : cycleAdj n x ((x + 1) % n) = true := cycleAdj_step_one n hn0 x hx
        have heq : x = (x + 1) % n := hI x ((x + 1) % n) hx hlt h1 h2 hadj
        by_cases hx1 : x + 1 < n
        · rw [Nat.mod_eq_of_lt hx1] at heq
          omega
        · have hxlast : x + 1 = n := by omega
          rw [hxlast, Nat.mod_self] at heq
          omega
  have hsum := natFinSum_mono n hpair
  rw [natFinSum_add, hshift, natFinSum_const, Nat.mul_one] at hsum
  omega

/-- Universal Rosenfeld/Hales strong-square upper bound: for every `n >= 2`, every independent
    set `S` in `C_n ⊠ C_n` satisfies `2 * |S| <= n * (n / 2)` (hence `|S| <= (n * (n / 2)) / 2`). -/
theorem cycle_square_indep_card_ub (n : Nat) (hn : 2 <= n) (S : Nat → Bool)
    (hS : IsIndep (n * n) (strongProdAdj n (cycleAdj n) (cycleAdj n)) S) :
    2 * natFinSum (fun u => if S u then 1 else 0) (n * n) <= n * (n / 2) := by
  have hn0 : 0 < n := by omega
  let rowCard : Nat → Nat := fun y => natFinSum (fun x => if S (x + n * y) then 1 else 0) n
  have htotal : natFinSum (fun u => if S u then 1 else 0) (n * n) = natFinSum rowCard n := by
    rw [natFinSum_base_split n hn0]
    exact natFinSum_swap (fun x y => if S (x + n * y) then 1 else 0) n n
  have hrow_pair : ∀ y, y < n → rowCard y + rowCard ((y + 1) % n) <= n / 2 := by
    intro y hy
    let y' := (y + 1) % n
    have hy' : y' < n := Nat.mod_lt (y + 1) hn0
    have hyne : y ≠ y' := by
      intro heq
      dsimp only [y'] at heq
      by_cases hy1 : y + 1 < n
      · rw [Nat.mod_eq_of_lt hy1] at heq
        omega
      · have hylast : y + 1 = n := by omega
        rw [hylast, Nat.mod_self] at heq
        omega
    have hadjy : cycleAdj n y y' = true := cycleAdj_step_one n hn0 y hy
    have hlt_sq : ∀ x a, x < n → a < n → x + n * a < n * n := by
      intro x a hx ha
      have h1 : n * a + n <= n * n := by
        have hle : a + 1 <= n := by omega
        have hmul := Nat.mul_le_mul_left n hle
        rw [Nat.mul_add, Nat.mul_one] at hmul
        exact hmul
      omega
    have hmod_xy : ∀ x a, x < n → (x + n * a) % n = x := fun x a hx => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv_xy : ∀ x a, x < n → (x + n * a) / n = a := fun x a hx => by
      rw [Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hx, Nat.zero_add]
    let U : Nat → Bool := fun x => S (x + n * y) || S (x + n * y')
    have hU_indep : IsIndep n (cycleAdj n) U := by
      intro x1 x2 hx1 hx2 hU1 hU2 hadjx
      have hstep : ∀ a b, a < n → b < n →
          S (x1 + n * a) = true → S (x2 + n * b) = true → cycleAdj n a b = true → x1 = x2 := by
        intro a b ha hb hSa hSb hab
        have hprod : strongProdAdj n (cycleAdj n) (cycleAdj n) (x1 + n * a) (x2 + n * b) = true := by
          unfold strongProdAdj
          rw [hmod_xy x1 a hx1, hmod_xy x2 b hx2, hdiv_xy x1 a hx1, hdiv_xy x2 b hx2, hadjx, hab]
          rfl
        have heq := hS (x1 + n * a) (x2 + n * b) (hlt_sq x1 a hx1 ha) (hlt_sq x2 b hx2 hb) hSa hSb hprod
        have hmod := congrArg (fun w => w % n) heq
        rw [hmod_xy x1 a hx1, hmod_xy x2 b hx2] at hmod
        exact hmod
      cases (Bool.or_eq_true _ _).mp hU1 with
      | inl h1 =>
        cases (Bool.or_eq_true _ _).mp hU2 with
        | inl h2 => exact hstep y y hy hy h1 h2 (cycleAdj_refl n y)
        | inr h2 => exact hstep y y' hy hy' h1 h2 hadjy
      | inr h1 =>
        cases (Bool.or_eq_true _ _).mp hU2 with
        | inl h2 =>
          have hadjy' : cycleAdj n y' y = true := by rw [cycleAdj_symm]; exact hadjy
          exact hstep y' y hy' hy h1 h2 hadjy'
        | inr h2 => exact hstep y' y' hy' hy' h1 h2 (cycleAdj_refl n y')
    have hU_card : natFinSum (fun x => if U x then 1 else 0) n = rowCard y + rowCard y' := by
      have hpt : ∀ x, x < n →
          (if U x then 1 else 0) =
          (if S (x + n * y) then 1 else 0) + (if S (x + n * y') then 1 else 0) := by
        intro x hx
        dsimp only [U]
        by_cases h1 : S (x + n * y) = true
        · by_cases h2 : S (x + n * y') = true
          · exfalso
            have hprod : strongProdAdj n (cycleAdj n) (cycleAdj n) (x + n * y) (x + n * y') = true := by
              unfold strongProdAdj
              rw [hmod_xy x y hx, hmod_xy x y' hx, hdiv_xy x y hx, hdiv_xy x y' hx, cycleAdj_refl, hadjy]
              rfl
            have heq := hS (x + n * y) (x + n * y') (hlt_sq x y hx hy) (hlt_sq x y' hx hy') h1 h2 hprod
            have hdiv := congrArg (fun w => w / n) heq
            rw [hdiv_xy x y hx, hdiv_xy x y' hx] at hdiv
            exact hyne hdiv
          · simp [h1, h2]
        · by_cases h2 : S (x + n * y') = true
          · simp [h1, h2]
          · simp [h1, h2]
      rw [natFinSum_congr n hpt, natFinSum_add]
    have hub := cycle_indep_card_ub n hn U hU_indep
    rw [hU_card] at hub
    dsimp only [y'] at hub
    omega
  have hshift : natFinSum (fun y => rowCard ((y + 1) % n)) n = natFinSum rowCard n :=
    natFinSum_mod_shift n hn0 1 rowCard
  have hsum := natFinSum_mono n hrow_pair
  rw [natFinSum_add, hshift, natFinSum_const, ← htotal] at hsum
  omega

/-- Exact matching upper bound for `C_{4j+1} ⊠ C_{4j+1}` (`j >= 1`): `|S| <= j * (4*j + 1)`. -/
theorem shannon_C4j1_square_ub (j : Nat) (hj : 1 <= j) (S : Nat → Bool) :
    let n := 4 * j + 1
    IsIndep (n * n) (strongProdAdj n (cycleAdj n) (cycleAdj n)) S →
    natFinSum (fun u => if S u then 1 else 0) (n * n) <= j * n := by
  intro n hS
  have hub := cycle_square_indep_card_ub n (by omega) S hS
  have hdiv : n / 2 = 2 * j := by omega
  rw [hdiv] at hub
  have hmul : n * (2 * j) = 2 * (j * n) := by
    rw [Nat.mul_comm n (2 * j), Nat.mul_assoc, Nat.mul_comm j n]
  rw [hmul] at hub
  omega

/-- Exact two-sided optimality theorem: `α(C_{4j+1} ⊠ C_{4j+1}) = j * (4*j + 1)` for every `j >= 1`. -/
theorem shannon_C4j1_square_exact_alpha (j : Nat) (hj : 1 <= j) :
    let n := 4 * j + 1
    (IsIndep (n * n) (strongProdAdj n (cycleAdj n) (cycleAdj n)) (shannonC4j1Set j) ∧
     natFinSum (fun u => if shannonC4j1Set j u then 1 else 0) (n * n) = j * n) ∧
    (∀ S : Nat → Bool, IsIndep (n * n) (strongProdAdj n (cycleAdj n) (cycleAdj n)) S →
     natFinSum (fun u => if S u then 1 else 0) (n * n) <= j * n) := by
  intro n
  exact ⟨⟨shannon_C4j1_square_optimal_indep j hj, shannon_C4j1_square_card j⟩,
         fun S hS => shannon_C4j1_square_ub j hj S hS⟩

/-- Boundary sharpness at `j = 0` (`n = 1`): `C_1 ⊠ C_1` has an independent set of size `1 > 0 = 0 * 1`,
    confirming that `j >= 1` is required for optimality of `shannonC4j1Set j`. -/
theorem c1_square_alpha_exceeds_j0 :
    let S : Nat → Bool := fun u => decide (u = 0)
    IsIndep (1 * 1) (strongProdAdj 1 (cycleAdj 1) (cycleAdj 1)) S ∧
    natFinSum (fun u => if S u then 1 else 0) (1 * 1) = 1 ∧
    natFinSum (fun u => if shannonC4j1Set 0 u then 1 else 0) (1 * 1) = 0 := by
  refine ⟨?_, by decide, shannon_C4j1_square_card 0⟩
  intro u v hu hv _ _ _
  omega

/-- Non-vacuity witness for `strongProd_indep_product_is_indep`: two size-2 independent sets
    in `C_5` yield an explicit size-4 independent set in `C_5 ⊠ C_5`. -/
theorem nonvacuity_strongProd_indep_product :
    let I : Nat → Bool := fun x => decide (x = 0 ∨ x = 2)
    IsIndep 5 (cycleAdj 5) I ∧
    IsIndep (5 * 5) (strongProdAdj 5 (cycleAdj 5) (cycleAdj 5)) (prodSet 5 I I) ∧
    natFinSum (fun u => if prodSet 5 I I u then 1 else 0) (5 * 5) = 4 := by
  intro I
  have hI : IsIndep 5 (cycleAdj 5) I := by
    have hfin : ∀ u v : Fin 5, I u.val = true → I v.val = true → cycleAdj 5 u.val v.val = true → u.val = v.val := by
      decide
    intro u v hu hv hIu hIv hadj
    exact hfin ⟨u, hu⟩ ⟨v, hv⟩ hIu hIv hadj
  have hprod := strongProd_indep_product_is_indep 5 5 (by omega) (cycleAdj 5) (cycleAdj 5) I I hI hI
  have hcard : natFinSum (fun x => if I x then 1 else 0) 5 = 2 := by decide
  rw [hcard] at hprod
  exact ⟨hI, hprod.1, hprod.2⟩

/-- Strict supermultiplicativity witness on `C_5 ⊠ C_5`: every product of independent sets
    `I, J` in `C_5` has cardinality `<= 4`, whereas `shannonC4j1Set 1` achieves `5 > 4`. -/
theorem shannon_C5_strict_supermultiplicativity :
    (∀ I J : Nat → Bool, IsIndep 5 (cycleAdj 5) I → IsIndep 5 (cycleAdj 5) J →
      natFinSum (fun u => if prodSet 5 I J u then 1 else 0) (5 * 5) <= 4) ∧
    (IsIndep (5 * 5) (strongProdAdj 5 (cycleAdj 5) (cycleAdj 5)) (shannonC4j1Set 1) ∧
      natFinSum (fun u => if shannonC4j1Set 1 u then 1 else 0) (5 * 5) = 5) := by
  constructor
  · intro I J hI hJ
    have hprod := (strongProd_indep_product_is_indep 5 5 (by omega) (cycleAdj 5) (cycleAdj 5) I J hI hJ).2
    have hI2 : natFinSum (fun x => if I x then 1 else 0) 5 <= 2 := by
      have h := cycle_indep_card_ub 5 (by omega) I hI
      omega
    have hJ2 : natFinSum (fun y => if J y then 1 else 0) 5 <= 2 := by
      have h := cycle_indep_card_ub 5 (by omega) J hJ
      omega
    rw [hprod]
    exact Nat.mul_le_mul hI2 hJ2
  · exact ⟨shannon_C4j1_square_optimal_indep 1 (by omega), shannon_C4j1_square_card 1⟩

/-- Optimal `10`-point independent set in `C_7 ⊠ C_7` (`Θ(C_7) >= √10`, pure kernel `decide`). -/
def c7SqWitness10 (u : Nat) : Bool :=
  u == 0 || u == 14 || u == 29 || u == 2 || u == 16 || u == 31 || u == 11 || u == 46 || u == 26 || u == 41

theorem shannon_C7_square_10_indep :
    natFinSum (fun u => if c7SqWitness10 u then 1 else 0) 49 = 10 ∧
    (∀ u v : Fin 49, c7SqWitness10 u.val = true → c7SqWitness10 v.val = true →
      strongProdAdj 7 (cycleAdj 7) (cycleAdj 7) u.val v.val = true → u.val = v.val) := by
  constructor <;> decide

theorem shannon_C7_square_isIndep :
    IsIndep 49 (strongProdAdj 7 (cycleAdj 7) (cycleAdj 7)) c7SqWitness10 := by
  intro u v hu hv hSu hSv hadj
  exact shannon_C7_square_10_indep.2 ⟨u, hu⟩ ⟨v, hv⟩ hSu hSv hadj

/-- Matching universal upper bound for `C_7 ⊠ C_7`: every independent set has cardinality `<= 10`. -/
theorem shannon_C7_square_ub (S : Nat → Bool)
    (hS : IsIndep 49 (strongProdAdj 7 (cycleAdj 7) (cycleAdj 7)) S) :
    natFinSum (fun u => if S u then 1 else 0) 49 <= 10 := by
  have hub := cycle_square_indep_card_ub 7 (by omega) S hS
  change 2 * natFinSum (fun u => if S u then 1 else 0) 49 <= 7 * (7 / 2) at hub
  omega

/-- Exact two-sided optimality theorem: `α(C_7 ⊠ C_7) = 10`. -/
theorem shannon_C7_square_exact_alpha :
    (IsIndep 49 (strongProdAdj 7 (cycleAdj 7) (cycleAdj 7)) c7SqWitness10 ∧
     natFinSum (fun u => if c7SqWitness10 u then 1 else 0) 49 = 10) ∧
    (∀ S : Nat → Bool, IsIndep 49 (strongProdAdj 7 (cycleAdj 7) (cycleAdj 7)) S →
     natFinSum (fun u => if S u then 1 else 0) 49 <= 10) :=
  ⟨⟨shannon_C7_square_isIndep, shannon_C7_square_10_indep.1⟩, shannon_C7_square_ub⟩

/-! ### Part 3: Rainbow-`k`-AP Residue Blocking & Abstract Color-Class Lower-Bound Core (`M29`) -/

/-- **MAIN M29 THEOREM 4A (EXACT RESIDUE-CLASS RAINBOW-`k`-AP BLOCKER)**:
    The `(k - 1)`-coloring `c(x) = x % (k - 1)` (`k >= 2`) assigns equal colors to the
    first and last terms `x` and `x + (k - 1) * d` of every `k`-AP, hence blocks all rainbow `k`-APs. -/
theorem erdos160_rainbow_k_residue_blocker (k : Nat) (hk : 2 <= k) (x d : Nat) :
    x % (k - 1) = (x + (k - 1) * d) % (k - 1) := by
  have _ : 0 < k - 1 := by omega
  rw [Nat.add_mul_mod_self_left]

/-- Explicit rainbow-`k`-AP blocking formulation: for every `k >= 2`, `c(x) = x % (k - 1)`
    takes values strictly below `k - 1` and every `k`-AP `{x + i * d : i < k}` has two
    distinct indices `i < j < k` with the same color. -/
theorem erdos160_rainbow_k_residue_no_rainbow_kAP (k : Nat) (hk : 2 <= k) :
    (∀ x : Nat, x % (k - 1) < k - 1) ∧
    (∀ x d : Nat, ∃ i j : Nat, i < j ∧ j < k ∧ (x + i * d) % (k - 1) = (x + j * d) % (k - 1)) := by
  constructor
  · intro x
    exact Nat.mod_lt x (by omega)
  · intro x d
    refine ⟨0, k - 1, by omega, by omega, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    exact erdos160_rainbow_k_residue_blocker k hk x d

/-- **MAIN M29 THEOREM 4B (EXACT ABSTRACT COLOR-CLASS PACKING LOWER BOUND)**:
    If a `C`-coloring `col : {0..N-1} → {0..C-1}` has EVERY color class `j < C` of size `<= R3`,
    then `N <= C * R3`. -/
theorem erdos160_color_class_pigeonhole_lb (N C R3 : Nat) (col : Nat → Nat)
    (hvalid : ∀ x, x < N → col x < C)
    (hclass : ∀ j, j < C → natFinSum (fun x => if col x = j then 1 else 0) N <= R3) :
    N <= C * R3 := by
  have hpart : natFinSum (fun j => natFinSum (fun x => if col x = j then 1 else 0) N) C = N := by
    rw [natFinSum_swap]
    have hx : ∀ x, x < N → natFinSum (fun j => if col x = j then 1 else 0) C = 1 := by
      intro x hx
      have hlt : col x < C := hvalid x hx
      have hcon : natFinSum (fun j => if col x = j then 1 else 0) C =
                  natFinSum (fun j => if j = col x then 1 else 0) C :=
        natFinSum_congr C (fun j _ => by
          by_cases h : col x = j
          · subst h; simp
          · have h' : j ≠ col x := fun he => h he.symm
            simp [h, h'])
      rw [hcon]
      exact natFinSum_indicator (fun _ => 1) (col x) C hlt
    rw [natFinSum_congr N hx, natFinSum_const, Nat.mul_one]
  have hub := natFinSum_mono C hclass
  rw [natFinSum_const, hpart] at hub
  exact hub

/-- General non-vacuity and tightness witness for `erdos160_color_class_pigeonhole_lb`:
    for every `C >= 1` and `R3 >= 1`, `col(x) = x % C` on `{0 .. C*R3 - 1}` satisfies
    both hypotheses with exact equality `|col⁻¹(j)| = R3` and `N = C * R3`. -/
theorem nonvacuity_erdos160_color_class_pigeonhole_lb (C R3 : Nat) (hC : 1 <= C) (hR : 1 <= R3) :
    let N := C * R3
    let col := fun x => x % C
    (∀ x, x < N → col x < C) ∧
    (∀ j, j < C → natFinSum (fun x => if col x = j then 1 else 0) N = R3) ∧
    (∀ j, j < C → natFinSum (fun x => if col x = j then 1 else 0) N <= R3) := by
  intro N col
  have _ := hR
  have hC0 : 0 < C := by omega
  have hval : ∀ x, x < N → col x < C := fun x _ => Nat.mod_lt x hC0
  have heq : ∀ j, j < C → natFinSum (fun x => if col x = j then 1 else 0) N = R3 := by
    intro j hj
    dsimp only [N, col]
    rw [natFinSum_base_split C hC0]
    have hinner : ∀ r, r < C →
        natFinSum (fun q => if (r + C * q) % C = j then 1 else 0) R3 =
        if r = j then R3 else 0 := by
      intro r hr
      have hcon : ∀ q, q < R3 → (if (r + C * q) % C = j then 1 else 0) = if r = j then 1 else 0 := by
        intro q _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [natFinSum_congr R3 hcon, natFinSum_const]
      by_cases hrj : r = j
      · simp [hrj]
      · simp [hrj]
    rw [natFinSum_congr C hinner]
    exact natFinSum_indicator (fun _ => R3) j C hj
  exact ⟨hval, heq, fun j hj => Nat.le_of_eq (heq j hj)⟩

/-- Boundary clarification for the raw Part 3 prose parenthetical: on `{0..4}` (`N = 5`),
    the 3-coloring `(0, 1, 0, 2, 0)` gives every nontrivial 4-AP (`(0,1,2,3)` and `(1,2,3,4)`)
    at least 3 distinct colors (a valid Erdős #160 coloring), yet color class `0 = {0, 2, 4}`
    contains the non-extendable 3-AP `(0, 2, 4)`. -/
def erdos160N5Col (x : Nat) : Nat :=
  if x = 1 then 1 else if x = 3 then 2 else 0

theorem erdos160_N5_color_class_contains_3ap :
    (∀ x : Fin 5, erdos160N5Col x.val < 3) ∧
    (∀ a d : Fin 5, 0 < d.val → a.val + 3 * d.val < 5 →
      (erdos160N5Col a.val ≠ erdos160N5Col (a.val + d.val) ∧
       erdos160N5Col a.val ≠ erdos160N5Col (a.val + 2 * d.val) ∧
       erdos160N5Col (a.val + d.val) ≠ erdos160N5Col (a.val + 2 * d.val)) ∨
      (erdos160N5Col a.val ≠ erdos160N5Col (a.val + d.val) ∧
       erdos160N5Col a.val ≠ erdos160N5Col (a.val + 3 * d.val) ∧
       erdos160N5Col (a.val + d.val) ≠ erdos160N5Col (a.val + 3 * d.val)) ∨
      (erdos160N5Col a.val ≠ erdos160N5Col (a.val + 2 * d.val) ∧
       erdos160N5Col a.val ≠ erdos160N5Col (a.val + 3 * d.val) ∧
       erdos160N5Col (a.val + 2 * d.val) ≠ erdos160N5Col (a.val + 3 * d.val)) ∨
      (erdos160N5Col (a.val + d.val) ≠ erdos160N5Col (a.val + 2 * d.val) ∧
       erdos160N5Col (a.val + d.val) ≠ erdos160N5Col (a.val + 3 * d.val) ∧
       erdos160N5Col (a.val + 2 * d.val) ≠ erdos160N5Col (a.val + 3 * d.val))) ∧
    (erdos160N5Col 0 = 0 ∧ erdos160N5Col 2 = 0 ∧ erdos160N5Col 4 = 0) := by
  decide

end Erdos142.M29M31RainbowShannon
