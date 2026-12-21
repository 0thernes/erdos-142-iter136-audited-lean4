set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M082 — Erdős #160 Cyclic-Window Packing Lower Bound & Sharp Finite Witnesses

- **Original atlas filename:** `M29_Erdos160_CyclicWindow_Sharp.lean`
- **Namespace:** `Erdos142.M29Erdos160CyclicWindow`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `REVISED_DEFECT_REFUTED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (and Erdős Problem #160) remain **OPEN** worldwide; nothing in this
module claims an asymptotic formula for `r_k(N)` or `h(N)` or resolves either open conjecture.

**Raw-vs-audited distinction & defects found:**
The unedited draft extract failed Lean 4.36.0 Core compilation with both tactic/elaboration
errors (`natFinSum_swap`, `natFinSum_indicator`, `cyclicWindow_hit_count`, single-line `;`
tactic chaining) and a **mathematically FALSE `decide` theorem** in Part 3. Forensic audit
established:

1. **All 12 original theorems in Parts 1–2 (`natFinSum_*`, `inCyclicWindow_iff`,
   `cyclicWindow_hit_count`, `erdos160_pair_union_4ap_free_of_3color`,
   `erdos160_generalized_cyclic_window_lb`, `erdos160_3color_4ap_sharp_factor2_lb`) are
   mathematically TRUE** and are preserved verbatim without weakening.
2. **Defect 1 (Mathematically FALSE witness & theorem in original Part 3):**
   The raw definition `erdos160Col9` (`[0, 0, 1, 1, 2, 0, 2, 1, 2]` on `{0..8}`) does **NOT**
   satisfy `HasNo2Color4AP 9 erdos160Col9`; raw Lean 4.36.0 `decide` proved its finite check
   false. Specifically, `erdos160Col9` contains three distinct bichromatic (`≤ 2`-color) 4-APs
   in `{0..8}`:
   - `(x = 0, d = 1)`: `{0, 1, 2, 3} ↦ (0, 0, 1, 1) ⊆ {0, 1}`;
   - `(x = 1, d = 2)`: `{1, 3, 5, 7} ↦ (0, 1, 0, 1) ⊆ {0, 1}`;
   - `(x = 2, d = 2)`: `{2, 4, 6, 8} ↦ (1, 2, 2, 2) ⊆ {1, 2}`.
   All three counterexamples and the negation of the original statement are formally proved in
   `defect_erdos160Col9_2color_4ap_0_1`, `defect_erdos160Col9_2color_4ap_1_2`,
   `defect_erdos160Col9_2color_4ap_2_2`, and
   `defect_erdos160_tight_N9_C3_witness_original_refuted`.
3. **Defect 2 (Mathematically FALSE tightness / `r_4(9) = 6` claim in raw Part 3 prose):**
   The raw Part 3 commentary claimed `N = 9, C = 3` is tight against `2 * 9 = 3 * r_4(9) = 18`,
   implicitly claiming `r_4(9) = 6`. In fact `r_4(9) = 7` (achieved by `{0, 1, 2, 4, 5, 7, 8}`
   and upper-bounded by `7` via the two disjoint 4-APs `{0, 1, 2, 3}` and `{4, 5, 6, 7}`), so
   `2 * 9 = 18 < 21 = 3 * r_4(9)`. Formally refuted in `defect_r4_9_eq_6_refuted` and pinned
   down in `r4_9_le_7`.
4. **Honestly corrected witnesses, genuine tightness at `N = 12`, non-vacuity, and `h(14) = 4`:**
   - `erdos160Col9Corrected` (`x ↦ x % 3`) repairs the `N = 9, C = 3` witness (`h(9) = 3`,
     since every 4-AP in `{0..8}` has step `d ∈ {1, 2}`).
   - `erdos160Col12` (`[0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2]`) together with the machine-checked
     exact bound `r_4(12) = 8` (`witness4APFree12_valid`, `r4_12_le_8`) establishes genuine
     equality `2 * 12 = 24 = 3 * r_4(12)` (`erdos160_N12_C3_exact_tightness`) and provides an
     explicit non-vacuity witness (`nonvacuity_erdos160_cyclic_window_and_factor2_lb`) for both
     main lower-bound theorems.
   - Machine-checking `r_4(14) = 9` (`witness4APFree14_valid`, `r4_14_le_9`) allows a direct
     application of `erdos160_3color_4ap_sharp_factor2_lb` to prove `h(14) ≥ 4`
     (`erdos160_N14_no_3coloring`, since `2 * 14 = 28 > 27 = 3 * 9`), matched by an explicit
     4-coloring (`erdos160_N14_C4_witness`) giving exact `h(14) = 4`.

**Exact formal boundary:** Everything stated here—finite-sum algebra, exact cyclic-window
double counting, the pair-union characterization of Erdős #160, the general `(r - 1) * N ≤ C * R_k`
and factor-2 `2 * N ≤ C * R_4` packing bounds, all defect refutations, and exact finite values
`r_4(9) = 7`, `r_4(12) = 8`, `r_4(14) = 9`, `h(9) = h(12) = 3`, `h(14) = 4`—is machine-checked
in standalone zero-Mathlib Lean 4.36.0 Core. No asymptotic bounds on `r_k(N)` or `h(N)` are
claimed.
-/

namespace Erdos142.M29Erdos160CyclicWindow

/-! ### Part 1: Finite Sums & Exact Cyclic-Window Counting Identity -/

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

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k,
        natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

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

def IsKAPFreeInt (N k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + (k - 1) * d < N → (∀ i, i < k → A (x + i * d) = true) → False

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

/-- Cyclic window of `w` consecutive colors starting at `j` mod `C`: `{(j + t) % C : t < w}`. -/
def inCyclicWindow (C w j c : Nat) : Bool :=
  (List.range w).any (fun t => decide ((j + t) % C = c))

theorem inCyclicWindow_iff (C w j c : Nat) :
    inCyclicWindow C w j c = true ↔ ∃ t, t < w ∧ (j + t) % C = c := by
  unfold inCyclicWindow
  simp [List.any_eq_true, List.mem_range]

/-- Exact Cyclic-Window Double-Counting Lemma:
    for ANY `c < C` and `w <= C`, `c` belongs to **EXACTLY `w`** of the `C` cyclic windows
    `j = 0 .. C - 1`. -/
theorem cyclicWindow_hit_count (C w c : Nat) (hC : 0 < C) (hw : w <= C) (hc : c < C) :
    natFinSum (fun j => if inCyclicWindow C w j c then 1 else 0) C = w := by
  have hpt : ∀ j, j < C →
      (if inCyclicWindow C w j c then 1 else 0) =
      natFinSum (fun t => if j = (c + (C - t)) % C then 1 else 0) w := by
    intro j hj
    have huniq : ∀ t1 t2, t1 < w → t2 < w → (j + t1) % C = c → (j + t2) % C = c → t1 = t2 := by
      intro t1 t2 ht1 ht2 e1 e2
      have hsub : ∀ a b, a < C → b < C → (j + a) % C = (j + b) % C → a = b := by
        intro a b ha hb heq
        have h1 : (j + a + (C - j)) % C = (j + b + (C - j)) % C := by
          rw [Nat.add_mod (j + a), heq, ← Nat.add_mod]
        have ea : j + a + (C - j) = a + C := by omega
        have eb : j + b + (C - j) = b + C := by omega
        rw [ea, eb, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
        exact h1
      exact hsub t1 t2 (by omega) (by omega) (by rw [e1, e2])
    have heqv : ∀ t, t < w → ((j + t) % C = c ↔ j = (c + (C - t)) % C) := by
      intro t ht
      constructor
      · intro heq
        have h1 : (j + t + (C - t)) % C = (c + (C - t)) % C := by
          calc (j + t + (C - t)) % C
              = ((j + t) % C + (C - t) % C) % C := Nat.add_mod (j + t) (C - t) C
            _ = (c + (C - t) % C) % C := by rw [heq]
            _ = (c % C + (C - t) % C) % C := by rw [Nat.mod_eq_of_lt hc]
            _ = (c + (C - t)) % C := (Nat.add_mod c (C - t) C).symm
        have ea : j + t + (C - t) = j + C := by omega
        rw [ea, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h1
        exact h1
      · intro heq
        subst heq
        rw [Nat.add_mod ((c + (C - t)) % C), Nat.mod_mod, ← Nat.add_mod]
        have ea : c + (C - t) + t = c + C := by omega
        rw [ea, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    by_cases hwin : inCyclicWindow C w j c = true
    · simp only [hwin, ite_true]
      match (inCyclicWindow_iff C w j c).mp hwin with
      | ⟨t0, ht0, he0⟩ =>
        have hcon : ∀ t, t < w → (if j = (c + (C - t)) % C then 1 else 0) =
            if t = t0 then 1 else 0 := by
          intro t ht
          by_cases he : t = t0
          · subst he
            simp [(heqv t ht).mp he0]
          · have hne : j ≠ (c + (C - t)) % C :=
              fun h => he (huniq t t0 ht ht0 ((heqv t ht).mpr h) he0)
            simp [he, hne]
        rw [natFinSum_congr w hcon, natFinSum_indicator (fun _ => 1) t0 w ht0]
    · have hfalse : inCyclicWindow C w j c = false := by
        cases hc' : inCyclicWindow C w j c
        · rfl
        · exact absurd hc' hwin
      simp only [hfalse, Bool.false_eq_true, ite_false]
      have hz : ∀ t, t < w → (if j = (c + (C - t)) % C then 1 else 0) = 0 := by
        intro t ht
        have hne : j ≠ (c + (C - t)) % C := fun h =>
          hwin ((inCyclicWindow_iff C w j c).mpr ⟨t, ht, (heqv t ht).mpr h⟩)
        simp [hne]
      rw [natFinSum_congr w hz, natFinSum_zero]
  rw [natFinSum_congr C hpt, natFinSum_swap]
  have ht_eq : ∀ t, t < w → natFinSum (fun j => if j = (c + (C - t)) % C then 1 else 0) C = 1 :=
    fun t _ => natFinSum_indicator (fun _ => 1) ((c + (C - t)) % C) C (Nat.mod_lt _ hC)
  rw [natFinSum_congr w ht_eq, natFinSum_const, Nat.mul_one]

/-! ### Part 2: Exact Bichromatic-4-AP Characterization & Factor-`(r-1)` Generalized Erdős #160 Lower Bound -/

/-- Erdős #160 `3`-color-per-4-AP condition: NO 4-AP uses `<= 2` colors. -/
def HasNo2Color4AP (N : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, 0 < d → x + 3 * d < N →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col (x + i * d) = c1 ∨ col (x + i * d) = c2)

/-- **MAIN M29 THEOREM 1 (EXACT BICHROMATIC-4-AP CHARACTERIZATION OF ERDŐS #160)**:
    A coloring `col` satisfies Erdős #160 (`HasNo2Color4AP N col`) IFF every pair-union
    `{x : col x ∈ {c1, c2}}` is 4-AP-free. -/
theorem erdos160_pair_union_4ap_free_of_3color (N : Nat) (col : Nat → Nat) :
    HasNo2Color4AP N col ↔ ∀ c1 c2, IsKAPFreeInt N 4 (fun x => decide (col x = c1 ∨ col x = c2)) := by
  constructor
  · intro hno c1 c2 x d hd hlt hall
    exact hno x d hd hlt ⟨c1, c2, fun i hi => of_decide_eq_true (hall i hi)⟩
  · intro hfree x d hd hlt ⟨c1, c2, h2⟩
    exact hfree c1 c2 x d hd hlt (fun i hi => decide_eq_true (h2 i hi))

/-- **MAIN M29 THEOREM 2 (EXACT CYCLIC-WINDOW GENERALIZED ERDŐS #160 PACKING BOUND: `(r - 1) * N <= C * R_k`)**:
    For EVERY `N, C, k, r` with `2 <= r <= C`: if `col : {0..N-1} → {0..C-1}` has EVERY `(r - 1)`-color
    cyclic window `k`-AP-free (and every `k`-AP-free set in `{0..N-1}` has size `<= R_k`), then
    `(r - 1) * N <= C * R_k`. -/
theorem erdos160_generalized_cyclic_window_lb (N C k r Rk : Nat) (hr2 : 2 <= r) (hrC : r <= C)
    (col : Nat → Nat) (hvalid : ∀ x, x < N → col x < C)
    (hwin_free : ∀ j, j < C → IsKAPFreeInt N k (fun x => inCyclicWindow C (r - 1) j (col x)))
    (hub : ∀ A : Nat → Bool, IsKAPFreeInt N k A → cardInt N A <= Rk) :
    (r - 1) * N <= C * Rk := by
  have hsum_eq : natFinSum (fun j => cardInt N (fun x => inCyclicWindow C (r - 1) j (col x))) C =
      (r - 1) * N := by
    unfold cardInt
    rw [natFinSum_swap]
    have hx : ∀ x, x < N →
        natFinSum (fun j => if inCyclicWindow C (r - 1) j (col x) then 1 else 0) C = r - 1 :=
      fun x hx => cyclicWindow_hit_count C (r - 1) (col x) (by omega) (by omega) (hvalid x hx)
    rw [natFinSum_congr N hx, natFinSum_const, Nat.mul_comm]
  have hle := natFinSum_mono C (fun j hj => hub _ (hwin_free j hj))
  rw [natFinSum_const, hsum_eq] at hle
  exact hle

/-- **MAIN M29 THEOREM 3 (EXACT FACTOR-2 SHARP ERDŐS #160 LOWER BOUND: `2 * N <= C * r_4(N)`)**. -/
theorem erdos160_3color_4ap_sharp_factor2_lb (N C R4 : Nat) (hC : 3 <= C)
    (col : Nat → Nat) (hvalid : ∀ x, x < N → col x < C)
    (h160 : HasNo2Color4AP N col)
    (hub : ∀ A : Nat → Bool, IsKAPFreeInt N 4 A → cardInt N A <= R4) :
    2 * N <= C * R4 := by
  apply erdos160_generalized_cyclic_window_lb N C 4 3 R4 (by omega) hC col hvalid _ hub
  intro j _
  have hpair := (erdos160_pair_union_4ap_free_of_3color N col).mp h160 (j % C) ((j + 1) % C)
  intro x d hd hlt hall
  apply hpair x d hd hlt
  intro i hi
  match (inCyclicWindow_iff C 2 j (col (x + i * d))).mp (hall i hi) with
  | ⟨t, ht, het⟩ =>
    apply decide_eq_true
    cases t with
    | zero =>
      left
      simp only [Nat.add_zero] at het
      exact het.symm
    | succ t1 =>
      cases t1 with
      | zero =>
        right
        exact het.symm
      | succ _ => omega

/-- Trivial lower bound `h(N) >= 3` for all `N >= 4`: any coloring with `<= 2` colors makes
    the 4-AP `{0, 1, 2, 3}` bichromatic. -/
theorem erdos160_3color_impossible_le2 (N C : Nat) (hN : 4 <= N) (hC : C <= 2)
    (col : Nat → Nat) (hvalid : ∀ x, x < N → col x < C) :
    ¬ HasNo2Color4AP N col := by
  intro h160
  apply h160 0 1 (by omega) (by omega)
  refine ⟨0, 1, ?_⟩
  intro i hi
  have hv := hvalid (0 + i * 1) (by omega)
  omega

/-! ### Part 3: Forensic Refutation of Defective Raw `N = 9` Witness & False `r_4(9) = 6` Claim -/

/-- Original raw draft coloring on `{0..8}`: `[0, 0, 1, 1, 2, 0, 2, 1, 2]`.
    Preserved verbatim so its failure modes are formally refuted below. -/
def erdos160Col9 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 1 | _ => 2

/-- **DEFECT COUNTEREXAMPLE 1**: on `x = 0, d = 1`, `{0, 1, 2, 3}` maps under `erdos160Col9`
    to `(0, 0, 1, 1) ⊆ {0, 1}`. -/
theorem defect_erdos160Col9_2color_4ap_0_1 :
    ∀ i, i < 4 → erdos160Col9 (0 + i * 1) = 0 ∨ erdos160Col9 (0 + i * 1) = 1 := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **DEFECT COUNTEREXAMPLE 2**: on `x = 1, d = 2`, `{1, 3, 5, 7}` maps under `erdos160Col9`
    to `(0, 1, 0, 1) ⊆ {0, 1}`. -/
theorem defect_erdos160Col9_2color_4ap_1_2 :
    ∀ i, i < 4 → erdos160Col9 (1 + i * 2) = 0 ∨ erdos160Col9 (1 + i * 2) = 1 := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **DEFECT COUNTEREXAMPLE 3**: on `x = 2, d = 2`, `{2, 4, 6, 8}` maps under `erdos160Col9`
    to `(1, 2, 2, 2) ⊆ {1, 2}`. -/
theorem defect_erdos160Col9_2color_4ap_2_2 :
    ∀ i, i < 4 → erdos160Col9 (2 + i * 2) = 1 ∨ erdos160Col9 (2 + i * 2) = 2 := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **FORMAL REFUTATION OF ORIGINAL `erdos160_tight_N9_C3_witness`**:
    The raw draft's `erdos160Col9` fails `HasNo2Color4AP 9 erdos160Col9` (for example on
    `{0, 1, 2, 3}`, `{1, 3, 5, 7}`, and `{2, 4, 6, 8}`). -/
theorem defect_erdos160_tight_N9_C3_witness_original_refuted :
    ¬ ((∀ x, x < 9 → erdos160Col9 x < 3) ∧ HasNo2Color4AP 9 erdos160Col9) := by
  intro ⟨_, h160⟩
  exact h160 0 1 (by omega) (by omega) ⟨0, 1, defect_erdos160Col9_2color_4ap_0_1⟩

/-- Explicit 7-element 4-AP-free subset `{0, 1, 2, 4, 5, 7, 8}` of `{0..8}`, proving `r_4(9) >= 7`. -/
def witness4APFree9 (x : Nat) : Bool :=
  decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8)

theorem witness4APFree9_valid :
    IsKAPFreeInt 9 4 witness4APFree9 ∧ cardInt 9 witness4APFree9 = 7 := by
  have hfin : ∀ x d : Fin 9, 0 < d.val → x.val + 3 * d.val < 9 →
      ¬ (∀ i : Fin 4, witness4APFree9 (x.val + i.val * d.val) = true) := by decide
  have hcard : cardInt 9 witness4APFree9 = 7 := by decide
  refine ⟨?_, hcard⟩
  intro x d hd hlt hall
  exact hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt (fun i => hall i.val i.isLt)

/-- **FORMAL REFUTATION OF RAW PROSE CLAIM `r_4(9) = 6` (`2 * 9 = 3 * r_4(9) = 18`)**:
    Because `{0, 1, 2, 4, 5, 7, 8}` is a 7-element 4-AP-free subset of `{0..8}`, `r_4(9) >= 7`,
    so `2 * 9 = 18 < 21 = 3 * r_4(9)` is strictly non-tight at `N = 9, C = 3`. -/
theorem defect_r4_9_eq_6_refuted :
    ¬ (∀ A : Nat → Bool, IsKAPFreeInt 9 4 A → cardInt 9 A <= 6) := by
  intro hle
  have h7 := hle witness4APFree9 witness4APFree9_valid.1
  rw [witness4APFree9_valid.2] at h7
  omega

/-- Exact upper bound `r_4(9) <= 7`: every 4-AP-free subset of `{0..8}` misses at least one
    element of `{0, 1, 2, 3}` and at least one element of `{4, 5, 6, 7}`. -/
theorem r4_9_le_7 :
    ∀ A : Nat → Bool, IsKAPFreeInt 9 4 A → cardInt 9 A <= 7 := by
  intro A hfree
  have hblock1 : (if A 0 then 1 else 0) + (if A 1 then 1 else 0) +
                 (if A 2 then 1 else 0) + (if A 3 then 1 else 0) <= 3 := by
    by_cases h0 : A 0 = true
    · by_cases h1 : A 1 = true
      · by_cases h2 : A 2 = true
        · by_cases h3 : A 3 = true
          · exfalso
            apply hfree 0 1 (by omega) (by omega)
            intro i hi
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simpa
          · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2]
          cases A 3 <;> simp
      · simp [h0, h1]
        cases A 2 <;> cases A 3 <;> simp
    · simp [h0]
      cases A 1 <;> cases A 2 <;> cases A 3 <;> simp
  have hblock2 : (if A 4 then 1 else 0) + (if A 5 then 1 else 0) +
                 (if A 6 then 1 else 0) + (if A 7 then 1 else 0) <= 3 := by
    by_cases h4 : A 4 = true
    · by_cases h5 : A 5 = true
      · by_cases h6 : A 6 = true
        · by_cases h7 : A 7 = true
          · exfalso
            apply hfree 4 1 (by omega) (by omega)
            intro i hi
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simpa
          · simp [h4, h5, h6, h7]
        · simp [h4, h5, h6]
          cases A 7 <;> simp
      · simp [h4, h5]
        cases A 6 <;> cases A 7 <;> simp
    · simp [h4]
      cases A 5 <;> cases A 6 <;> cases A 7 <;> simp
  have h8 : (if A 8 then 1 else 0) <= 1 := by cases A 8 <;> simp
  unfold cardInt
  simp only [natFinSum]
  omega

/-! ### Part 4: Corrected `N = 9` Witness (`h(9) = 3`), Genuinely Tight `N = 12` Witness
    (`r_4(12) = 8`, `2 * 12 = 3 * 8`), Non-Vacuity, and Direct Packing Lower Bound `h(14) = 4` -/

/-- Corrected 3-coloring of `{0..8}`: `x ↦ x % 3`. Because every 4-AP in `{0..8}` has step
    `d ∈ {1, 2}`, its values modulo 3 always cover all three colors `{0, 1, 2}`. -/
def erdos160Col9Corrected (x : Nat) : Nat := x % 3

/-- **CORRECTED `N = 9, C = 3` WITNESS (`h(9) <= 3`, hence `h(9) = 3`)**:
    Repairs the defective raw `erdos160_tight_N9_C3_witness` (without the false tightness claim,
    since `2 * 9 = 18 < 21 = 3 * r_4(9)`). -/
theorem erdos160_N9_C3_witness_corrected :
    (∀ x, x < 9 → erdos160Col9Corrected x < 3) ∧ HasNo2Color4AP 9 erdos160Col9Corrected := by
  have hv : ∀ x : Fin 9, erdos160Col9Corrected x.val < 3 := by decide
  have hfin : ∀ x d : Fin 9, 0 < d.val → x.val + 3 * d.val < 9 →
      ∀ c1 c2 : Fin 3, ¬ (∀ i : Fin 4,
        erdos160Col9Corrected (x.val + i.val * d.val) = c1.val ∨
        erdos160Col9Corrected (x.val + i.val * d.val) = c2.val) := by decide
  refine ⟨fun x hx => hv ⟨x, hx⟩, ?_⟩
  intro x d hd hlt ⟨c1, c2, h2⟩
  let c1' : Fin 3 := if h1 : c1 < 3 then ⟨c1, h1⟩ else ⟨0, by omega⟩
  let c2' : Fin 3 := if h2' : c2 < 3 then ⟨c2, h2'⟩ else ⟨0, by omega⟩
  apply hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt c1' c2'
  intro i
  have hxi : x + i.val * d < 9 := by
    have : i.val * d <= 3 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hlt3 : erdos160Col9Corrected (x + i.val * d) < 3 := hv ⟨x + i.val * d, hxi⟩
  cases h2 i.val i.isLt with
  | inl e1 =>
    left
    have hc1 : c1 < 3 := by omega
    simp [c1', hc1, e1]
  | inr e2 =>
    right
    have hc2 : c2 < 3 := by omega
    simp [c2', hc2, e2]

/-- Balanced 3-coloring of `{0..11}`: `[0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2]`
    (each color class has size 4, so every pair-union has size `8 = r_4(12)`). -/
def erdos160Col12 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 0 | 6 => 2 | 7 => 1
  | 8 => 0 | 9 => 1 | 10 => 2 | _ => 2

/-- **GENUINELY TIGHT `N = 12, C = 3` WITNESS (`h(12) = 3`)**:
    Every 4-AP in `{0..11}` hits all 3 colors `{0, 1, 2}`. -/
theorem erdos160_tight_N12_C3_witness :
    (∀ x, x < 12 → erdos160Col12 x < 3) ∧ HasNo2Color4AP 12 erdos160Col12 := by
  have hv : ∀ x : Fin 12, erdos160Col12 x.val < 3 := by decide
  have hfin : ∀ x d : Fin 12, 0 < d.val → x.val + 3 * d.val < 12 →
      ∀ c1 c2 : Fin 3, ¬ (∀ i : Fin 4,
        erdos160Col12 (x.val + i.val * d.val) = c1.val ∨
        erdos160Col12 (x.val + i.val * d.val) = c2.val) := by decide
  refine ⟨fun x hx => hv ⟨x, hx⟩, ?_⟩
  intro x d hd hlt ⟨c1, c2, h2⟩
  let c1' : Fin 3 := if h1 : c1 < 3 then ⟨c1, h1⟩ else ⟨0, by omega⟩
  let c2' : Fin 3 := if h2' : c2 < 3 then ⟨c2, h2'⟩ else ⟨0, by omega⟩
  apply hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt c1' c2'
  intro i
  have hxi : x + i.val * d < 12 := by
    have : i.val * d <= 3 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hlt3 : erdos160Col12 (x + i.val * d) < 3 := hv ⟨x + i.val * d, hxi⟩
  cases h2 i.val i.isLt with
  | inl e1 =>
    left
    have hc1 : c1 < 3 := by omega
    simp [c1', hc1, e1]
  | inr e2 =>
    right
    have hc2 : c2 < 3 := by omega
    simp [c2', hc2, e2]

/-- Explicit 8-element 4-AP-free subset `{0, 1, 2, 4, 5, 7, 8, 9}` of `{0..11}`, proving `r_4(12) >= 8`. -/
def witness4APFree12 (x : Nat) : Bool :=
  decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 ∨ x = 9)

theorem witness4APFree12_valid :
    IsKAPFreeInt 12 4 witness4APFree12 ∧ cardInt 12 witness4APFree12 = 8 := by
  have hfin : ∀ x d : Fin 12, 0 < d.val → x.val + 3 * d.val < 12 →
      ¬ (∀ i : Fin 4, witness4APFree12 (x.val + i.val * d.val) = true) := by decide
  have hcard : cardInt 12 witness4APFree12 = 8 := by decide
  refine ⟨?_, hcard⟩
  intro x d hd hlt hall
  exact hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt (fun i => hall i.val i.isLt)

private theorem cardInt_compl (N : Nat) (A : Nat → Bool) :
    cardInt N A + cardInt N (fun x => !A x) = N := by
  unfold cardInt
  rw [← natFinSum_add]
  have h1 : ∀ i, i < N → (if A i then 1 else 0) + (if (!A i) then 1 else 0) = 1 := by
    intro i _
    cases A i <;> rfl
  rw [natFinSum_congr N h1, natFinSum_const, Nat.mul_one]

private theorem cardInt_ge_4 (N : Nat) (B : Nat → Bool) (p0 p1 p2 p3 : Nat)
    (hp0 : p0 < N) (hp1 : p1 < N) (hp2 : p2 < N) (hp3 : p3 < N)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hb0 : B p0 = true) (hb1 : B p1 = true) (hb2 : B p2 = true) (hb3 : B p3 = true) :
    4 <= cardInt N B := by
  unfold cardInt
  have hpt : ∀ i, i < N →
      (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) +
      (if i = p2 then 1 else 0) + (if i = p3 then 1 else 0) <=
      if B i then 1 else 0 := by
    intro i _
    by_cases e0 : i = p0
    · subst e0; simp [h01, h02, h03, hb0]
    · by_cases e1 : i = p1
      · subst e1; simp [e0, h12, h13, hb1]
      · by_cases e2 : i = p2
        · subst e2; simp [e0, e1, h23, hb2]
        · by_cases e3 : i = p3
          · subst e3; simp [e0, e1, e2, hb3]
          · simp [e0, e1, e2, e3]
  have hle := natFinSum_mono N hpt
  rw [natFinSum_add, natFinSum_add, natFinSum_add,
      natFinSum_indicator (fun _ => 1) p0 N hp0,
      natFinSum_indicator (fun _ => 1) p1 N hp1,
      natFinSum_indicator (fun _ => 1) p2 N hp2,
      natFinSum_indicator (fun _ => 1) p3 N hp3] at hle
  exact hle

private theorem cardInt_ge_5 (N : Nat) (B : Nat → Bool) (p0 p1 p2 p3 p4 : Nat)
    (hp0 : p0 < N) (hp1 : p1 < N) (hp2 : p2 < N) (hp3 : p3 < N) (hp4 : p4 < N)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hb0 : B p0 = true) (hb1 : B p1 = true) (hb2 : B p2 = true)
    (hb3 : B p3 = true) (hb4 : B p4 = true) :
    5 <= cardInt N B := by
  unfold cardInt
  have hpt : ∀ i, i < N →
      (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) +
      (if i = p2 then 1 else 0) + (if i = p3 then 1 else 0) +
      (if i = p4 then 1 else 0) <=
      if B i then 1 else 0 := by
    intro i _
    by_cases e0 : i = p0
    · subst e0; simp [h01, h02, h03, h04, hb0]
    · by_cases e1 : i = p1
      · subst e1; simp [e0, h12, h13, h14, hb1]
      · by_cases e2 : i = p2
        · subst e2; simp [e0, e1, h23, h24, hb2]
        · by_cases e3 : i = p3
          · subst e3; simp [e0, e1, e2, h34, hb3]
          · by_cases e4 : i = p4
            · subst e4; simp [e0, e1, e2, e3, hb4]
            · simp [e0, e1, e2, e3, e4]
  have hle := natFinSum_mono N hpt
  rw [natFinSum_add, natFinSum_add, natFinSum_add, natFinSum_add,
      natFinSum_indicator (fun _ => 1) p0 N hp0,
      natFinSum_indicator (fun _ => 1) p1 N hp1,
      natFinSum_indicator (fun _ => 1) p2 N hp2,
      natFinSum_indicator (fun _ => 1) p3 N hp3,
      natFinSum_indicator (fun _ => 1) p4 N hp4] at hle
  exact hle

private theorem exists_false_in_block4 (N s : Nat) (A : Nat → Bool)
    (hfree : IsKAPFreeInt N 4 A) (hs : s + 3 < N) :
    ∃ t : Fin 4, A (s + t.val) = false := by
  by_cases h0 : A s = false
  · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
  · by_cases h1 : A (s + 1) = false
    · exact ⟨⟨1, by omega⟩, h1⟩
    · by_cases h2 : A (s + 2) = false
      · exact ⟨⟨2, by omega⟩, h2⟩
      · by_cases h3 : A (s + 3) = false
        · exact ⟨⟨3, by omega⟩, h3⟩
        · exfalso
          apply hfree s 1 (by omega) (by omega)
          intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · cases hx : A s <;> simp_all
          · cases hx : A (s + 1) <;> simp_all
          · cases hx : A (s + 2) <;> simp_all
          · cases hx : A (s + 3) <;> simp_all

/-- Exact upper bound `r_4(12) <= 8`: any 4-AP-free subset of `{0..11}` of size `>= 9`
    misses at most 3 elements, one from each disjoint 4-AP `{0..3}`, `{4..7}`, `{8..11}`,
    and all `4 × 4 × 4 = 64` resulting 9-element sets contain a 4-AP. -/
theorem r4_12_le_8 :
    ∀ A : Nat → Bool, IsKAPFreeInt 12 4 A → cardInt 12 A <= 8 := by
  have htriples : ∀ a b c : Fin 4,
      ∃ x : Fin 12, ∃ d : Fin 4, 0 < d.val ∧ x.val + 3 * d.val < 12 ∧
        ∀ i : Fin 4,
          let v := x.val + i.val * d.val
          v ≠ a.val ∧ v ≠ b.val + 4 ∧ v ≠ c.val + 8 := by decide
  intro A hfree
  by_cases hle : cardInt 12 A <= 8
  · exact hle
  · exfalso
    have hcomp : cardInt 12 (fun x => !A x) <= 3 := by
      have hc := cardInt_compl 12 A
      omega
    obtain ⟨a, ha⟩ := exists_false_in_block4 12 0 A hfree (by omega)
    obtain ⟨b, hb⟩ := exists_false_in_block4 12 4 A hfree (by omega)
    obtain ⟨c, hc⟩ := exists_false_in_block4 12 8 A hfree (by omega)
    simp only [Nat.zero_add] at ha
    have hb' : A (b.val + 4) = false := by rw [Nat.add_comm]; exact hb
    have hc' : A (c.val + 8) = false := by rw [Nat.add_comm]; exact hc
    obtain ⟨x, d, hd, hlt, havoid⟩ := htriples a b c
    apply hfree x.val d.val hd hlt
    intro i hi
    have hvi : x.val + i * d.val < 12 := by
      have : i * d.val <= 3 * d.val := Nat.mul_le_mul_right d.val (by omega)
      omega
    have ⟨hneA, hneB, hneC⟩ := havoid ⟨i, hi⟩
    cases hv : A (x.val + i * d.val)
    · exfalso
      have hge := cardInt_ge_4 12 (fun y => !A y) a.val (b.val + 4) (c.val + 8) (x.val + i * d.val)
        (by omega) (by omega) (by omega) hvi
        (by omega) (by omega) (fun h => hneA h.symm)
        (by omega) (fun h => hneB h.symm) (fun h => hneC h.symm)
        (by simp [ha]) (by simp [hb']) (by simp [hc']) (by simp [hv])
      omega
    · rfl

/-- **EXACT TIGHTNESS OF THE FACTOR-2 PACKING BOUND AT `N = 12, C = 3`**:
    `h(12) = 3`, `r_4(12) = 8`, and `2 * 12 = 3 * 8 = 24`. -/
theorem erdos160_N12_C3_exact_tightness :
    ((∀ x, x < 12 → erdos160Col12 x < 3) ∧ HasNo2Color4AP 12 erdos160Col12) ∧
    (∀ C, C <= 2 → ∀ col, (∀ x, x < 12 → col x < C) → ¬ HasNo2Color4AP 12 col) ∧
    (IsKAPFreeInt 12 4 witness4APFree12 ∧ cardInt 12 witness4APFree12 = 8) ∧
    (∀ A : Nat → Bool, IsKAPFreeInt 12 4 A → cardInt 12 A <= 8) ∧
    2 * 12 = 3 * 8 :=
  ⟨erdos160_tight_N12_C3_witness,
   fun C hC col hval => erdos160_3color_impossible_le2 12 C (by omega) hC col hval,
   witness4APFree12_valid,
   r4_12_le_8,
   rfl⟩

/-- **NON-VACUITY OF MAIN THEOREMS 2 & 3**:
    Explicitly instantiates all hypotheses of both `erdos160_generalized_cyclic_window_lb`
    and `erdos160_3color_4ap_sharp_factor2_lb` at the tight parameter tuple
    `(N, C, k, r, Rk) = (12, 3, 4, 3, 8)`. -/
theorem nonvacuity_erdos160_cyclic_window_and_factor2_lb :
    ∃ N C k r Rk : Nat, ∃ col : Nat → Nat,
      2 <= r ∧ r <= C ∧ 3 <= C ∧
      (∀ x, x < N → col x < C) ∧
      HasNo2Color4AP N col ∧
      (∀ j, j < C → IsKAPFreeInt N k (fun x => inCyclicWindow C (r - 1) j (col x))) ∧
      (∀ A : Nat → Bool, IsKAPFreeInt N k A → cardInt N A <= Rk) ∧
      (r - 1) * N = C * Rk := by
  refine ⟨12, 3, 4, 3, 8, erdos160Col12, by omega, by omega, by omega,
          erdos160_tight_N12_C3_witness.1, erdos160_tight_N12_C3_witness.2, ?_, r4_12_le_8, rfl⟩
  intro j _
  have hpair := (erdos160_pair_union_4ap_free_of_3color 12 erdos160Col12).mp
    erdos160_tight_N12_C3_witness.2 (j % 3) ((j + 1) % 3)
  intro x d hd hlt hall
  apply hpair x d hd hlt
  intro i hi
  match (inCyclicWindow_iff 3 2 j (erdos160Col12 (x + i * d))).mp (hall i hi) with
  | ⟨t, ht, het⟩ =>
    apply decide_eq_true
    cases t with
    | zero =>
      left
      simp only [Nat.add_zero] at het
      exact het.symm
    | succ t1 =>
      cases t1 with
      | zero =>
        right
        exact het.symm
      | succ _ => omega

/-- Explicit 9-element 4-AP-free subset `{0, 1, 2, 4, 5, 7, 11, 12, 13}` of `{0..13}`,
    proving `r_4(14) >= 9`. -/
def witness4APFree14 (x : Nat) : Bool :=
  decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 12 ∨ x = 13)

theorem witness4APFree14_valid :
    IsKAPFreeInt 14 4 witness4APFree14 ∧ cardInt 14 witness4APFree14 = 9 := by
  have hfin : ∀ x d : Fin 14, 0 < d.val → x.val + 3 * d.val < 14 →
      ¬ (∀ i : Fin 4, witness4APFree14 (x.val + i.val * d.val) = true) := by decide
  have hcard : cardInt 14 witness4APFree14 = 9 := by decide
  refine ⟨?_, hcard⟩
  intro x d hd hlt hall
  exact hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt (fun i => hall i.val i.isLt)

private theorem natFinSum_shift2 (f : Nat → Nat) :
    ∀ k, natFinSum f (k + 2) = f 0 + f 1 + natFinSum (fun i => f (i + 2)) k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    change natFinSum f (k + 2) + f (k + 2) = f 0 + f 1 + (natFinSum (fun i => f (i + 2)) k + f (k + 2))
    rw [natFinSum_shift2 f k]
    omega

/-- Exact upper bound `r_4(14) <= 9`: combining `r_4(12) <= 8` on `{0..11}` and `{2..13}`
    forces any 4-AP-free subset of `{0..13}` of size `>= 10` to contain `{0, 1, 12, 13}` and
    omit at most 4 elements from `{2..11}` (at least one in `{2, 3}`, one in `{4..7}`, one in
    `{10, 11}`, and at most one additional element `e ∈ {2..11}`), and all `160` such sets
    contain a 4-AP. -/
theorem r4_14_le_9 :
    ∀ A : Nat → Bool, IsKAPFreeInt 14 4 A → cardInt 14 A <= 9 := by
  have hquads : ∀ (a : Fin 2) (b : Fin 4) (c : Fin 2) (e : Fin 10),
      ∃ x : Fin 14, ∃ d : Fin 5, 0 < d.val ∧ x.val + 3 * d.val < 14 ∧
        ∀ i : Fin 4,
          let v := x.val + i.val * d.val
          v ≠ a.val + 2 ∧ v ≠ b.val + 4 ∧ v ≠ c.val + 10 ∧ v ≠ e.val + 2 := by decide
  intro A hfree
  by_cases hle : cardInt 14 A <= 9
  · exact hle
  · exfalso
    have hfree_pref : IsKAPFreeInt 12 4 A := fun x d hd hlt hall =>
      hfree x d hd (by omega) hall
    have hfree_suff : IsKAPFreeInt 12 4 (fun x => A (x + 2)) := by
      intro x d hd hlt hall
      apply hfree (x + 2) d hd (by omega)
      intro i hi
      have heq : x + 2 + i * d = x + i * d + 2 := by omega
      rw [heq]
      exact hall i hi
    have hpref : cardInt 12 A <= 8 := r4_12_le_8 A hfree_pref
    have hsuff : cardInt 12 (fun x => A (x + 2)) <= 8 := r4_12_le_8 (fun x => A (x + 2)) hfree_suff
    have hsplit_end : cardInt 14 A =
        cardInt 12 A + (if A 12 then 1 else 0) + (if A 13 then 1 else 0) := by
      unfold cardInt
      simp only [natFinSum]
    have hsplit_beg : cardInt 14 A =
        (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + cardInt 12 (fun x => A (x + 2)) :=
      natFinSum_shift2 (fun x => if A x then 1 else 0) 12
    have hA0 : A 0 = true := by
      cases h0 : A 0
      · have h1le : (if A 1 then 1 else 0) <= 1 := by cases A 1 <;> simp
        simp only [h0, Bool.false_eq_true, ite_false] at hsplit_beg
        omega
      · rfl
    have hA1 : A 1 = true := by
      cases h1 : A 1
      · have h0le : (if A 0 then 1 else 0) <= 1 := by cases A 0 <;> simp
        simp only [h1, Bool.false_eq_true, ite_false] at hsplit_beg
        omega
      · rfl
    have hA12 : A 12 = true := by
      cases h12 : A 12
      · have h13le : (if A 13 then 1 else 0) <= 1 := by cases A 13 <;> simp
        simp only [h12, Bool.false_eq_true, ite_false] at hsplit_end
        omega
      · rfl
    have hA13 : A 13 = true := by
      cases h13 : A 13
      · have h12le : (if A 12 then 1 else 0) <= 1 := by cases A 12 <;> simp
        simp only [h13, Bool.false_eq_true, ite_false] at hsplit_end
        omega
      · rfl
    have hcomp : cardInt 14 (fun x => !A x) <= 4 := by
      have hc := cardInt_compl 14 A
      omega
    have ha_ex : ∃ a : Fin 2, A (a.val + 2) = false := by
      by_cases h2 : A 2 = false
      · exact ⟨⟨0, by omega⟩, h2⟩
      · by_cases h3 : A 3 = false
        · exact ⟨⟨1, by omega⟩, h3⟩
        · exfalso
          apply hfree 0 1 (by omega) (by omega)
          intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hA0
          · simpa using hA1
          · cases hx : A 2 <;> simp_all
          · cases hx : A 3 <;> simp_all
    obtain ⟨a, ha⟩ := ha_ex
    obtain ⟨b, hb⟩ := exists_false_in_block4 14 4 A hfree (by omega)
    have hb' : A (b.val + 4) = false := by
      have : b.val + 4 = 4 + b.val := by omega
      rw [this]
      exact hb
    have hc_ex : ∃ c : Fin 2, A (c.val + 10) = false := by
      by_cases h10 : A 10 = false
      · exact ⟨⟨0, by omega⟩, h10⟩
      · by_cases h11 : A 11 = false
        · exact ⟨⟨1, by omega⟩, h11⟩
        · exfalso
          apply hfree 10 1 (by omega) (by omega)
          intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · cases hx : A 10 <;> simp_all
          · cases hx : A 11 <;> simp_all
          · simpa using hA12
          · simpa using hA13
    obtain ⟨c, hc⟩ := hc_ex
    have he_ex : ∃ e : Fin 10,
        ∀ y, y < 14 → y ≠ a.val + 2 → y ≠ b.val + 4 → y ≠ c.val + 10 → y ≠ e.val + 2 →
          A y = true := by
      by_cases h4th : ∃ e : Fin 10,
          e.val + 2 ≠ a.val + 2 ∧ e.val + 2 ≠ b.val + 4 ∧ e.val + 2 ≠ c.val + 10 ∧
          A (e.val + 2) = false
      · obtain ⟨e, hea, heb, hec, heF⟩ := h4th
        refine ⟨e, ?_⟩
        intro y hy hya hyb hyc hye
        cases hAy : A y
        · exfalso
          have hge := cardInt_ge_5 14 (fun z => !A z)
            (a.val + 2) (b.val + 4) (c.val + 10) (e.val + 2) y
            (by omega) (by omega) (by omega) (by omega) hy
            (by omega) (by omega) (fun h => hea h.symm) (fun h => hya h.symm)
            (by omega) (fun h => heb h.symm) (fun h => hyb h.symm)
            (fun h => hec h.symm) (fun h => hyc h.symm) (fun h => hye h.symm)
            (by simp [ha]) (by simp [hb']) (by simp [hc]) (by simp [heF]) (by simp [hAy])
          omega
        · rfl
      · refine ⟨⟨a.val, by omega⟩, ?_⟩
        intro y hy hya hyb hyc _
        cases hAy : A y
        · exfalso
          have hy2 : 2 <= y ∧ y < 12 := by
            by_cases h0 : y = 0
            · subst h0; simp [hA0] at hAy
            · by_cases h1 : y = 1
              · subst h1; simp [hA1] at hAy
              · by_cases h12 : y = 12
                · subst h12; simp [hA12] at hAy
                · by_cases h13 : y = 13
                  · subst h13; simp [hA13] at hAy
                  · omega
          exact h4th ⟨⟨y - 2, by omega⟩, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by
            dsimp only
            have : y - 2 + 2 = y := by omega
            rw [this]
            exact hAy⟩
        · rfl
    obtain ⟨e, he_all⟩ := he_ex
    obtain ⟨x, d, hd, hlt, havoid⟩ := hquads a b c e
    apply hfree x.val d.val hd hlt
    intro i hi
    have hvi : x.val + i * d.val < 14 := by
      have : i * d.val <= 3 * d.val := Nat.mul_le_mul_right d.val (by omega)
      omega
    have ⟨hneA, hneB, hneC, hneE⟩ := havoid ⟨i, hi⟩
    exact he_all (x.val + i * d.val) hvi hneA hneB hneC hneE

/-- **DIRECT APPLICATION OF MAIN THEOREM 3 (`erdos160_3color_4ap_sharp_factor2_lb`)**:
    Since `r_4(14) <= 9` and `2 * 14 = 28 > 27 = 3 * 9`, NO 3-coloring of `{0..13}` satisfies
    Erdős #160 (`h(14) >= 4`). -/
theorem erdos160_N14_no_3coloring :
    ∀ col : Nat → Nat, (∀ x, x < 14 → col x < 3) → ¬ HasNo2Color4AP 14 col := by
  intro col hval h160
  have hlb := erdos160_3color_4ap_sharp_factor2_lb 14 3 9 (by omega) col hval h160 r4_14_le_9
  omega

/-- Explicit 4-coloring of `{0..13}`: `[0, 0, 1, 2, 0, 0, 3, 1, 2, 1, 3, 2, 1, 3]`,
    matching `h(14) >= 4` to establish exact `h(14) = 4`. -/
def erdos160Col14 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 3
  | 7 => 1 | 8 => 2 | 9 => 1 | 10 => 3 | 11 => 2 | 12 => 1 | _ => 3

/-- **EXACT `h(14) <= 4` WITNESS (COMBINED WITH `erdos160_N14_no_3coloring`: `h(14) = 4`)**. -/
theorem erdos160_N14_C4_witness :
    (∀ x, x < 14 → erdos160Col14 x < 4) ∧ HasNo2Color4AP 14 erdos160Col14 := by
  have hv : ∀ x : Fin 14, erdos160Col14 x.val < 4 := by decide
  have hfin : ∀ x d : Fin 14, 0 < d.val → x.val + 3 * d.val < 14 →
      ∀ c1 c2 : Fin 4, ¬ (∀ i : Fin 4,
        erdos160Col14 (x.val + i.val * d.val) = c1.val ∨
        erdos160Col14 (x.val + i.val * d.val) = c2.val) := by decide
  refine ⟨fun x hx => hv ⟨x, hx⟩, ?_⟩
  intro x d hd hlt ⟨c1, c2, h2⟩
  let c1' : Fin 4 := if h1 : c1 < 4 then ⟨c1, h1⟩ else ⟨0, by omega⟩
  let c2' : Fin 4 := if h2' : c2 < 4 then ⟨c2, h2'⟩ else ⟨0, by omega⟩
  apply hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt c1' c2'
  intro i
  have hxi : x + i.val * d < 14 := by
    have : i.val * d <= 3 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hlt4 : erdos160Col14 (x + i.val * d) < 4 := hv ⟨x + i.val * d, hxi⟩
  cases h2 i.val i.isLt with
  | inl e1 =>
    left
    have hc1 : c1 < 4 := by omega
    simp [c1', hc1, e1]
  | inr e2 =>
    right
    have hc2 : c2 < 4 := by omega
    simp [c2', hc2, e2]

end Erdos142.M29Erdos160CyclicWindow
