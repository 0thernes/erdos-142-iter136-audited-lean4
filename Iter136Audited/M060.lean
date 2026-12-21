set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M060 — Exact Integer Behrend 3-AP-Free & `m`-Sphere Rankin `(2*m + 1)`-AP-Free Lower Bounds

- **Original atlas filename:** `S5_Erdos142_Behrend_CrownCore.lean`
- **Namespace:** `Erdos142.S5Erdos142BehrendCrown`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module resolves the open
conjecture or establishes a sharp asymptotic formula for `r_k(N)`.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to proof-script defects: Mathlib-only cast tactics (`push_cast`,
`exact_mod_cast`), looping `simp` in `natFinSum_base_split`, single-line `by omega; ...`
sequencing errors, `List.erase_cons` reduction mismatches, an `Int.le_total 1 x` boundary
slip in `int_sq_pos_of_ne_zero`, `match hL : Lhit` rewriting errors in
`list_pigeonhole_3hit_nat`, and an unfinished nested induction for digit linearity inside
`rankin_integer_kAP_free`. No mathematical defects were found in any of the 33 original
theorem statements. All 33 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, accompanied by two small supplementary corollaries
(`rankinSet_lt_pow` and `behrendSet_3AP_free`) explicitly recording the box support bound
`x < (2 * M + 1) ^ d` and the single-sphere `behrendSet` specialization.

**Exact formal boundary:** This module unconditionally formalizes, in pure integer
arithmetic over `Nat` and `Int` (zero real numbers, zero Mathlib), (1) the exact top-`m`
sublist pigeonhole theorem (`list_top_m_pigeonhole`), (2) the base-`(2 * M + 1)` box
embedding, exact box cardinality `(M + 1) ^ d`, and zero-carry digitwise midpoint linearity
(`behrend_nocarry_mid_eq`), (3) the universal `m`-sphere union `(2 * m + 1)`-AP-freeness
theorem (`rankin_integer_kAP_free`) via strict convexity of squared digit norms along
non-degenerate arithmetic progressions, and (4) the exact integer lower bounds
`s5_rankin_m_sphere_integer_lower_bound` (`m * (M + 1) ^ d <= (d * M ^ 2 + 1) * |A|` for
all `m >= 1, d, M` with `m <= d * M ^ 2 + 1`) and `s5_behrend_exact_integer_lower_bound`
(`(M + 1) ^ d <= (d * M ^ 2 + 1) * |A|` for all `d, M`). It does not formalize the real-analytic
optimization over `(d, M)` yielding `N * exp(-c * sqrt(log N))`, nor Rankin's iterated
higher-`k` exponent `exp(-c * (log N)^(1 / ceil(log_2 k)))` (for `m >= 2`, taking a union
of `m` spheres improves the multiplicative factor by `m` rather than the exponent).
-/

namespace Erdos142.S5Erdos142BehrendCrown

/-! ### Part 1: Finite Sums, List Sums & Exact Top-`m` Pigeonhole Theorem -/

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

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_base_split (b : Nat) (hb : 0 < b) (f : Nat → Nat) :
    ∀ m, natFinSum f (b * m) = natFinSum (fun r => natFinSum (fun q => f (r + b * q)) m) b
  | 0 => by
    simp only [Nat.mul_zero, natFinSum]
    rw [natFinSum_zero]
  | m + 1 => by
    have hsplit : ∀ k, natFinSum f (b * m + k) = natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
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

def listSum (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => w x + listSum w xs

theorem listSum_append (w : Nat → Nat) (L1 L2 : List Nat) :
    listSum w (L1 ++ L2) = listSum w L1 + listSum w L2 := by
  induction L1 with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih]
    omega

theorem listSum_range (w : Nat → Nat) : ∀ k, listSum w (List.range k) = natFinSum w k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, listSum_append, listSum_range w k]
    simp [listSum, natFinSum]

theorem list_exists_ge_avg (w : Nat → Nat) :
    ∀ U : List Nat, 0 < U.length → ∃ r, r ∈ U ∧ listSum w U <= U.length * w r
  | [], h => by simp at h
  | [x], _ => ⟨x, List.mem_cons_self .., by simp [listSum]⟩
  | x :: y :: xs, _ => by
    match list_exists_ge_avg w (y :: xs) (by simp) with
    | ⟨r0, hr0, hle0⟩ =>
      by_cases hcmp : w r0 <= w x
      · refine ⟨x, List.mem_cons_self .., ?_⟩
        have hsum : listSum w (x :: y :: xs) = w x + listSum w (y :: xs) := rfl
        have hlen : (x :: y :: xs).length = (y :: xs).length + 1 := rfl
        rw [hsum, hlen, Nat.add_mul, Nat.one_mul]
        have h1 := Nat.mul_le_mul_left (y :: xs).length hcmp
        omega
      · refine ⟨r0, List.mem_cons_of_mem x hr0, ?_⟩
        have hsum : listSum w (x :: y :: xs) = w x + listSum w (y :: xs) := rfl
        have hlen : (x :: y :: xs).length = (y :: xs).length + 1 := rfl
        rw [hsum, hlen, Nat.add_mul, Nat.one_mul]
        omega

theorem listSum_erase_eq (w : Nat → Nat) :
    ∀ (U : List Nat) (r : Nat), r ∈ U → listSum w U = w r + listSum w (U.erase r)
  | [], _, h => by simp at h
  | x :: xs, r, h => by
    by_cases hxr : x = r
    · subst hxr
      simp [List.erase_cons_head, listSum]
    · have hne : (x == r) = false := beq_false_of_ne hxr
      have hmem : r ∈ xs := (List.mem_cons.mp h).resolve_left (fun he => hxr he.symm)
      have her : (x :: xs).erase r = x :: xs.erase r := by simp [hne]
      rw [her]
      simp only [listSum]
      rw [listSum_erase_eq w xs r hmem]
      omega

theorem list_length_erase_of_mem :
    ∀ (U : List Nat) (r : Nat), r ∈ U → (U.erase r).length + 1 = U.length
  | [], _, h => by simp at h
  | x :: xs, r, h => by
    by_cases hxr : x = r
    · subst hxr
      simp [List.erase_cons_head]
    · have hne : (x == r) = false := beq_false_of_ne hxr
      have hmem : r ∈ xs := (List.mem_cons.mp h).resolve_left (fun he => hxr he.symm)
      have her : (x :: xs).erase r = x :: xs.erase r := by simp [hne]
      rw [her]
      simp only [List.length_cons]
      have ih := list_length_erase_of_mem xs r hmem
      omega

theorem list_not_mem_erase_of_nodup :
    ∀ (U : List Nat) (r : Nat), U.Nodup → r ∉ U.erase r
  | [], _, _ => by simp
  | x :: xs, r, hnd => by
    have ⟨hnot, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxr : x = r
    · subst hxr
      simp [List.erase_cons_head, hnot]
    · have hne : (x == r) = false := beq_false_of_ne hxr
      have her : (x :: xs).erase r = x :: xs.erase r := by simp [hne]
      rw [her]
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hxr he.symm, list_not_mem_erase_of_nodup xs r hnd_xs⟩

theorem list_mem_of_mem_erase :
    ∀ (U : List Nat) (a r : Nat), a ∈ U.erase r → a ∈ U
  | [], _, _, h => by simp at h
  | x :: xs, a, r, h => by
    by_cases hxr : x = r
    · subst hxr
      simp only [List.erase_cons_head] at h
      exact List.mem_cons_of_mem x h
    · have hne : (x == r) = false := beq_false_of_ne hxr
      have her : (x :: xs).erase r = x :: xs.erase r := by simp [hne]
      rw [her] at h
      match List.mem_cons.mp h with
      | Or.inl ha =>
        subst ha
        exact List.mem_cons_self ..
      | Or.inr htl =>
        exact List.mem_cons_of_mem x (list_mem_of_mem_erase xs a r htl)

theorem list_nodup_erase :
    ∀ (U : List Nat) (r : Nat), U.Nodup → (U.erase r).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, r, hnd => by
    have ⟨hnot, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxr : x = r
    · subst hxr
      simp [List.erase_cons_head, hnd_xs]
    · have hne : (x == r) = false := beq_false_of_ne hxr
      have her : (x :: xs).erase r = x :: xs.erase r := by simp [hne]
      rw [her]
      exact List.nodup_cons.mpr ⟨fun h => hnot (list_mem_of_mem_erase xs x r h), list_nodup_erase xs r hnd_xs⟩

/-- Exact top-`m` sublist pigeonhole theorem:
    for every nodup list `U` and every `m <= U.length`, there exists a nodup sublist
    `S ⊆ U` of length `m` such that `m * listSum w U <= U.length * listSum w S`. -/
theorem list_top_m_pigeonhole (w : Nat → Nat) :
    ∀ m (U : List Nat), U.Nodup → m <= U.length →
      ∃ S : List Nat, S.Nodup ∧ S.length = m ∧ (∀ r ∈ S, r ∈ U) ∧ m * listSum w U <= U.length * listSum w S
  | 0, U, _, _ => ⟨[], List.nodup_nil, rfl, fun _ h => by simp at h, by simp [listSum]⟩
  | m + 1, U, hnd, hlen => by
    match list_exists_ge_avg w U (by omega) with
    | ⟨rmax, hrmax_mem, hrmax_ge⟩ =>
      let U' := U.erase rmax
      have hlen' : U'.length + 1 = U.length := list_length_erase_of_mem U rmax hrmax_mem
      have hsum' : listSum w U = w rmax + listSum w U' := listSum_erase_eq w U rmax hrmax_mem
      by_cases hL1 : U.length = 1
      · have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨[rmax], by simp, rfl, fun r hr => ?_, ?_⟩
        · simp at hr
          subst hr
          exact hrmax_mem
        · simp only [listSum, Nat.add_zero, Nat.zero_add, Nat.one_mul]
          exact hrmax_ge
      · match list_top_m_pigeonhole w m U' (list_nodup_erase U rmax hnd) (by omega) with
        | ⟨S', hndS', hlenS', hsubS', havgS'⟩ =>
          have hnot_in : rmax ∉ S' := fun hin => list_not_mem_erase_of_nodup U rmax hnd (hsubS' rmax hin)
          refine ⟨rmax :: S', List.nodup_cons.mpr ⟨hnot_in, hndS'⟩, by simp [hlenS'], ?_, ?_⟩
          · intro r hr
            match List.mem_cons.mp hr with
            | Or.inl he =>
              subst he
              exact hrmax_mem
            | Or.inr htl =>
              exact list_mem_of_mem_erase U r rmax (hsubS' r htl)
          · simp only [listSum]
            let L := U.length
            let W := listSum w U
            let W' := listSum w U'
            let x := w rmax
            let Y := listSum w S'
            have hLm1_pos : 0 < L - 1 := by omega
            have h1 : m * W' <= (L - 1) * Y := by
              have he : U'.length = L - 1 := by omega
              rw [he] at havgS'
              exact havgS'
            have hstep : (L - 1) * ((m + 1) * W) <= (L - 1) * (L * (x + Y)) := by
              let k := L - 1 - m
              have hL1eq : L - 1 = k + m := by omega
              have hLeq : L = k + m + 1 := by omega
              have hW : W = x + W' := hsum'
              have hA : L * (m * W') <= L * ((L - 1) * Y) := Nat.mul_le_mul_left L h1
              have hB : k * W <= k * (L * x) := Nat.mul_le_mul_left k hrmax_ge
              have hlhs : (L - 1) * ((m + 1) * W) = k * W + L * (m * W') + L * (m * x) := by
                rw [hL1eq, hLeq, hW]
                grind
              have hrhs : (L - 1) * (L * (x + Y)) = k * (L * x) + L * ((L - 1) * Y) + L * (m * x) := by
                rw [hL1eq]
                grind
              omega
            exact Nat.le_of_mul_le_mul_left hstep hLm1_pos

/-! ### Part 2: Base-`(2 * M + 1)` Box Embedding, Cardinality & Zero-Carry Midpoint Linearity -/

def getDig (b x i : Nat) : Nat := (x / b ^ i) % b

def inBox (M : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % (2 * M + 1) <= M) && inBox M d (x / (2 * M + 1))

def digitNormSq (M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x =>
    let r := x % (2 * M + 1)
    r * r + digitNormSq M d (x / (2 * M + 1))

theorem inBox_iff (M : Nat) :
    ∀ d x, inBox M d x = true ↔ x < (2 * M + 1) ^ d ∧ ∀ i, i < d → getDig (2 * M + 1) x i <= M
  | 0, x => by
    simp only [inBox, Nat.pow_zero, decide_eq_true_eq]
    constructor
    · intro h0
      subst h0
      exact ⟨by omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro ⟨hlt, _⟩
      omega
  | d + 1, x => by
    have hb : 0 < 2 * M + 1 := by omega
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
    rw [inBox_iff M d (x / (2 * M + 1))]
    have hsh : ∀ i, getDig (2 * M + 1) x (i + 1) = getDig (2 * M + 1) (x / (2 * M + 1)) i := fun i => by
      unfold getDig
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hdiv_lt : x / (2 * M + 1) < (2 * M + 1) ^ d ↔ x < (2 * M + 1) ^ (d + 1) := by
      rw [Nat.pow_succ]
      exact Nat.div_lt_iff_lt_mul hb
    constructor
    · intro ⟨h0, hlt, hall⟩
      refine ⟨hdiv_lt.mp hlt, fun i hi => ?_⟩
      cases i with
      | zero =>
        unfold getDig
        simp only [Nat.pow_zero, Nat.div_one]
        exact h0
      | succ r =>
        rw [hsh r]
        exact hall r (by omega)
    · intro ⟨hlt, hall⟩
      refine ⟨?_, hdiv_lt.mpr hlt, fun i hi => ?_⟩
      · have h0 := hall 0 (Nat.zero_lt_succ d)
        unfold getDig at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        exact h0
      · rw [← hsh i]
        exact hall (i + 1) (by omega)

theorem inBox_card (M : Nat) :
    ∀ d, natFinSum (fun x => if inBox M d x then 1 else 0) ((2 * M + 1) ^ d) = (M + 1) ^ d
  | 0 => by simp [natFinSum, inBox]
  | d + 1 => by
    have hb : 0 < 2 * M + 1 := by omega
    rw [Nat.pow_succ, Nat.mul_comm ((2 * M + 1) ^ d) (2 * M + 1), natFinSum_base_split (2 * M + 1) hb]
    have h1 : ∀ r, r < 2 * M + 1 →
        natFinSum (fun q => if inBox M (d + 1) (r + (2 * M + 1) * q) then 1 else 0) ((2 * M + 1) ^ d) =
        (if decide (r <= M) then 1 else 0) * (M + 1) ^ d := by
      intro r hr
      have hcon : ∀ q, q < (2 * M + 1) ^ d →
          (if inBox M (d + 1) (r + (2 * M + 1) * q) then 1 else 0) =
          (if decide (r <= M) then 1 else 0) * (if inBox M d q then 1 else 0) := by
        intro q _
        have hm : (r + (2 * M + 1) * q) % (2 * M + 1) = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + (2 * M + 1) * q) / (2 * M + 1) = q := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
        have hib : inBox M (d + 1) (r + (2 * M + 1) * q) = (decide (r <= M) && inBox M d q) := by
          simp only [inBox]
          rw [hm, hd]
        rw [hib]
        cases decide (r <= M) <;> cases inBox M d q <;> simp
      rw [natFinSum_congr ((2 * M + 1) ^ d) hcon, natFinSum_mul_left, inBox_card M d]
    rw [natFinSum_congr (2 * M + 1) h1, natFinSum_mul_right]
    have hcnt : natFinSum (fun r => if decide (r <= M) then 1 else 0) (2 * M + 1) = M + 1 := by
      have hsp : ∀ a b, natFinSum (fun r => if decide (r <= M) then 1 else 0) (a + b) =
                        natFinSum (fun r => if decide (r <= M) then 1 else 0) a +
                        natFinSum (fun i => if decide (a + i <= M) then 1 else 0) b := by
        intro a b
        induction b with
        | zero => simp [natFinSum]
        | succ q ih =>
          have he : a + (q + 1) = (a + q) + 1 := by omega
          rw [he]
          simp only [natFinSum]
          rw [ih]
          omega
      have he : 2 * M + 1 = (M + 1) + M := by omega
      rw [he, hsp (M + 1) M]
      have hA : natFinSum (fun r => if decide (r <= M) then 1 else 0) (M + 1) = M + 1 := by
        calc natFinSum (fun r => if decide (r <= M) then 1 else 0) (M + 1)
            = natFinSum (fun _ => 1) (M + 1) := natFinSum_congr (M + 1) (fun r hr => by
                have hle : r <= M := by omega
                simp [hle])
          _ = (M + 1) * 1 := natFinSum_const 1 (M + 1)
          _ = M + 1 := Nat.mul_one _
      have hB : natFinSum (fun i => if decide (M + 1 + i <= M) then 1 else 0) M = 0 := by
        calc natFinSum (fun i => if decide (M + 1 + i <= M) then 1 else 0) M
            = natFinSum (fun _ => 0) M := natFinSum_congr M (fun i _ => by
                have hnot : ¬(M + 1 + i <= M) := by omega
                simp [hnot])
          _ = 0 := natFinSum_zero M
      rw [hA, hB, Nat.add_zero]
    rw [hcnt, Nat.pow_succ, Nat.mul_comm]

theorem digitNormSq_eq_natFinSum (M : Nat) :
    ∀ d x, digitNormSq M d x = natFinSum (fun i => getDig (2 * M + 1) x i * getDig (2 * M + 1) x i) d
  | 0, _ => rfl
  | d + 1, x => by
    simp only [digitNormSq]
    rw [digitNormSq_eq_natFinSum M d (x / (2 * M + 1))]
    have hsh : ∀ k, natFinSum (fun i => getDig (2 * M + 1) x i * getDig (2 * M + 1) x i) (k + 1) =
                    (x % (2 * M + 1)) * (x % (2 * M + 1)) +
                    natFinSum (fun i => getDig (2 * M + 1) (x / (2 * M + 1)) i * getDig (2 * M + 1) (x / (2 * M + 1)) i) k := by
      intro k
      induction k with
      | zero => simp [natFinSum, getDig]
      | succ q ih =>
        change natFinSum (fun i => getDig (2 * M + 1) x i * getDig (2 * M + 1) x i) (q + 1) +
               getDig (2 * M + 1) x (q + 1) * getDig (2 * M + 1) x (q + 1) =
               x % (2 * M + 1) * (x % (2 * M + 1)) +
               (natFinSum (fun i => getDig (2 * M + 1) (x / (2 * M + 1)) i * getDig (2 * M + 1) (x / (2 * M + 1)) i) q +
                getDig (2 * M + 1) (x / (2 * M + 1)) q * getDig (2 * M + 1) (x / (2 * M + 1)) q)
        rw [ih]
        have hs : getDig (2 * M + 1) x (q + 1) = getDig (2 * M + 1) (x / (2 * M + 1)) q := by
          unfold getDig
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hs]
        omega
    rw [hsh d]

theorem digitNormSq_le_of_inBox (M : Nat) :
    ∀ d x, inBox M d x = true → digitNormSq M d x <= d * (M * M)
  | 0, _, _ => by simp [digitNormSq]
  | d + 1, x, hx => by
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [digitNormSq]
    have hsq := Nat.mul_le_mul hx.1 hx.1
    have ih := digitNormSq_le_of_inBox M d (x / (2 * M + 1)) hx.2
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Zero-carry digitwise midpoint linearity for base `b = 2 * M + 1`. -/
theorem behrend_nocarry_mid_eq (M : Nat) :
    ∀ d u v w, inBox M d u = true → inBox M d v = true → inBox M d w = true →
      u + w = 2 * v → ∀ i, i < d → getDig (2 * M + 1) u i + getDig (2 * M + 1) w i = 2 * getDig (2 * M + 1) v i
  | 0, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, u, v, w, hu, hv, hw, heq, i, hi => by
    have hb : 0 < 2 * M + 1 := by omega
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hu hv hw
    have hmod_eq : u % (2 * M + 1) + w % (2 * M + 1) = 2 * (v % (2 * M + 1)) := by
      have h1 : (u + w) % (2 * M + 1) = (2 * v) % (2 * M + 1) := congrArg (· % (2 * M + 1)) heq
      rw [Nat.add_mod, Nat.mul_mod] at h1
      have hlt1 : u % (2 * M + 1) + w % (2 * M + 1) < 2 * M + 1 := by omega
      have hlt2 : 2 * (v % (2 * M + 1)) < 2 * M + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt1] at h1
      by_cases hM0 : M = 0
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * M + 1), Nat.mod_eq_of_lt hlt2] at h1
        exact h1
    have hdiv_eq : u / (2 * M + 1) + w / (2 * M + 1) = 2 * (v / (2 * M + 1)) := by
      have du := Nat.div_add_mod u (2 * M + 1)
      have dv := Nat.div_add_mod v (2 * M + 1)
      have dw := Nat.div_add_mod w (2 * M + 1)
      have hmul : (2 * M + 1) * (u / (2 * M + 1) + w / (2 * M + 1)) = (2 * M + 1) * (2 * (v / (2 * M + 1))) := by
        grind
      exact Nat.eq_of_mul_eq_mul_left hb hmul
    cases i with
    | zero =>
      unfold getDig
      simp only [Nat.pow_zero, Nat.div_one]
      exact hmod_eq
    | succ r =>
      have hsh : ∀ z j, getDig (2 * M + 1) z (j + 1) = getDig (2 * M + 1) (z / (2 * M + 1)) j := fun z j => by
        unfold getDig
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hsh u r, hsh v r, hsh w r]
      exact behrend_nocarry_mid_eq M d (u / (2 * M + 1)) (v / (2 * M + 1)) (w / (2 * M + 1)) hu.2 hv.2 hw.2 hdiv_eq r (by omega)

/-! ### Part 3: Universal `m`-Sphere Integer `(2 * m + 1)`-AP-Freeness & Exact Lower Bounds -/

def IsKAPFreeNat (k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x step, 0 < step → (∀ j, j < k → A (x + j * step) = true) → False

def rankinSet (d M : Nat) (S : List Nat) (x : Nat) : Bool :=
  inBox M d x && S.elem (digitNormSq M d x)

def behrendSet (d M R : Nat) (x : Nat) : Bool :=
  rankinSet d M [R] x

theorem rankinSet_lt_pow (d M : Nat) (S : List Nat) (x : Nat) (hx : rankinSet d M S x = true) :
    x < (2 * M + 1) ^ d :=
  ((inBox_iff M d x).mp ((Bool.and_eq_true _ _).mp hx).1).1

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  match Int.le_total 0 x with
  | Or.inl h =>
    have hp : 1 <= x := by omega
    have hmul := Int.mul_le_mul hp hp (by omega) (by omega)
    omega
  | Or.inr h =>
    have hn : 1 <= -x := by omega
    have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
    have hre : (-x) * (-x) = x * x := by grind
    omega

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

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

theorem strict_parabola_at_most_2_hits (c b s j1 j2 j3 : Int) (hs : 0 < s)
    (h12 : j1 < j2) (h23 : j2 < j3)
    (heq1 : c + b * j1 + s * (j1 * j1) = c + b * j2 + s * (j2 * j2))
    (heq2 : c + b * j2 + s * (j2 * j2) = c + b * j3 + s * (j3 * j3)) : False := by
  have hd1 : (j2 - j1) * (b + s * (j1 + j2)) = 0 := by grind
  have hd2 : (j3 - j2) * (b + s * (j2 + j3)) = 0 := by grind
  have hlin1 : b + s * (j1 + j2) = 0 := by
    by_cases h0 : b + s * (j1 + j2) = 0
    · exact h0
    · exfalso
      match Int.lt_or_gt_of_ne h0 with
      | Or.inl hneg =>
        have hmul := Int.mul_neg_of_pos_of_neg (by omega : 0 < j2 - j1) hneg
        omega
      | Or.inr hpos =>
        have hmul := Int.mul_pos (by omega : 0 < j2 - j1) hpos
        omega
  have hlin2 : b + s * (j2 + j3) = 0 := by
    by_cases h0 : b + s * (j2 + j3) = 0
    · exact h0
    · exfalso
      match Int.lt_or_gt_of_ne h0 with
      | Or.inl hneg =>
        have hmul := Int.mul_neg_of_pos_of_neg (by omega : 0 < j3 - j2) hneg
        omega
      | Or.inr hpos =>
        have hmul := Int.mul_pos (by omega : 0 < j3 - j2) hpos
        omega
  have hsub : s * (j3 - j1) = 0 := by grind
  have hpos := Int.mul_pos hs (by omega : 0 < j3 - j1)
  omega

theorem list_pigeonhole_3hit_nat (f : Nat → Nat) :
    ∀ (S : List Nat) (L : List Nat),
      L.Nodup → (∀ j ∈ L, f j ∈ S) → 2 * S.length + 1 <= L.length →
      ∃ j1 j2 j3, j1 ∈ L ∧ j2 ∈ L ∧ j3 ∈ L ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 ∧ f j1 = f j2 ∧ f j2 = f j3 := by
  intro S
  induction S with
  | nil =>
    intro L _ hmem hlen
    cases L with
    | nil => simp at hlen
    | cons x xs =>
      have hx := hmem x (List.mem_cons_self ..)
      simp at hx
  | cons r rs ih =>
    intro L hnd hmem hlen
    let Lhit  := L.filter (fun j => decide (f j = r))
    let Lrest := L.filter (fun j => decide (f j ≠ r))
    have hpart_gen : ∀ xs : List Nat,
        (xs.filter (fun j => decide (f j = r))).length +
        (xs.filter (fun j => decide (f j ≠ r))).length = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.filter_cons, List.length_cons]
        by_cases heq : f hd = r
        · simp [heq] at iht ⊢
          omega
        · simp [heq] at iht ⊢
          omega
    have hpart : Lhit.length + Lrest.length = L.length := hpart_gen L
    by_cases h3 : 3 <= Lhit.length
    · have hnd_hit : Lhit.Nodup := hnd.filter _
      cases hL : Lhit with
      | nil => simp [hL] at h3
      | cons a tl1 =>
        cases tl1 with
        | nil => simp [hL] at h3
        | cons b tl2 =>
          cases tl2 with
          | nil => simp [hL] at h3
          | cons c rest =>
            rw [hL] at hnd_hit
            have hnd1 := List.nodup_cons.mp hnd_hit
            have hnd2 := List.nodup_cons.mp hnd1.2
            have pa := List.mem_filter.mp (hL.symm ▸ List.mem_cons_self ..)
            have pb := List.mem_filter.mp (hL.symm ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
            have pc := List.mem_filter.mp (hL.symm ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
            have hab : a ≠ b := fun h => hnd1.1 (h ▸ List.mem_cons_self ..)
            have hac : a ≠ c := fun h => hnd1.1 (h ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
            have hbc : b ≠ c := fun h => hnd2.1 (h ▸ List.mem_cons_self ..)
            have hfa : f a = r := of_decide_eq_true pa.2
            have hfb : f b = r := of_decide_eq_true pb.2
            have hfc : f c = r := of_decide_eq_true pc.2
            exact ⟨a, b, c, pa.1, pb.1, pc.1, hab, hac, hbc, by rw [hfa, hfb], by rw [hfb, hfc]⟩
    · have hrest_len : 2 * rs.length + 1 <= Lrest.length := by
        simp only [List.length_cons] at hlen
        omega
      have hrest_mem : ∀ j ∈ Lrest, f j ∈ rs := by
        intro j hj
        have hp := List.mem_filter.mp hj
        have hne : f j ≠ r := of_decide_eq_true hp.2
        match List.mem_cons.mp (hmem j hp.1) with
        | Or.inl heq => exact absurd heq hne
        | Or.inr hin => exact hin
      match ih Lrest (hnd.filter _) hrest_mem hrest_len with
      | ⟨j1, j2, j3, m1, m2, m3, n12, n13, n23, e1, e2⟩ =>
        exact ⟨j1, j2, j3, (List.mem_filter.mp m1).1, (List.mem_filter.mp m2).1, (List.mem_filter.mp m3).1, n12, n13, n23, e1, e2⟩

/-- Universal `m`-sphere integer `(2 * m + 1)`-AP-freeness on `{0 .. (2 * M + 1) ^ d - 1}`. -/
theorem rankin_integer_kAP_free (d M m : Nat) (hm : 1 <= m) (S : List Nat) (hS : S.length <= m) :
    IsKAPFreeNat (2 * m + 1) (rankinSet d M S) := by
  intro x step hstep hall
  have hbox : ∀ j, j < 2 * m + 1 → inBox M d (x + j * step) = true :=
    fun j hj => ((Bool.and_eq_true _ _).mp (hall j hj)).1
  have hrad : ∀ j, j < 2 * m + 1 → digitNormSq M d (x + j * step) ∈ S :=
    fun j hj => by
      have hel := ((Bool.and_eq_true _ _).mp (hall j hj)).2
      simpa using hel
  let vx : Nat → Int := fun i => (getDig (2 * M + 1) x i : Int)
  let vh : Nat → Int := fun i => (getDig (2 * M + 1) (x + step) i : Int) - (getDig (2 * M + 1) x i : Int)
  have hdiff : ∀ i, i < d → ∀ s, s + 1 < 2 * m + 1 →
      (getDig (2 * M + 1) (x + (s + 1) * step) i : Int) - (getDig (2 * M + 1) (x + s * step) i : Int) = vh i := by
    intro i hi s
    induction s with
    | zero =>
      intro _
      unfold vh
      simp
    | succ t iht =>
      intro ht
      have hmid := behrend_nocarry_mid_eq M d (x + t * step) (x + (t + 1) * step) (x + (t + 1 + 1) * step)
        (hbox t (by omega)) (hbox (t + 1) (by omega)) (hbox (t + 1 + 1) (by omega)) (by grind) i hi
      have hmidi : (getDig (2 * M + 1) (x + t * step) i : Int) + (getDig (2 * M + 1) (x + (t + 1 + 1) * step) i : Int) =
                   2 * (getDig (2 * M + 1) (x + (t + 1) * step) i : Int) := by
        have hc := congrArg (fun n : Nat => (n : Int)) hmid
        simp only [Int.natCast_add, Int.natCast_mul] at hc
        exact hc
      have hprev := iht (by omega)
      omega
  have hlin : ∀ i, i < d → ∀ j, j < 2 * m + 1 →
      (getDig (2 * M + 1) (x + j * step) i : Int) = vx i + (j : Int) * vh i := by
    intro i hi j
    induction j with
    | zero =>
      intro _
      unfold vx
      simp
    | succ r ihr =>
      intro hr
      have h1 := ihr (by omega)
      have hd := hdiff i hi r hr
      have hr_cast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hr_cast]
      grind
  have hnz : ∃ i0, i0 < d ∧ vh i0 ≠ 0 := by
    by_cases hex : ∃ i0, i0 < d ∧ vh i0 ≠ 0
    · exact hex
    · exfalso
      have heq_all : ∀ i, i < d → getDig (2 * M + 1) x i = getDig (2 * M + 1) (x + step) i := by
        intro i hi
        by_cases h : getDig (2 * M + 1) x i = getDig (2 * M + 1) (x + step) i
        · exact h
        · exfalso
          exact hex ⟨i, hi, by unfold vh; omega⟩
      have hext : ∀ q a c, a < (2 * M + 1) ^ q → c < (2 * M + 1) ^ q →
          (∀ i, i < q → getDig (2 * M + 1) a i = getDig (2 * M + 1) c i) → a = c := by
        intro q
        induction q with
        | zero =>
          intro a c ha hc _
          simp at ha hc
          omega
        | succ r ihr =>
          intro a c ha hc hdig
          have hb : 0 < 2 * M + 1 := by omega
          have h0 := hdig 0 (Nat.zero_lt_succ r)
          unfold getDig at h0
          simp only [Nat.pow_zero, Nat.div_one] at h0
          have hsh : ∀ z j, getDig (2 * M + 1) z (j + 1) = getDig (2 * M + 1) (z / (2 * M + 1)) j := fun z j => by
            unfold getDig
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hlt_d : ∀ z, z < (2 * M + 1) ^ (r + 1) → z / (2 * M + 1) < (2 * M + 1) ^ r := fun z hz => by
            rw [Nat.pow_succ] at hz
            exact (Nat.div_lt_iff_lt_mul hb).mpr hz
          have hdiv := ihr (a / (2 * M + 1)) (c / (2 * M + 1)) (hlt_d a ha) (hlt_d c hc)
            (fun j hj => by
              rw [← hsh a j, ← hsh c j]
              exact hdig (j + 1) (by omega))
          have da := Nat.div_add_mod a (2 * M + 1)
          have dc := Nat.div_add_mod c (2 * M + 1)
          rw [hdiv, h0] at da
          omega
      have hx0 : x < (2 * M + 1) ^ d := by
        have hb0 := hbox 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at hb0
        exact ((inBox_iff M d x).mp hb0).1
      have hx1 : x + step < (2 * M + 1) ^ d := by
        have hb1 := hbox 1 (by omega)
        simp only [Nat.one_mul] at hb1
        exact ((inBox_iff M d (x + step)).mp hb1).1
      have heq_x := hext d x (x + step) hx0 hx1 heq_all
      omega
  let q : Nat → Nat := fun j => digitNormSq M d (x + j * step)
  have hmem : ∀ j ∈ List.range (2 * m + 1), q j ∈ S := fun j hj => hrad j (List.mem_range.mp hj)
  have hlen : 2 * S.length + 1 <= (List.range (2 * m + 1)).length := by
    simp
    omega
  have hquad : ∀ j, j < 2 * m + 1 →
      (q j : Int) = intFinSum (fun i => vx i * vx i) d + (2 * intFinSum (fun i => vx i * vh i) d) * (j : Int) +
                    intFinSum (fun i => vh i * vh i) d * ((j : Int) * (j : Int)) := by
    intro j hj
    unfold q
    rw [digitNormSq_eq_natFinSum]
    have hcast : ∀ (g : Nat → Nat) k, (natFinSum g k : Int) = intFinSum (fun i => (g i : Int)) k := by
      intro g k
      induction k with
      | zero => rfl
      | succ r ihr => simp only [natFinSum, intFinSum, Int.natCast_add, ihr]
    rw [hcast]
    rw [Int.mul_comm (2 * intFinSum (fun i => vx i * vh i) d) (j : Int)]
    rw [Int.mul_comm (intFinSum (fun i => vh i * vh i) d) ((j : Int) * (j : Int))]
    rw [← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_add, ← intFinSum_add]
    apply intFinSum_congr d
    intro i hi
    have hli := hlin i hi j hj
    have hmul : ((getDig (2 * M + 1) (x + j * step) i * getDig (2 * M + 1) (x + j * step) i : Nat) : Int) =
                (getDig (2 * M + 1) (x + j * step) i : Int) * (getDig (2 * M + 1) (x + j * step) i : Int) :=
      Int.natCast_mul _ _
    rw [hmul, hli]
    grind
  have hs_pos : 0 < intFinSum (fun i => vh i * vh i) d := by
    have hnn_all : ∀ k, 0 <= intFinSum (fun i => vh i * vh i) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ t iht =>
        simp only [intFinSum]
        have hsq := int_sq_nonneg (vh t)
        omega
    have hpos_all : ∀ k i0, i0 < k → vh i0 ≠ 0 → 0 < intFinSum (fun i => vh i * vh i) k := by
      intro k
      induction k with
      | zero =>
        intro i0 hi0 _
        omega
      | succ r ihr =>
        intro i0 hi0 hne
        simp only [intFinSum]
        by_cases heq : i0 = r
        · subst heq
          have hnn := hnn_all i0
          have hpos := int_sq_pos_of_ne_zero hne
          omega
        · have hprev := ihr i0 (by omega) hne
          have hsq := int_sq_nonneg (vh r)
          omega
    match hnz with
    | ⟨i0, hi0, hne⟩ => exact hpos_all d i0 hi0 hne
  match list_pigeonhole_3hit_nat q S (List.range (2 * m + 1)) List.nodup_range hmem hlen with
  | ⟨a, b, c, ma, mb, mc, nab, nac, nbc, e1, e2⟩ =>
    have ha := List.mem_range.mp ma
    have hb := List.mem_range.mp mb
    have hc := List.mem_range.mp mc
    have hcontra : ∀ u v w : Nat, u < 2 * m + 1 → v < 2 * m + 1 → w < 2 * m + 1 →
        u < v → v < w → q u = q v → q v = q w → False := by
      intro u v w hu hv hw huv hvw eq1 eq2
      have eq1i : (q u : Int) = (q v : Int) := congrArg (fun n : Nat => (n : Int)) eq1
      have eq2i : (q v : Int) = (q w : Int) := congrArg (fun n : Nat => (n : Int)) eq2
      rw [hquad u hu, hquad v hv] at eq1i
      rw [hquad v hv, hquad w hw] at eq2i
      exact strict_parabola_at_most_2_hits
        (intFinSum (fun i => vx i * vx i) d)
        (2 * intFinSum (fun i => vx i * vh i) d)
        (intFinSum (fun i => vh i * vh i) d)
        (u : Int) (v : Int) (w : Int) hs_pos (by omega) (by omega) eq1i eq2i
    by_cases hab : a < b
    · by_cases hbc : b < c
      · exact hcontra a b c ha hb hc hab hbc e1 e2
      · by_cases hac : a < c
        · exact hcontra a c b ha hc hb hac (by omega) (by rw [e1, e2]) e2.symm
        · exact hcontra c a b hc ha hb (by omega) hab (by rw [← e2, ← e1]) e1
    · by_cases hac : a < c
      · exact hcontra b a c hb ha hc (by omega) hac e1.symm (by rw [e1, e2])
      · by_cases hbc : b < c
        · exact hcontra b c a hb hc ha hbc (by omega) e2 (by rw [← e2, ← e1])
        · exact hcontra c b a hc hb ha (by omega) (by omega) e2.symm e1.symm

theorem behrendSet_3AP_free (d M R : Nat) : IsKAPFreeNat 3 (behrendSet d M R) :=
  rankin_integer_kAP_free d M 1 (Nat.le_refl 1) [R] (Nat.le_refl 1)

def sphereSliceCard (d M R : Nat) : Nat :=
  natFinSum (fun x => if inBox M d x && decide (digitNormSq M d x = R) then 1 else 0) ((2 * M + 1) ^ d)

theorem rankinSet_card_eq_listSum (d M : Nat) :
    ∀ S : List Nat, S.Nodup →
      natFinSum (fun x => if rankinSet d M S x then 1 else 0) ((2 * M + 1) ^ d) = listSum (sphereSliceCard d M) S
  | [], _ => by
    unfold rankinSet
    simp [listSum, natFinSum_zero]
  | r :: rs, hnd => by
    have ⟨hnot, hnd_rs⟩ := List.nodup_cons.mp hnd
    have ih := rankinSet_card_eq_listSum d M rs hnd_rs
    simp only [listSum]
    rw [← ih]
    unfold sphereSliceCard
    rw [← natFinSum_add]
    apply natFinSum_congr ((2 * M + 1) ^ d)
    intro x _
    unfold rankinSet
    cases hbx : inBox M d x
    · simp
    · simp only [Bool.true_and]
      by_cases heq : digitNormSq M d x = r
      · subst heq
        simp [hnot]
      · simp [heq]

theorem sphereSliceCard_total_sum (d M : Nat) :
    listSum (sphereSliceCard d M) (List.range (d * (M * M) + 1)) = (M + 1) ^ d := by
  rw [← rankinSet_card_eq_listSum d M (List.range (d * (M * M) + 1)) List.nodup_range, ← inBox_card M d]
  apply natFinSum_congr ((2 * M + 1) ^ d)
  intro x _
  unfold rankinSet
  cases hbx : inBox M d x
  · simp
  · have hle := digitNormSq_le_of_inBox M d x hbx
    have hlt : digitNormSq M d x < d * (M * M) + 1 := Nat.lt_succ_of_le hle
    simp [hlt]

/-- Exact universal `m`-sphere integer `(2 * m + 1)`-AP-free lower bound:
    for every `m >= 1, d, M : Nat` with `m <= d * M ^ 2 + 1`, there exists an explicit
    `(2 * m + 1)`-AP-free subset `A ⊆ {0 .. (2 * M + 1) ^ d - 1}` satisfying
    `m * (M + 1) ^ d <= (d * M ^ 2 + 1) * |A|`. -/
theorem s5_rankin_m_sphere_integer_lower_bound (m d M : Nat) (hm : 1 <= m) (hmd : m <= d * (M * M) + 1) :
    ∃ A : Nat → Bool,
      IsKAPFreeNat (2 * m + 1) A ∧
      m * (M + 1) ^ d <= (d * (M * M) + 1) * natFinSum (fun x => if A x then 1 else 0) ((2 * M + 1) ^ d) := by
  have hlen : m <= (List.range (d * (M * M) + 1)).length := by
    simp
    exact hmd
  match list_top_m_pigeonhole (sphereSliceCard d M) m (List.range (d * (M * M) + 1)) List.nodup_range hlen with
  | ⟨S, hndS, hlenS, _, havg⟩ =>
    rw [sphereSliceCard_total_sum, List.length_range] at havg
    refine ⟨rankinSet d M S, rankin_integer_kAP_free d M m hm S (by omega), ?_⟩
    rw [rankinSet_card_eq_listSum d M S hndS]
    exact havg

/-- Exact end-to-end Behrend 3-AP-free integer lower bound:
    for every `d, M : Nat`, there exists an explicit 3-AP-free subset
    `A ⊆ {0 .. (2 * M + 1) ^ d - 1}` satisfying `(M + 1) ^ d <= (d * M ^ 2 + 1) * |A|`. -/
theorem s5_behrend_exact_integer_lower_bound (d M : Nat) :
    ∃ A : Nat → Bool,
      IsKAPFreeNat 3 A ∧
      (M + 1) ^ d <= (d * (M * M) + 1) * natFinSum (fun x => if A x then 1 else 0) ((2 * M + 1) ^ d) := by
  match s5_rankin_m_sphere_integer_lower_bound 1 d M (by omega) (by omega) with
  | ⟨A, hfree, hcard⟩ =>
    simp only [Nat.one_mul] at hcard
    exact ⟨A, hfree, hcard⟩

end Erdos142.S5Erdos142BehrendCrown
