set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M115 — Non-Convex 2D-Block No-Carry Product Lift, `W17`/`W20` Supermultiplicative Families, and Fixed-Base Product Ceiling

- **Original atlas filename:** `S5_NonConvex_2DSupermult_BehrendCrossoverCore.lean`
- **Namespace:** `Erdos142.S5NonConvex2DSupermult`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to two tactic/API issues: (1) a call to the Mathlib-only lemma
`List.nodup_map_iff_inj_on` inside `lift2D_nodup`, and (2) an unguided `Nat.mul_comm`
inside `s5_nocarry_2d_block_3ap_free_lift` that commuted the LHS product instead of
the RHS power expansion. No mathematical defects were found in any of the 14 original
theorem statements. All 14 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core (replacing all `grind` calls with explicit
`Nat` algebra; axioms strictly within `[Classical.choice, Quot.sound, propext]`),
accompanied by 7 supplementary theorems:
- `list_nodup_map_of_inj` (zero-Mathlib helper replacing `List.nodup_map_iff_inj_on`),
- `r3_of_7_le_4`, `r3_of_6_le_4`, and `r3_of_6_and_7_attained_4` (formally establishing
  `r_3(6) = r_3(7) = 4`, so `r_3(6)^2 = r_3(7)^2 = 16 < 17 < 20` inside the Lean kernel
  rather than leaving it as a docstring remark),
- `s5_fixed_base_product_crossover_exists` (explicit unconditional crossover `r = D * K + 1`
  proving `D * K ^ r < B ^ r` for every `K < B` and `D`),
- `s5_fixed_base_ratio_strict_decay` (cleared-denominator strict decay
  `K ^ (r + 1) * B ^ r < K ^ r * B ^ (r + 1)` for `1 <= K < B`, clarifying a minor
  typo in the original draft's comment on Theorem 4), and
- `nonvacuity_s5_fixed_base_product_ceiling_vs_behrend` (concrete non-vacuity on
  `(K, B, D, r) = (17, 121, 7, 1)` and `(20, 169, 8, 1)`).

**Exact formal boundary:** This module machine-checks:
1. The universal 2D-block no-carry base-`b^2` product lift
   (`s5_nocarry_2d_block_3ap_free_lift`): for every `M, b` with `2 * M < b`, every
   distinct 3-AP-free 2D block `S ⊆ {0 .. M}^2`, and every `r : Nat`, `lift2D b S r` is
   `Nodup`, has length `S.length ^ r`, lies strictly below `(b * b) ^ r`, and is 3-AP-free.
2. Pure-kernel verification (via `decide`, zero `native_decide`) of the concrete 2D
   non-Cartesian blocks `W17 ⊆ {0 .. 5}^2` (`|W17| = 17`, lifted in base `121`) and
   `W20 ⊆ {0 .. 6}^2` (`|W20| = 20`, lifted in base `169`), together with the exact
   1D upper/lower bounds `r_3(6) = r_3(7) = 4` and exponential domination
   `16 ^ r < 17 ^ r < 20 ^ r` and `4 ^ r * 20 ^ r = 5 ^ r * 16 ^ r` for all `r >= 1`.
3. Fixed-base integer ceiling persistence (`s5_fixed_base_product_ceiling_vs_behrend`)
   and explicit crossover existence (`r = D * K + 1`) for any `K < B` and fixed integer
   penalty `D`. Behrend's sphere construction itself and `r`-dependent sub-exponential
   penalties `D(r)` are external to this Lean file.
-/

namespace Erdos142.S5NonConvex2DSupermult

/-! ### Part 1: Exact `Nat` 3-AP-Free Definitions & Universal 2D-Block No-Carry Lift -/

def is3APFreeList (L : List Nat) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a + c = 2 * b → a = c

def is3APFree2D (S : List (Nat × Nat)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ w ∈ S,
    p.1 + w.1 = 2 * q.1 → p.2 + w.2 = 2 * q.2 → p = w

def encode2D (b : Nat) (p : Nat × Nat) : Nat := p.1 + b * p.2

theorem encode2D_lt (M b : Nat) (hMb : M < b) (p : Nat × Nat) (h1 : p.1 <= M) (h2 : p.2 <= M) :
    encode2D b p < b * b := by
  unfold encode2D
  have hlt1 : p.1 < b := by omega
  have hle2 : p.2 + 1 <= b := by omega
  have hm := Nat.mul_le_mul_left b hle2
  rw [Nat.mul_succ] at hm
  omega

theorem encode2D_inj (M b : Nat) (hMb : M < b) (p q : Nat × Nat)
    (hp1 : p.1 <= M) (hq1 : q.1 <= M) (heq : encode2D b p = encode2D b q) : p = q := by
  unfold encode2D at heq
  have hb_pos : 0 < b := by omega
  have h1 : p.1 = q.1 := by
    have hm1 : (p.1 + b * p.2) % b = p.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (q.1 + b * q.2) % b = q.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← hm1, heq, hm2]
  have h2 : p.2 = q.2 := by
    have hd1 : (p.1 + b * p.2) / b = p.2 := by
      rw [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hd2 : (q.1 + b * q.2) / b = q.2 := by
      rw [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [← hd1, heq, hd2]
  cases p
  cases q
  simp only at h1 h2
  subst h1
  subst h2
  rfl

/-- No-Carry 1-Block 2D Digit Decoding (`2 * M < b`):
    `encode2D b p + encode2D b w = 2 * encode2D b q` implies BOTH coordinates form a 3-AP! -/
theorem encode2D_nocarry_3ap (M b : Nat) (h2M : 2 * M < b) (p q w : Nat × Nat)
    (hp1 : p.1 <= M) (hq1 : q.1 <= M) (hw1 : w.1 <= M)
    (heq : encode2D b p + encode2D b w = 2 * encode2D b q) :
    p.1 + w.1 = 2 * q.1 ∧ p.2 + w.2 = 2 * q.2 := by
  unfold encode2D at heq
  have hb_pos : 0 < b := by omega
  have hreL : p.1 + b * p.2 + (w.1 + b * w.2) = (p.1 + w.1) + b * (p.2 + w.2) := by
    rw [Nat.mul_add]
    omega
  have hreR : 2 * (q.1 + b * q.2) = (2 * q.1) + b * (2 * q.2) := by
    rw [Nat.mul_add, Nat.mul_left_comm 2 b q.2]
  rw [hreL, hreR] at heq
  have h1 : p.1 + w.1 = 2 * q.1 := by
    have hmL : ((p.1 + w.1) + b * (p.2 + w.2)) % b = p.1 + w.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmR : ((2 * q.1) + b * (2 * q.2)) % b = 2 * q.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← hmL, heq, hmR]
  have h2 : p.2 + w.2 = 2 * q.2 := by
    have hdL : ((p.1 + w.1) + b * (p.2 + w.2)) / b = p.2 + w.2 := by
      rw [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hdR : ((2 * q.1) + b * (2 * q.2)) / b = 2 * q.2 := by
      rw [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [← hdL, heq, hdR]
  exact ⟨h1, h2⟩

def listFlatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ listFlatMap f as

theorem mem_listFlatMap {α β : Type} {f : α → List β} {y : β} :
    ∀ {L : List α}, y ∈ listFlatMap f L ↔ ∃ a ∈ L, y ∈ f a
  | [] => by simp [listFlatMap]
  | a :: as => by
    simp only [listFlatMap, List.mem_append, List.mem_cons]
    rw [mem_listFlatMap]
    constructor
    · intro h
      cases h with
      | inl hy => exact ⟨a, Or.inl rfl, hy⟩
      | inr h' =>
        match h' with
        | ⟨x, hx, hy⟩ => exact ⟨x, Or.inr hx, hy⟩
    · intro h
      match h with
      | ⟨x, hx, hy⟩ =>
        cases hx with
        | inl he =>
          subst he
          exact Or.inl hy
        | inr htl => exact Or.inr ⟨x, htl, hy⟩

theorem length_listFlatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hlen : ∀ a, (f a).length = k) : ∀ L : List α, (listFlatMap f L).length = L.length * k
  | [] => by simp [listFlatMap]
  | a :: as => by
    simp only [listFlatMap, List.length_append, List.length_cons, hlen a,
      length_listFlatMap_const f k hlen as]
    rw [Nat.succ_mul, Nat.add_comm]

theorem list_nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map_of_inj f hinj hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    match hmem with
    | ⟨x, hx, hfx⟩ =>
      have hxa : x = a := hinj x a hfx
      subst hxa
      exact hnd.1 hx

def lift2D (b : Nat) (S : List (Nat × Nat)) : Nat → List Nat
  | 0 => [0]
  | r + 1 => listFlatMap (fun p => (lift2D b S r).map (fun x => encode2D b p + (b * b) * x)) S

theorem lift2D_length (b : Nat) (S : List (Nat × Nat)) :
    ∀ r, (lift2D b S r).length = S.length ^ r
  | 0 => rfl
  | r + 1 => by
    unfold lift2D
    rw [length_listFlatMap_const _ (S.length ^ r) (fun _ => by rw [List.length_map, lift2D_length b S r])]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem lift2D_nodup (M b : Nat) (hMb : M < b) (S : List (Nat × Nat))
    (hS_bnd : ∀ p ∈ S, p.1 <= M ∧ p.2 <= M) (hS_nd : S.Nodup) :
    ∀ r, (lift2D b S r).Nodup
  | 0 => by simp [lift2D]
  | r + 1 => by
    have ih := lift2D_nodup M b hMb S hS_bnd hS_nd r
    have hbb_pos : 0 < b * b := Nat.mul_pos (by omega) (by omega)
    have hstep : ∀ L : List (Nat × Nat), (∀ p ∈ L, p.1 <= M ∧ p.2 <= M) → L.Nodup →
        (listFlatMap (fun p => (lift2D b S r).map (fun x => encode2D b p + (b * b) * x)) L).Nodup := by
      intro L
      induction L with
      | nil =>
        intro _ _
        simp [listFlatMap]
      | cons p ps ihL =>
        intro hLb hLnd
        simp only [listFlatMap, List.nodup_cons] at hLnd ⊢
        rw [List.nodup_append]
        refine ⟨?_, ihL (fun q hq => hLb q (List.mem_cons_of_mem p hq)) hLnd.2, ?_⟩
        · exact list_nodup_map_of_inj (fun x => encode2D b p + (b * b) * x)
            (fun x y heq => by
              have hmul : (b * b) * x = (b * b) * y := by omega
              exact Nat.eq_of_mul_eq_mul_left hbb_pos hmul)
            ih
        · intro u hu v hv heq
          subst heq
          rw [List.mem_map] at hu
          rw [mem_listFlatMap] at hv
          match hu, hv with
          | ⟨x, _, hux⟩, ⟨q, hq_mem, hvq⟩ =>
            rw [List.mem_map] at hvq
            match hvq with
            | ⟨y, _, hvy⟩ =>
              have he : encode2D b p + (b * b) * x = encode2D b q + (b * b) * y := by
                rw [hux, hvy]
              have hp_lt := encode2D_lt M b hMb p
                (hLb p (List.mem_cons_self)).1 (hLb p (List.mem_cons_self)).2
              have hq_lt := encode2D_lt M b hMb q
                (hLb q (List.mem_cons_of_mem p hq_mem)).1
                (hLb q (List.mem_cons_of_mem p hq_mem)).2
              have hmod : encode2D b p = encode2D b q := by
                have m1 : (encode2D b p + (b * b) * x) % (b * b) = encode2D b p := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp_lt]
                have m2 : (encode2D b q + (b * b) * y) % (b * b) = encode2D b q := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_lt]
                rw [← m1, he, m2]
              have hpq := encode2D_inj M b hMb p q
                (hLb p (List.mem_cons_self)).1
                (hLb q (List.mem_cons_of_mem p hq_mem)).1 hmod
              subst hpq
              exact hLnd.1 hq_mem
    exact hstep S hS_bnd hS_nd

/-- **MAIN THEOREM 1 (UNIVERSAL 2D-BLOCK NO-CARRY PRODUCT LIFT)**:
    For EVERY `M, b` with `2 * M < b`, ANY 3-AP-free distinct 2D block `S ⊆ {0..M}^2`, and EVERY `r : Nat`:
      * `(lift2D b S r).Nodup`
      * `(lift2D b S r).length = S.length ^ r`
      * `∀ x ∈ lift2D b S r, x < (b * b) ^ r`
      * `is3APFreeList (lift2D b S r)`! -/
theorem s5_nocarry_2d_block_3ap_free_lift (M b : Nat) (h2M : 2 * M < b) (S : List (Nat × Nat))
    (hS_bnd : ∀ p ∈ S, p.1 <= M ∧ p.2 <= M) (hS_nd : S.Nodup) (hS_free : is3APFree2D S) (r : Nat) :
    (lift2D b S r).Nodup ∧ (lift2D b S r).length = S.length ^ r ∧
    (∀ x ∈ lift2D b S r, x < (b * b) ^ r) ∧ is3APFreeList (lift2D b S r) := by
  have hMb : M < b := by omega
  have hbb_pos : 0 < b * b := Nat.mul_pos (by omega) (by omega)
  refine ⟨lift2D_nodup M b hMb S hS_bnd hS_nd r, lift2D_length b S r, ?_, ?_⟩
  · induction r with
    | zero =>
      intro x hx
      simp [lift2D] at hx
      subst hx
      simp
    | succ r ih =>
      intro u hu
      unfold lift2D at hu
      rw [mem_listFlatMap] at hu
      match hu with
      | ⟨p, hp, hup⟩ =>
        rw [List.mem_map] at hup
        match hup with
        | ⟨x, hx, hux⟩ =>
          subst hux
          have hlt_p := encode2D_lt M b hMb p (hS_bnd p hp).1 (hS_bnd p hp).2
          have hlt_x := ih x hx
          rw [Nat.pow_succ, Nat.mul_comm ((b * b) ^ r) (b * b)]
          have hm := Nat.mul_le_mul_left (b * b) (Nat.succ_le_of_lt hlt_x)
          rw [Nat.mul_succ] at hm
          omega
  · induction r with
    | zero =>
      intro x hx y _ z hz _
      simp [lift2D] at hx hz
      omega
    | succ r ih =>
      intro u hu v hv t ht h3ap
      unfold lift2D at hu hv ht
      rw [mem_listFlatMap] at hu hv ht
      match hu, hv, ht with
      | ⟨p, hp, hup⟩, ⟨q, hq, hvq⟩, ⟨w, hw, htw⟩ =>
        rw [List.mem_map] at hup hvq htw
        match hup, hvq, htw with
        | ⟨x, hx, hux⟩, ⟨y, hy, hvy⟩, ⟨z, hz, htz⟩ =>
          subst hux
          subst hvy
          subst htz
          -- No-carry in base `b * b`: `encode2D b p + encode2D b w <= 2*(M + b*M) < b * b`!
          have hp_lt := hS_bnd p hp
          have hq_lt := hS_bnd q hq
          have hw_lt := hS_bnd w hw
          have h2enc_le : ∀ a c : Nat × Nat, a.1 <= M → a.2 <= M → c.1 <= M → c.2 <= M →
              encode2D b a + encode2D b c < b * b := fun a c ha1 ha2 hc1 hc2 => by
            unfold encode2D
            have h1 : a.1 + c.1 < b := by omega
            have h2 : a.2 + c.2 + 1 <= b := by omega
            have hm := Nat.mul_le_mul_left b h2
            rw [Nat.mul_succ, Nat.mul_add] at hm
            omega
          have hL_lt := h2enc_le p w hp_lt.1 hp_lt.2 hw_lt.1 hw_lt.2
          have hR_lt := h2enc_le q q hq_lt.1 hq_lt.2 hq_lt.1 hq_lt.2
          have hreL : encode2D b p + (b * b) * x + (encode2D b w + (b * b) * z) =
                      (encode2D b p + encode2D b w) + (b * b) * (x + z) := by
            rw [Nat.mul_add]
            omega
          have hreR : 2 * (encode2D b q + (b * b) * y) =
                      (encode2D b q + encode2D b q) + (b * b) * (2 * y) := by
            rw [Nat.mul_add, Nat.mul_left_comm 2 (b * b) y]
            omega
          rw [hreL, hreR] at h3ap
          have henc : encode2D b p + encode2D b w = 2 * encode2D b q := by
            have mL : ((encode2D b p + encode2D b w) + (b * b) * (x + z)) % (b * b) =
                      encode2D b p + encode2D b w := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL_lt]
            have mR : ((encode2D b q + encode2D b q) + (b * b) * (2 * y)) % (b * b) =
                      encode2D b q + encode2D b q := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR_lt]
            have h2q : encode2D b q + encode2D b q = 2 * encode2D b q := by omega
            rw [← mL, h3ap, mR, h2q]
          have htail : x + z = 2 * y := by
            have dL : ((encode2D b p + encode2D b w) + (b * b) * (x + z)) / (b * b) = x + z := by
              rw [Nat.add_mul_div_left _ _ hbb_pos, Nat.div_eq_of_lt hL_lt, Nat.zero_add]
            have dR : ((encode2D b q + encode2D b q) + (b * b) * (2 * y)) / (b * b) = 2 * y := by
              rw [Nat.add_mul_div_left _ _ hbb_pos, Nat.div_eq_of_lt hR_lt, Nat.zero_add]
            rw [← dL, h3ap, dR]
          have hcoord := encode2D_nocarry_3ap M b h2M p q w hp_lt.1 hq_lt.1 hw_lt.1 henc
          have hpw : p = w := hS_free p hp q hq w hw hcoord.1 hcoord.2
          have hxz : x = z := ih x hx y hy z hz htail
          rw [hpw, hxz]

/-! ### Part 2: THEOREMS 2 & 3 — PURE-KERNEL VERIFICATION OF `W17` (`{0..5}^2`) & `W20` (`{0..6}^2`)! -/

def W17 : List (Nat × Nat) :=
  [(0, 0), (0, 3), (0, 4), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 3),
   (3, 0), (4, 1), (4, 4), (4, 5), (5, 0), (5, 1), (5, 3), (5, 4)]

def W20 : List (Nat × Nat) :=
  [(0, 3), (0, 5), (1, 0), (1, 1), (1, 4), (1, 5), (2, 0), (2, 4), (2, 6), (3, 1),
   (3, 6), (4, 0), (4, 1), (5, 0), (5, 5), (5, 6), (6, 1), (6, 3), (6, 4), (6, 6)]

def checkAllBnd (M : Nat) (S : List (Nat × Nat)) : Bool :=
  S.all (fun p => decide (p.1 <= M ∧ p.2 <= M))

def checkNodup2D : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => (!ps.contains p) && checkNodup2D ps

def check3APFree2D (S : List (Nat × Nat)) : Bool :=
  S.all (fun p => S.all (fun q => S.all (fun w =>
    !(decide (p.1 + w.1 = 2 * q.1) && decide (p.2 + w.2 = 2 * q.2)) || decide (p = w))))

theorem checkAllBnd_sound (M : Nat) (S : List (Nat × Nat)) (h : checkAllBnd M S = true) :
    ∀ p ∈ S, p.1 <= M ∧ p.2 <= M := by
  unfold checkAllBnd at h
  rw [List.all_eq_true] at h
  intro p hp
  exact of_decide_eq_true (h p hp)

theorem checkNodup2D_sound : ∀ S : List (Nat × Nat), checkNodup2D S = true → S.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    unfold checkNodup2D at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, checkNodup2D_sound ps h.2⟩
    have hc : ps.contains p = true := List.elem_eq_true_of_mem hmem
    rw [h.1] at hc
    cases hc

theorem check3APFree2D_sound (S : List (Nat × Nat)) (h : check3APFree2D S = true) : is3APFree2D S := by
  unfold check3APFree2D at h
  rw [List.all_eq_true] at h
  intro p hp q hq w hw h1 h2
  have hp' := h p hp
  rw [List.all_eq_true] at hp'
  have hq' := hp' q hq
  rw [List.all_eq_true] at hq'
  have hw' := hq' w hw
  have hd1 : decide (p.1 + w.1 = 2 * q.1) = true := decide_eq_true h1
  have hd2 : decide (p.2 + w.2 = 2 * q.2) = true := decide_eq_true h2
  rw [hd1, hd2] at hw'
  simp at hw'
  exact hw'

/-- **MAIN THEOREM 2 (STRICT 2D NON-CONVEX SUPERMULTIPLICATIVE INFINITE FAMILIES — ZERO `native_decide`!)**:
    * `W17 ⊆ {0..5}^2`: `∀ r, ∃ A` of exact size `17^r` in `{0..121^r - 1}` (beating `16^r = r_3(6)^{2r}`!)
    * `W20 ⊆ {0..6}^2`: `∀ r, ∃ A` of exact size `20^r` in `{0..169^r - 1}` (beating `16^r = r_3(7)^{2r}` by `(5/4)^r`!) -/
theorem s5_W17_and_W20_strict_2d_supermult_families (r : Nat) :
    ((lift2D 11 W17 r).Nodup ∧ (lift2D 11 W17 r).length = 17 ^ r ∧
     (∀ x ∈ lift2D 11 W17 r, x < 121 ^ r) ∧ is3APFreeList (lift2D 11 W17 r)) ∧
    ((lift2D 13 W20 r).Nodup ∧ (lift2D 13 W20 r).length = 20 ^ r ∧
     (∀ x ∈ lift2D 13 W20 r, x < 169 ^ r) ∧ is3APFreeList (lift2D 13 W20 r)) := by
  have h17_b : checkAllBnd 5 W17 = true := by decide
  have h17_n : checkNodup2D W17 = true := by decide
  have h17_f : check3APFree2D W17 = true := by decide
  have h20_b : checkAllBnd 6 W20 = true := by decide
  have h20_n : checkNodup2D W20 = true := by decide
  have h20_f : check3APFree2D W20 = true := by decide
  exact ⟨s5_nocarry_2d_block_3ap_free_lift 5 11 (by omega) W17
            (checkAllBnd_sound 5 W17 h17_b) (checkNodup2D_sound W17 h17_n)
            (check3APFree2D_sound W17 h17_f) r,
         s5_nocarry_2d_block_3ap_free_lift 6 13 (by omega) W20
            (checkAllBnd_sound 6 W20 h20_b) (checkNodup2D_sound W20 h20_n)
            (check3APFree2D_sound W20 h20_f) r⟩

/-- **MAIN THEOREM 3 (EXACT EXPONENTIAL SUPERMULTIPLICATIVE DOMINATION)**:
    For EVERY `r >= 1`: `16^r < 17^r`, `17^r < 20^r`, and `4^r * 20^r = 5^r * 16^r`! -/
theorem s5_2d_product_strict_exponential_domination :
    ∀ r, 1 <= r → 16 ^ r < 17 ^ r ∧ 17 ^ r < 20 ^ r ∧ 4 ^ r * 20 ^ r = 5 ^ r * 16 ^ r
  | 0, h => by omega
  | 1, _ => by decide
  | r + 2, _ => by
    have ih := s5_2d_product_strict_exponential_domination (r + 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.pow_succ 16, Nat.pow_succ 17]
      have h1 := Nat.mul_lt_mul_of_pos_right ih.1 (by omega : 0 < 16)
      omega
    · rw [Nat.pow_succ 17, Nat.pow_succ 20]
      have h1 := Nat.mul_lt_mul_of_pos_right ih.2.1 (by omega : 0 < 17)
      omega
    · rw [Nat.pow_succ 4, Nat.pow_succ 20, Nat.pow_succ 5, Nat.pow_succ 16]
      have h3 := ih.2.2
      calc
        4 ^ (r + 1) * 4 * (20 ^ (r + 1) * 20)
            = (4 ^ (r + 1) * 20 ^ (r + 1)) * (4 * 20) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm 4 (20 ^ (r + 1)) 20, ← Nat.mul_assoc]
        _ = (5 ^ (r + 1) * 16 ^ (r + 1)) * (5 * 16) := by
              rw [h3]
        _ = 5 ^ (r + 1) * 5 * (16 ^ (r + 1) * 16) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (16 ^ (r + 1)) 5 16, ← Nat.mul_assoc]

/-- **MAIN THEOREM 4 (FIXED-BASE PRODUCT CEILING PERSISTENCE)**:
    For ANY fixed-base product with `K < B` and ANY fixed integer penalty `D`:
    once `D * K^r < B^r` holds at round `r`, the strict inequality `D * K^(r + s) < B^(r + s)`
    persists for EVERY `s : Nat`. -/
theorem s5_fixed_base_product_ceiling_vs_behrend (K B D r : Nat) (hKB : K < B) (hD_over : D * K ^ r < B ^ r) :
    ∀ s, D * K ^ (r + s) < B ^ (r + s) := by
  intro s
  induction s with
  | zero => exact hD_over
  | succ s ih =>
    rw [Nat.add_succ, Nat.pow_succ K, Nat.pow_succ B]
    have h1 : D * (K ^ (r + s) * K) = (D * K ^ (r + s)) * K := (Nat.mul_assoc D (K ^ (r + s)) K).symm
    rw [h1]
    have hK_le : (D * K ^ (r + s)) * K <= (D * K ^ (r + s)) * B :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hKB)
    have hB_pos : 0 < B := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right ih hB_pos
    exact Nat.lt_of_le_of_lt hK_le hlt

/-! ### Part 3: Supplementary Verification of `r_3(6) = r_3(7) = 4`, Explicit Crossover, Ratio Decay, and Non-Vacuity -/

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def countIn (L : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countIn L k + b2n (L.contains k)

private theorem nodup_filter_aux (p : Nat → Bool) :
    ∀ {L : List Nat}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_filter_aux p hnd.2
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih
    · simp only [ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      rw [List.mem_filter] at hmem
      exact hnd.1 hmem.1

private theorem filter_not_eq_of_not_mem (k : Nat) :
    ∀ {L : List Nat}, k ∉ L → L.filter (fun x => decide (x ≠ k)) = L
  | [], _ => rfl
  | a :: as, hnot => by
    have hne : a ≠ k := fun he => hnot (by subst he; exact List.mem_cons_self)
    have hnot' : k ∉ as := fun hm => hnot (List.mem_cons_of_mem a hm)
    simp only [List.filter_cons, decide_eq_true hne, ite_true, filter_not_eq_of_not_mem k hnot']

private theorem length_le_filter_add_contains (k : Nat) :
    ∀ {L : List Nat}, L.Nodup →
      L.length <= (L.filter (fun x => decide (x ≠ k))).length + b2n (L.contains k)
  | [], _ => by simp [b2n]
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hak : a = k
    · subst hak
      have hne : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      have hfilt : (a :: as).filter (fun x => decide (x ≠ a)) = as := by
        simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false,
          filter_not_eq_of_not_mem a hnd.1]
      have hcont : (a :: as).contains a = true := List.elem_eq_true_of_mem List.mem_cons_self
      rw [hfilt, hcont]
      simp [b2n]
    · have hfilt : (a :: as).filter (fun x => decide (x ≠ k)) =
          a :: as.filter (fun x => decide (x ≠ k)) := by
        simp only [List.filter_cons, decide_eq_true hak, ite_true]
      have hcont : (a :: as).contains k = as.contains k := by
        cases h1 : as.contains k
        · cases h2 : (a :: as).contains k
          · rfl
          · exfalso
            have hm : k ∈ a :: as := List.mem_of_elem_eq_true h2
            cases List.mem_cons.mp hm with
            | inl heq => exact hak heq.symm
            | inr htl =>
              have ht : as.contains k = true := List.elem_eq_true_of_mem htl
              rw [h1] at ht
              cases ht
        · exact List.elem_eq_true_of_mem (List.mem_cons_of_mem a (List.mem_of_elem_eq_true h1))
      have ih := length_le_filter_add_contains k hnd.2
      rw [hfilt, hcont, List.length_cons, List.length_cons]
      omega

private theorem countIn_filter_eq (L : List Nat) (k : Nat) :
    ∀ m, m <= k → countIn (L.filter (fun x => decide (x ≠ k))) m = countIn L m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [countIn]
    rw [countIn_filter_eq L k m (by omega)]
    have hne : m ≠ k := by omega
    have hc : (L.filter (fun x => decide (x ≠ k))).contains m = L.contains m := by
      cases hmem : L.contains m
      · cases hmem' : (L.filter (fun x => decide (x ≠ k))).contains m
        · rfl
        · exfalso
          have h1 : m ∈ L.filter (fun x => decide (x ≠ k)) := List.mem_of_elem_eq_true hmem'
          rw [List.mem_filter] at h1
          have h2 : L.contains m = true := List.elem_eq_true_of_mem h1.1
          rw [hmem] at h2
          cases h2
      · have h1 : m ∈ L := List.mem_of_elem_eq_true hmem
        have h2 : m ∈ L.filter (fun x => decide (x ≠ k)) := by
          rw [List.mem_filter]
          exact ⟨h1, decide_eq_true hne⟩
        exact List.elem_eq_true_of_mem h2
    rw [hc]

private theorem length_le_countIn :
    ∀ k (L : List Nat), L.Nodup → (∀ x ∈ L, x < k) → L.length <= countIn L k
  | 0, L, _, hlt => by
    cases L with
    | nil => simp [countIn]
    | cons a _ =>
      have ha := hlt a List.mem_cons_self
      omega
  | k + 1, L, hnd, hlt => by
    let L' := L.filter (fun x => decide (x ≠ k))
    have hnd' : L'.Nodup := nodup_filter_aux (fun x => decide (x ≠ k)) hnd
    have hlt' : ∀ x ∈ L', x < k := by
      intro x hx
      rw [List.mem_filter] at hx
      have hxk := hlt x hx.1
      have hne : x ≠ k := of_decide_eq_true hx.2
      omega
    have ih := length_le_countIn k L' hnd' hlt'
    have hstep : L.length <= L'.length + b2n (L.contains k) := length_le_filter_add_contains k hnd
    have hceq : countIn L' k = countIn L k := countIn_filter_eq L k k (Nat.le_refl k)
    simp only [countIn]
    omega

private theorem bool7_3ap_free_le_4 :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      !(b0 && b1 && b2) = true → !(b1 && b2 && b3) = true → !(b2 && b3 && b4) = true →
      !(b3 && b4 && b5) = true → !(b4 && b5 && b6) = true →
      !(b0 && b2 && b4) = true → !(b1 && b3 && b5) = true → !(b2 && b4 && b6) = true →
      !(b0 && b3 && b6) = true →
      b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 + b2n b5 + b2n b6 <= 4 := by
  decide

private theorem not_triple_of_3ap_free (L : List Nat) (hfree : is3APFreeList L)
    (a m c : Nat) (hsum : a + c = 2 * m) (hne : a ≠ c) :
    !(L.contains a && L.contains m && L.contains c) = true := by
  cases ha : L.contains a <;> cases hm : L.contains m <;> cases hc : L.contains c <;> simp
  exact hne (hfree a (List.mem_of_elem_eq_true ha)
                   m (List.mem_of_elem_eq_true hm)
                   c (List.mem_of_elem_eq_true hc) hsum)

/-- Exact 1D benchmark `r_3(7) <= 4`: every distinct 3-AP-free list in `{0..6}` has length `<= 4`.
    Formally certifies the `r_3(7)^2 = 16 < 20 = |W20|` benchmark inside the Lean kernel. -/
theorem r3_of_7_le_4 (L : List Nat) (hnd : L.Nodup) (hbnd : ∀ x ∈ L, x <= 6)
    (hfree : is3APFreeList L) : L.length <= 4 := by
  have hcnt := length_le_countIn 7 L hnd (fun x hx => by have := hbnd x hx; omega)
  have h4 := bool7_3ap_free_le_4
    (L.contains 0) (L.contains 1) (L.contains 2) (L.contains 3)
    (L.contains 4) (L.contains 5) (L.contains 6)
    (not_triple_of_3ap_free L hfree 0 1 2 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 1 2 3 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 2 3 4 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 3 4 5 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 4 5 6 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 0 2 4 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 1 3 5 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 2 4 6 (by omega) (by omega))
    (not_triple_of_3ap_free L hfree 0 3 6 (by omega) (by omega))
  have hexp : countIn L 7 =
      b2n (L.contains 0) + b2n (L.contains 1) + b2n (L.contains 2) + b2n (L.contains 3) +
      b2n (L.contains 4) + b2n (L.contains 5) + b2n (L.contains 6) := by
    simp only [countIn, Nat.zero_add]
  rw [hexp] at hcnt
  exact Nat.le_trans hcnt h4

/-- Exact 1D benchmark `r_3(6) <= 4`: every distinct 3-AP-free list in `{0..5}` has length `<= 4`.
    Formally certifies the `r_3(6)^2 = 16 < 17 = |W17|` benchmark inside the Lean kernel. -/
theorem r3_of_6_le_4 (L : List Nat) (hnd : L.Nodup) (hbnd : ∀ x ∈ L, x <= 5)
    (hfree : is3APFreeList L) : L.length <= 4 :=
  r3_of_7_le_4 L hnd (fun x hx => Nat.le_trans (hbnd x hx) (by omega)) hfree

/-- Concrete witness `[0, 1, 3, 4]` attaining `r_3(6) = r_3(7) = 4`. -/
theorem r3_of_6_and_7_attained_4 :
    ([0, 1, 3, 4] : List Nat).Nodup ∧
    ([0, 1, 3, 4] : List Nat).length = 4 ∧
    (∀ x ∈ ([0, 1, 3, 4] : List Nat), x <= 5) ∧
    is3APFreeList [0, 1, 3, 4] := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro a ha b hb c hc h3ap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> omega

private theorem succ_pow_ge (K : Nat) :
    ∀ m, K ^ (m + 1) + (m + 1) * K ^ m <= (K + 1) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := succ_pow_ge K m
    rw [Nat.pow_succ (K + 1) (m + 1)]
    have hmul := Nat.mul_le_mul_right (K + 1) ih
    have hexp : (K ^ (m + 1) + (m + 1) * K ^ m) * (K + 1) =
        K ^ (m + 1 + 1) + (m + 1 + 1) * K ^ (m + 1) + (m + 1) * K ^ m := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
          Nat.pow_succ K (m + 1), Nat.mul_assoc (m + 1) (K ^ m) K,
          ← Nat.pow_succ K m, Nat.succ_eq_add_one,
          Nat.add_mul (m + 1) 1 (K ^ (m + 1)), Nat.one_mul]
      omega
    rw [hexp] at hmul
    omega

private theorem pow_mono_base {a b : Nat} (hab : a <= b) : ∀ n, a ^ n <= b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ a n, Nat.pow_succ b n]
    exact Nat.mul_le_mul (pow_mono_base hab n) hab

/-- Explicit unconditional crossover existence for Theorem 4:
    For EVERY `K < B` and EVERY fixed integer penalty `D : Nat`, `r = D * K + 1` already
    satisfies `D * K ^ r < B ^ r`, and hence `D * K ^ (r + s) < B ^ (r + s)` for all `s`. -/
theorem s5_fixed_base_product_crossover_exists (K B D : Nat) (hKB : K < B) :
    D * K ^ (D * K + 1) < B ^ (D * K + 1) ∧
    ∀ s, D * K ^ (D * K + 1 + s) < B ^ (D * K + 1 + s) := by
  have h1 : 1 <= K ^ (D * K) := by
    cases K with
    | zero => simp
    | succ k =>
      have hpos : 0 < (k + 1) ^ (D * (k + 1)) := Nat.pow_pos (Nat.succ_pos k)
      omega
  have hbern := succ_pow_ge K (D * K)
  have hmono := pow_mono_base (by omega : K + 1 <= B) (D * K + 1)
  have hterm : (D * K + 1) * K ^ (D * K) = D * K ^ (D * K + 1) + K ^ (D * K) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc D K (K ^ (D * K)),
        Nat.mul_comm K (K ^ (D * K)), ← Nat.pow_succ K (D * K)]
  have hover : D * K ^ (D * K + 1) < B ^ (D * K + 1) := by
    rw [hterm] at hbern
    omega
  exact ⟨hover, s5_fixed_base_product_ceiling_vs_behrend K B D (D * K + 1) hKB hover⟩

/-- Cleared-denominator strict decay of the fixed-base density ratio `K^r / B^r`
    for every `1 <= K < B` and every `r : Nat`. -/
theorem s5_fixed_base_ratio_strict_decay (K B r : Nat) (hK : 1 <= K) (hKB : K < B) :
    K ^ (r + 1) * B ^ r < K ^ r * B ^ (r + 1) := by
  rw [Nat.pow_succ K r, Nat.pow_succ B r]
  have hKpos : 0 < K ^ r := Nat.pow_pos (by omega)
  have hBpos : 0 < B ^ r := Nat.pow_pos (by omega)
  have hprod_pos : 0 < K ^ r * B ^ r := Nat.mul_pos hKpos hBpos
  have hlt := Nat.mul_lt_mul_of_pos_left hKB hprod_pos
  have hL : K ^ r * K * B ^ r = K ^ r * B ^ r * K := by
    rw [Nat.mul_assoc, Nat.mul_comm K (B ^ r), ← Nat.mul_assoc]
  have hR : K ^ r * (B ^ r * B) = K ^ r * B ^ r * B := (Nat.mul_assoc (K ^ r) (B ^ r) B).symm
  rw [hL, hR]
  exact hlt

/-- Non-vacuity of `s5_fixed_base_product_ceiling_vs_behrend` instantiated on the concrete
    `W17` (`K = 17, B = 121, D = 7, r = 1`) and `W20` (`K = 20, B = 169, D = 8, r = 1`) families. -/
theorem nonvacuity_s5_fixed_base_product_ceiling_vs_behrend :
    (∀ s, 7 * 17 ^ (1 + s) < 121 ^ (1 + s)) ∧
    (∀ s, 8 * 20 ^ (1 + s) < 169 ^ (1 + s)) :=
  ⟨s5_fixed_base_product_ceiling_vs_behrend 17 121 7 1 (by omega) (by decide),
   s5_fixed_base_product_ceiling_vs_behrend 20 169 8 1 (by omega) (by decide)⟩

end Erdos142.S5NonConvex2DSupermult
