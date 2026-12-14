module

public import Rota2SumRank5.Matroid2SumCore
public import Rota2SumRank5.Rank2And3PinnedBands

@[expose] public section

/-!
# Module 3: Rank-4 Pinned Cyclic Bands (Theorem B3), 2-Sums of Rank ≤ 4 (Corollary B3a),
# and All Rank-5 Matroids Whose Simplification Is Not 3-Connected (Corollary B3b)

This module formalizes:
1. **Exact Finite Rank-4 Loopless Matroid CNF-UNSAT Interfaces & `Matroid.comap` Pullback Bridge:**
   - Exact finite `Prop` specifications (`P1_14el_24swap_UNSAT`, `P3_11el_k3m2_UNSAT`,
     `P2_15el_72R_p_UNSAT`, `Insertion144_16el_UNSAT`, `Cyclic3_12el_UNSAT`) matching
     the zero-symmetry-breaking CNFs verified by pure-RUP LRAT in `anc/verify_rota_2sum_all.py`
     (62,567 lemmas / 2,596,641 RUP steps / 0 RAT for P1+P2+P3, plus the companion 144-swap & k=3).
   - ZERO custom `axiom`s: all certificates are passed as explicit `Prop` hypotheses (`Rank4LratBundle`).
   - Universal `Matroid.comap` pullback theorem (`comap_satisfies_looplessRank4Axioms`), lifting
     each finite `Fin N` refutation to ALL rank-4 matroids (finite or infinite, non-simple,
     non-representable, explicitly allowing `a₃ ∥ p` in `P2`!).
2. **Theorem B3 (`rank4_pinned_cyclic_band`):**
   Complete 5-case reduction (`m = 0`, `m = k` [100% analytic via `M/{p}` + Rank-3!], `m = 1`,
   `m = 2` [`P3 → P2 → 144-swap`], `3 ≤ m ≤ k - 1` [`M/{p} → P1 → P2 → 144-swap`]) proving
   `HasContiguousPinnedCyclicBand M 4 p k m` for all `k ≥ 4`, `0 ≤ m ≤ k`.
3. **Corollary B3a:**
   Rota's Basis Conjecture for ALL 2-sums of rank ≤ 4 matroids (ranks 5, 6, 7 — including
   non-representable `V₈ ⊕₂ U_{2,4}`, `V₈ ⊕₂ F₇`, `V₈ ⊕₂ V₈`, non-binary quaternary
   `PG(3,2) ⊕₂ U_{2,4}`, non-regular binary `PG(3,2) ⊕₂ PG(3,2)`, and parallel-to-`p` extensions), arbitrary finite
   direct sums of rank ≤ 4 matroids, and finite direct sums with up to 2 two-sums of rank ≤ 4
   plus arbitrarily many rank ≤ 4 summands.
4. **Corollary B3b (Infinite-to-Finite Restriction Preserving Non-3-Connectivity):**
   For EVERY (finite or infinite, possibly non-simple!) rank-5 matroid `M` whose simplification
   `N = si(M)` is not 3-connected, restricting `N` to the finite set `S = ⋃_{i=0}^4 B_i`
   (`|S| ≤ 25`) yields a finite simple rank-5 matroid `N ↾ S` that is either disconnected
   (including the coloop case `|X ∩ S| = 1`!) or has a genuine finite 2-separation (`|X ∩ S|, |Y ∩ S| ≥ 2`).
   Applying finite Oxley Theorem 8.3.1 (`OxleyThm831Finite`) and `simple_twoSum_eRank_ge_two`
   (ruling out `r_i = 1` by simplicity) establishes `SatisfiesRota M 5`.
-/

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Exact Finite Rank-4 CNF-UNSAT Interfaces & `Matroid.comap` Pullback Bridge -/

section Rank4Pullback

variable {α : Type*}

/-- Three elements `a, b, c` form an independent 3-element set. -/
def Indep3 (M : Matroid α) (a b c : α) : Prop :=
  M.Indep {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma isBase_rank4_exists {M : Matroid α} {B : Set α} (hM : M.eRank = 4) (hB : M.IsBase B) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ B = {a, b, c, d} := by
  have hc : B.encard = 4 := hB.encard_eq_eRank.trans hM
  have hne : B.Nonempty := Set.encard_pos.mp (by rw [hc]; exact (by decide : (0 : ℕ∞) < 4))
  obtain ⟨a, ha⟩ := hne
  have hc1 : (B \ {a}).encard = 3 := by
    have h1 := Set.encard_insert_of_notMem (a := a) (s := B \ {a}) (by simp)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha, hc] at h1
    cases h : (B \ {a}).encard with
    | top => rw [h] at h1; simp at h1
    | coe k =>
      rw [h] at h1
      have : k + 1 = 4 := by exact_mod_cast h1.symm
      have : k = 3 := by omega
      subst this; rfl
  obtain ⟨b, c, d, hbc, hbd, hcd, hdiff⟩ := Set.encard_eq_three.mp hc1
  have hab : a ≠ b := fun h => by
    have : b ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  have hac : a ≠ c := fun h => by
    have : c ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  have had : a ≠ d := fun h => by
    have : d ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← Set.insert_eq_of_mem ha, ← Set.insert_sdiff_singleton, hdiff]

private lemma range_fin4_eq (g : Fin 4 → α) :
    Set.range g = {g 0, g 1, g 2, g 3} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma range_diag4 {k : ℕ} (hk : 0 < k) (f : Fin k → Fin 4 → α) (j : Fin k) :
    Set.range (fun d : Fin 4 => f ⟨(j.val + d.val) % k, Nat.mod_lt _ hk⟩ d) =
    {f ⟨(j.val + 0) % k, Nat.mod_lt _ hk⟩ 0,
     f ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩ 1,
     f ⟨(j.val + 2) % k, Nat.mod_lt _ hk⟩ 2,
     f ⟨(j.val + 3) % k, Nat.mod_lt _ hk⟩ 3} := by
  rw [range_fin4_eq]; rfl

private lemma quad_union22 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b} ∪ {c, d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_union31 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, c} ∪ {d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_union13 (a b c d : α) : ({a, b, c, d} : Set α) = {a} ∪ {b, c, d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]

private lemma quad_swap34 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, d, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1342 (a b c d : α) : ({a, b, c, d} : Set α) = {a, c, d, b} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_2341 (a b c d : α) : ({a, b, c, d} : Set α) = {b, c, d, a} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1432 (a b c d : α) : ({a, b, c, d} : Set α) = {a, d, c, b} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1243 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, d, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1423 (a b c d : α) : ({a, b, c, d} : Set α) = {a, d, b, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1324 (a b c d : α) : ({a, b, c, d} : Set α) = {a, c, b, d} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- Exact finite loopless rank-4 matroid axiom system on `Fin N`, matching
`build_loopless_rank4_axioms(N)` in `anc/verify_rota_2sum_all.py` clause-for-clause. -/
structure LooplessRank4Axioms (N : ℕ)
    (I2 : Fin N → Fin N → Prop)
    (I3 : Fin N → Fin N → Fin N → Prop)
    (I4 : Fin N → Fin N → Fin N → Fin N → Prop) : Prop where
  sym2 : ∀ a b, I2 a b → I2 b a
  ne2 : ∀ a b, I2 a b → a ≠ b
  sym3_12 : ∀ a b c, I3 a b c → I3 b a c
  sym3_23 : ∀ a b c, I3 a b c → I3 a c b
  sym4_12 : ∀ a b c d, I4 a b c d → I4 b a c d
  sym4_23 : ∀ a b c d, I4 a b c d → I4 a c b d
  sym4_34 : ∀ a b c d, I4 a b c d → I4 a b d c
  hered43 : ∀ a b c d, I4 a b c d → I3 a b c
  hered32 : ∀ a b c, I3 a b c → I2 a b
  aug12 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → I2 b c → I2 a b ∨ I2 a c
  aug23 : ∀ f c d e : Fin N,
    f ≠ c → f ≠ d → f ≠ e → c ≠ d → c ≠ e → d ≠ e →
    I2 f c → I3 f d e → I3 f c d ∨ I3 f c e
  aug34 : ∀ f0 f1 c d e : Fin N,
    f0 ≠ f1 → f0 ≠ c → f0 ≠ d → f0 ≠ e →
    f1 ≠ c → f1 ≠ d → f1 ≠ e → c ≠ d → c ≠ e → d ≠ e →
    I3 f0 f1 c → I4 f0 f1 d e → I4 f0 f1 c d ∨ I4 f0 f1 c e

/-- Comap independence predicates on `Fin N` pulled back from ANY matroid `M : Matroid α`. -/
def comapI2 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b : Fin N) : Prop :=
  (M.comap φ).Indep {a, b} ∧ a ≠ b

def comapI3 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b c : Fin N) : Prop :=
  (M.comap φ).Indep {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def comapI4 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b c d : Fin N) : Prop :=
  (M.comap φ).Indep {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private lemma encard3_of_ne {β : Type*} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set β).encard = 3 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]; norm_num

private lemma encard4_of_ne {β : Type*} {a b c d : β}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set β).encard = 4 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac, had]),
      Set.encard_insert_of_notMem (by simp [hbc, hbd]), Set.encard_pair hcd]; norm_num

/-- **Universal Pullback Theorem (`Matroid.comap`):**
For ANY matroid `M : Matroid α` (finite or infinite, simple or non-simple, non-representable)
and ANY map `φ : Fin N → α` hitting only non-loops of `M`, the pullback predicates
`comapI2, comapI3, comapI4` satisfy ALL loopless rank-4 matroid axioms `LooplessRank4Axioms N`! -/
theorem comap_satisfies_looplessRank4Axioms (M : Matroid α) {N : ℕ} (φ : Fin N → α)
    (hnl : ∀ i : Fin N, M.Indep {φ i}) :
    LooplessRank4Axioms N (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) where
  sym2 := fun a b ⟨h, hne⟩ => ⟨by rwa [pair_comm], hne.symm⟩
  ne2 := fun _ _ h => h.2
  sym3_12 := fun a b c ⟨h, h1, h2, h3⟩ =>
    ⟨by rwa [show ({b, a, c} : Set (Fin N)) = {a, b, c} by ext x; simp; tauto], h1.symm, h3, h2⟩
  sym3_23 := fun a b c ⟨h, h1, h2, h3⟩ =>
    ⟨by rwa [show ({a, c, b} : Set (Fin N)) = {a, b, c} by ext x; simp; tauto], h2, h1, h3.symm⟩
  sym4_12 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({b, a, c, d} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h1.symm, h4, h5, h2, h3, h6⟩
  sym4_23 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({a, c, b, d} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h2, h1, h3, h4.symm, h6, h5⟩
  sym4_34 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({a, b, d, c} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h1, h3, h2, h5, h4, h6.symm⟩
  hered43 := fun a b c d ⟨h, h1, h2, _, h4, _, _⟩ =>
    ⟨h.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto), h1, h2, h4⟩
  hered32 := fun a b c ⟨h, h1, _, _⟩ =>
    ⟨h.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto), h1⟩
  aug12 := fun a b c hab hac hbc ⟨hbcI, _⟩ => by
    have haI : (M.comap φ).Indep {a} := by
      rw [Matroid.comap_indep_iff, Set.image_singleton]
      exact ⟨hnl a, Set.injOn_singleton _ _⟩
    have hlt : ({a} : Set (Fin N)).encard < ({b, c} : Set (Fin N)).encard := by
      rw [Set.encard_singleton, Set.encard_pair hbc]; exact (by decide : (1 : ℕ∞) < 2)
    obtain ⟨e, he, haug⟩ := haI.exists_insert_of_encard_lt hbcI hlt
    rcases he.1 with rfl | rfl
    · left; refine ⟨?_, hab⟩
      rwa [show ({a, e} : Set (Fin N)) = insert e {a} by ext x; simp; tauto]
    · right; refine ⟨?_, hac⟩
      rwa [show ({a, e} : Set (Fin N)) = insert e {a} by ext x; simp; tauto]
  aug23 := fun f c d e hfc hfd hfe hcd hce hde ⟨hfcI, _⟩ ⟨hfdeI, _⟩ => by
    have hlt : ({f, c} : Set (Fin N)).encard < ({f, d, e} : Set (Fin N)).encard := by
      rw [Set.encard_pair hfc, encard3_of_ne hfd hfe hde]; exact (by decide : (2 : ℕ∞) < 3)
    obtain ⟨x, hx, haug⟩ := hfcI.exists_insert_of_encard_lt hfdeI hlt
    have hx_not_f : x ≠ f := fun h => hx.2 (by simp [h])
    rcases hx.1 with rfl | rfl | rfl
    · exact absurd rfl hx_not_f
    · left; refine ⟨?_, hfc, hfd, hcd⟩
      rwa [show ({f, c, x} : Set (Fin N)) = insert x {f, c} by ext z; simp; tauto]
    · right; refine ⟨?_, hfc, hfe, hce⟩
      rwa [show ({f, c, x} : Set (Fin N)) = insert x {f, c} by ext z; simp; tauto]
  aug34 := fun f0 f1 c d e h01 h0c h0d h0e h1c h1d h1e hcd hce hde ⟨h3I, _⟩ ⟨h4I, _⟩ => by
    have hlt : ({f0, f1, c} : Set (Fin N)).encard < ({f0, f1, d, e} : Set (Fin N)).encard := by
      rw [encard3_of_ne h01 h0c h1c, encard4_of_ne h01 h0d h0e h1d h1e hde]
      exact (by decide : (3 : ℕ∞) < 4)
    obtain ⟨x, hx, haug⟩ := h3I.exists_insert_of_encard_lt h4I hlt
    have hx_not_0 : x ≠ f0 := fun h => hx.2 (by simp [h])
    have hx_not_1 : x ≠ f1 := fun h => hx.2 (by simp [h])
    rcases hx.1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hx_not_0
    · exact absurd rfl hx_not_1
    · left; refine ⟨?_, h01, h0c, h0d, h1c, h1d, hcd⟩
      rwa [show ({f0, f1, c, x} : Set (Fin N)) = insert x {f0, f1, c} by ext z; simp; tauto]
    · right; refine ⟨?_, h01, h0c, h0e, h1c, h1e, hce⟩
      rwa [show ({f0, f1, c, x} : Set (Fin N)) = insert x {f0, f1, c} by ext z; simp; tauto]

lemma comapI2_of_indep2 {M : Matroid α} {N : ℕ} (φ : Fin N → α) {a b : Fin N}
    (hab : a ≠ b) (h : Indep2 M (φ a) (φ b)) : comapI2 M φ a b := by
  refine ⟨?_, hab⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b} : Set (Fin N)) = {φ a, φ b} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨h.1, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, Set.encard_pair h.2, Set.encard_pair hab]

lemma comapI3_of_indep3 {M : Matroid α} {N : ℕ} (φ : Fin N → α) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : Indep3 M (φ a) (φ b) (φ c)) :
    comapI3 M φ a b c := by
  refine ⟨?_, hab, hac, hbc⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b, c} : Set (Fin N)) = {φ a, φ b, φ c} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨h.1, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, encard3_of_ne h.2.1 h.2.2.1 h.2.2.2, encard3_of_ne hab hac hbc]

lemma comapI4_of_isBase {M : Matroid α} (hM : M.eRank = 4) {N : ℕ} (φ : Fin N → α)
    {a b c d : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : M.IsBase {φ a, φ b, φ c, φ d}) : comapI4 M φ a b c d := by
  refine ⟨?_, hab, hac, had, hbc, hbd, hcd⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b, c, d} : Set (Fin N)) = {φ a, φ b, φ c, φ d} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨hB.indep, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, hB.encard_eq_eRank, hM, encard4_of_ne hab hac had hbc hbd hcd]

lemma isBase_of_comapI4 {M : Matroid α} (hM : M.eRank = 4) {N : ℕ} (φ : Fin N → α)
    {a b c d : Fin N} (h : comapI4 M φ a b c d) : M.IsBase {φ a, φ b, φ c, φ d} := by
  rcases h with ⟨hI, hab, hac, had, hbc, hbd, hcd⟩
  rw [Matroid.comap_indep_iff] at hI
  have himg : φ '' ({a, b, c, d} : Set (Fin N)) = {φ a, φ b, φ c, φ d} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg] at hI
  rw [isBase_iff_indep_encard_eq hM]
  refine ⟨hI.1, ?_⟩
  rw [← himg, hI.2.encard_image, encard4_of_ne hab hac had hbc hbd hcd]; rfl

/-! #### Exact Finite CNF-UNSAT Predicates (Matching Pure-RUP LRAT Certificates) -/

/-- **Certificate P1 (`P1_14el_24swap`, 14 elements, 2,328 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P1_cnf()` in `anc/verify_rota_2sum_all.py`. -/
def P1_14el_24swap_UNSAT : Prop :=
  ∀ (I2 : Fin 14 → Fin 14 → Prop)
    (I3 : Fin 14 → Fin 14 → Fin 14 → Prop)
    (I4 : Fin 14 → Fin 14 → Fin 14 → Fin 14 → Prop),
    LooplessRank4Axioms 14 I2 I3 I4 →
    I4 0 1 3 6 → I4 0 2 5 8 → I4 0 4 7 9 → I4 10 11 12 13 → I4 0 4 5 6 →
    I3 0 2 3 → I3 0 7 8 →
    ∃ (u1 u2 v1 v2 v3 q2 q3 x0 x1 x2 x3 : Fin 14),
      ({u1, u2} : Set (Fin 14)) = {2, 3} ∧
      ({v1, v2, v3} : Set (Fin 14)) = {4, 5, 6} ∧
      ({q2, q3} : Set (Fin 14)) = {7, 8} ∧
      ({x0, x1, x2, x3} : Set (Fin 14)) = {10, 11, 12, 13} ∧
      I4 0 1 u2 x3 ∧ I4 0 u1 v3 x2 ∧ I4 0 v2 q3 x1 ∧ I4 x0 v1 q2 9

/-- **Certificate P3 (`P3_11el_k3m2`, 11 elements, 14,501 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P3_cnf()` in `anc/verify_rota_2sum_all.py`. -/
def P3_11el_k3m2_UNSAT : Prop :=
  ∀ (I2 : Fin 11 → Fin 11 → Prop)
    (I3 : Fin 11 → Fin 11 → Fin 11 → Prop)
    (I4 : Fin 11 → Fin 11 → Fin 11 → Fin 11 → Prop),
    LooplessRank4Axioms 11 I2 I3 I4 →
    I4 0 1 2 3 → I4 0 4 5 6 → I4 7 8 9 10 →
    ∃ (a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : Fin 11),
      ({a1, a2, a3} : Set (Fin 11)) = {1, 2, 3} ∧
      ({b1, b2, b3} : Set (Fin 11)) = {4, 5, 6} ∧
      ({c0, c1, c2, c3} : Set (Fin 11)) = {7, 8, 9, 10} ∧
      I4 0 b1 c2 a3 ∧ I4 0 c1 a2 b3 ∧ I4 c0 a1 b2 c3

/-- **Certificate P2 (`P2_15el_72R_p`, 15 elements, 45,738 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P2_cnf()` in `anc/verify_rota_2sum_all.py`.
Crucially omits `I2 0 10`, so `a₃ = f(2, 3) ∥ p` at `m = 2` is handled without any simplicity restriction! -/
def P2_15el_72R_p_UNSAT : Prop :=
  ∀ (I2 : Fin 15 → Fin 15 → Prop)
    (I3 : Fin 15 → Fin 15 → Fin 15 → Prop)
    (I4 : Fin 15 → Fin 15 → Fin 15 → Fin 15 → Prop),
    LooplessRank4Axioms 15 I2 I3 I4 →
    I4 0 1 4 7 → I4 0 3 6 9 → I4 2 5 8 10 → I4 11 12 13 14 → I4 0 5 6 7 →
    I3 2 3 4 → I3 0 8 9 →
    ∃ (u0 u1 u2 v1 v2 v3 q2 q3 x0 x1 x2 x3 : Fin 15),
      ({u0, u1, u2} : Set (Fin 15)) = {2, 3, 4} ∧
      ({v1, v2, v3} : Set (Fin 15)) = {5, 6, 7} ∧
      ({q2, q3} : Set (Fin 15)) = {8, 9} ∧
      ({x0, x1, x2, x3} : Set (Fin 15)) = {11, 12, 13, 14} ∧
      I4 0 1 u2 x3 ∧ I4 0 u1 v3 x2 ∧ I4 u0 v2 q3 x1 ∧ I4 x0 v1 q2 10

/-- **Companion Direct-Sum Certificate (`Insertion144_16el`, 16 elements, 27,818 pure-RUP LRAT lemmas, 0 RAT):** -/
def Insertion144_16el_UNSAT : Prop :=
  ∀ (I2 : Fin 16 → Fin 16 → Prop)
    (I3 : Fin 16 → Fin 16 → Fin 16 → Prop)
    (I4 : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Prop),
    LooplessRank4Axioms 16 I2 I3 I4 →
    I4 0 2 5 8 → I4 1 4 7 10 → I4 3 6 9 11 → I4 12 13 14 15 →
    I2 1 2 → I3 3 4 5 → I3 6 7 8 → I2 9 10 →
    ∃ (m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 p0 p1 p2 p3 : Fin 16),
      ({m0, m1} : Set (Fin 16)) = {1, 2} ∧
      ({u0, u1, u2} : Set (Fin 16)) = {3, 4, 5} ∧
      ({v0, v1, v2} : Set (Fin 16)) = {6, 7, 8} ∧
      ({q0, q1} : Set (Fin 16)) = {9, 10} ∧
      ({p0, p1, p2, p3} : Set (Fin 16)) = {12, 13, 14, 15} ∧
      I4 0 m1 u2 p3 ∧ I4 m0 u1 v2 p2 ∧ I4 u0 v1 q1 p1 ∧ I4 v0 q0 11 p0

/-- **Companion Direct-Sum Kernel-Verified Certificate (`Cyclic3_12el`, 12 elements, 780-lemma kernel refutation):** -/
def Cyclic3_12el_UNSAT : Prop :=
  ∀ (I2 : Fin 12 → Fin 12 → Prop)
    (I3 : Fin 12 → Fin 12 → Fin 12 → Prop)
    (I4 : Fin 12 → Fin 12 → Fin 12 → Fin 12 → Prop),
    LooplessRank4Axioms 12 I2 I3 I4 →
    I4 0 1 2 3 → I4 4 5 6 7 → I4 8 9 10 11 →
    ∃ (p0 a0 b0 q0 p1 a1 b1 q1 p2 a2 b2 q2 : Fin 12),
      ({p0, a0, b0, q0} : Set (Fin 12)) = {0, 1, 2, 3} ∧
      ({p1, a1, b1, q1} : Set (Fin 12)) = {4, 5, 6, 7} ∧
      ({p2, a2, b2, q2} : Set (Fin 12)) = {8, 9, 10, 11} ∧
      I4 p0 q0 a1 b2 ∧ I4 p1 q1 a2 b0 ∧ I4 p2 q2 a0 b1

/-- Clean `Prop`-typed bundle of the 5 finite rank-4 LRAT/kernel-verified refutations (ZERO custom axioms!). -/
structure Rank4LratBundle : Prop where
  hP1 : P1_14el_24swap_UNSAT
  hP2 : P2_15el_72R_p_UNSAT
  hP3 : P3_11el_k3m2_UNSAT
  hIns : Insertion144_16el_UNSAT
  hC3 : Cyclic3_12el_UNSAT

/-! #### Matroid-Level Predicates & Formal Pullback Proofs -/

def Rank4P1Pinned24Swap (M : Matroid α) : Prop :=
  ∀ (p a1 u1 u2 v1 v2 v3 q2 q3 a9 : α) (B : Set α),
    M.IsBase {p, a1, u2, v3} →
    M.IsBase {p, u1, v2, q3} →
    M.IsBase {p, v1, q2, a9} →
    M.IsBase B →
    M.IsBase {p, v1, v2, v3} →
    Indep3 M p u1 u2 →
    Indep3 M p q2 q3 →
    ∃ (u1' u2' v1' v2' v3' q2' q3' x0 x1 x2 x3 : α),
      ({u1', u2'} : Set α) = {u1, u2} ∧
      ({v1', v2', v3'} : Set α) = {v1, v2, v3} ∧
      ({q2', q3'} : Set α) = {q2, q3} ∧
      ({x0, x1, x2, x3} : Set α) = B ∧
      M.IsBase {p, a1, u2', x3} ∧
      M.IsBase {p, u1', v3', x2} ∧
      M.IsBase {p, v2', q3', x1} ∧
      M.IsBase {x0, v1', q2', a9}

def Rank4P3BaseK3M2 (M : Matroid α) : Prop :=
  ∀ (p : α) (B0 B1 B2 : Set α),
    M.IsBase B0 → M.IsBase B1 → M.IsBase B2 → p ∈ B0 → p ∈ B1 →
    ∃ (a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : α),
      ({p, a1, a2, a3} : Set α) = B0 ∧
      ({p, b1, b2, b3} : Set α) = B1 ∧
      ({c0, c1, c2, c3} : Set α) = B2 ∧
      M.IsBase {p, b1, c2, a3} ∧
      M.IsBase {p, c1, a2, b3} ∧
      M.IsBase {c0, a1, b2, c3}

def Rank4P2Pinned72Swap (M : Matroid α) : Prop :=
  ∀ (p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 : α) (B : Set α),
    M.IsBase {p, a1, u2, v3} →
    M.IsBase {p, u1, v2, q3} →
    M.IsBase {u0, v1, q2, a10} →
    M.IsBase B →
    M.IsBase {p, v1, v2, v3} →
    Indep3 M u0 u1 u2 →
    Indep3 M p q2 q3 →
    ∃ (u0' u1' u2' v1' v2' v3' q2' q3' x0 x1 x2 x3 : α),
      ({u0', u1', u2'} : Set α) = {u0, u1, u2} ∧
      ({v1', v2', v3'} : Set α) = {v1, v2, v3} ∧
      ({q2', q3'} : Set α) = {q2, q3} ∧
      ({x0, x1, x2, x3} : Set α) = B ∧
      M.IsBase {p, a1, u2', x3} ∧
      M.IsBase {p, u1', v3', x2} ∧
      M.IsBase {u0', v2', q3', x1} ∧
      M.IsBase {x0, v1', q2', a10}

def Rank4BasisInsertion (M : Matroid α) : Prop :=
  ∀ (dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 : α) (B : Set α),
    M.IsBase {dm2, m1, u2, v2} →
    M.IsBase {m0, u1, v1, q1} →
    M.IsBase {u0, v0, q0, a3} →
    M.IsBase B →
    Indep2 M m0 m1 →
    Indep3 M u0 u1 u2 →
    Indep3 M v0 v1 v2 →
    Indep2 M q0 q1 →
    ∃ (m0' m1' u0' u1' u2' v0' v1' v2' q0' q1' p0 p1 p2 p3 : α),
      ({m0', m1'} : Set α) = {m0, m1} ∧
      ({u0', u1', u2'} : Set α) = {u0, u1, u2} ∧
      ({v0', v1', v2'} : Set α) = {v0, v1, v2} ∧
      ({q0', q1'} : Set α) = {q0, q1} ∧
      ({p0, p1, p2, p3} : Set α) = B ∧
      M.IsBase {dm2, m1', u2', p3} ∧
      M.IsBase {m0', u1', v2', p2} ∧
      M.IsBase {u0', v1', q1', p1} ∧
      M.IsBase {v0', q0', a3, p0}

private lemma image_pair {β γ : Type*} (φ : β → γ) (a b : β) :
    φ '' ({a, b} : Set β) = {φ a, φ b} := by simp only [Set.image_insert_eq, Set.image_singleton]

private lemma image_triple {β γ : Type*} (φ : β → γ) (a b c : β) :
    φ '' ({a, b, c} : Set β) = {φ a, φ b, φ c} := by simp only [Set.image_insert_eq, Set.image_singleton]

private lemma image_quad {β γ : Type*} (φ : β → γ) (a b c d : β) :
    φ '' ({a, b, c, d} : Set β) = {φ a, φ b, φ c, φ d} := by simp only [Set.image_insert_eq, Set.image_singleton]

/-- Pullback of `P1_14el_24swap_UNSAT` to ANY rank-4 matroid `M`. -/
theorem rank4_p1_of_unsat (hP1 : P1_14el_24swap_UNSAT) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P1Pinned24Swap M := by
  intro p a1 u1 u2 v1 v2 v3 q2 q3 a9 B hD1 hD2 hD3 hB hB0 hu hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 14 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => u1 | 3 => u2
    | 4 => v1 | 5 => v2 | 6 => v3 | 7 => q2 | 8 => q3 | 9 => a9
    | 10 => b0 | 11 => b1 | 12 => b2 | _ => b3
  have hnl : ∀ i : Fin 14, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN1, hN2, hN3, hN4⟩ :=
    hP1 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hq)
  refine ⟨φ u1', φ u2', φ v1', φ v2', φ v3', φ q2', φ q3', φ x0, φ x1, φ x2, φ x3, ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2,
    isBase_of_comapI4 hM φ hN3, isBase_of_comapI4 hM φ hN4⟩
  · rw [← image_pair φ, hu_eq, image_pair]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hx_eq, image_quad]; exact hBeq.symm

/-- Pullback of `P3_11el_k3m2_UNSAT` to ANY rank-4 matroid `M`. -/
theorem rank4_p3_of_unsat (hP3 : P3_11el_k3m2_UNSAT) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P3BaseK3M2 M := by
  intro p B0 B1 B2 hB0 hB1 hB2 hp0 hp1
  have hsplit : ∀ B, M.IsBase B → p ∈ B → ∃ a1 a2 a3, B = {p, a1, a2, a3} := by
    intro B hB hp
    have hc : (B \ {p}).encard = 3 := by
      have h1 := Set.encard_insert_of_notMem (a := p) (s := B \ {p}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp, hB.encard_eq_eRank, hM] at h1
      cases h : (B \ {p}).encard with
      | top => rw [h] at h1; simp at h1
      | coe k =>
        rw [h] at h1
        have : k + 1 = 4 := by exact_mod_cast h1.symm
        have : k = 3 := by omega
        subst this; rfl
    obtain ⟨a1, a2, a3, _, _, _, hdiff⟩ := Set.encard_eq_three.mp hc
    exact ⟨a1, a2, a3, by rw [← Set.insert_eq_of_mem hp, ← Set.insert_sdiff_singleton, hdiff]⟩
  obtain ⟨a1, a2, a3, hB0eq⟩ := hsplit B0 hB0 hp0
  obtain ⟨b1, b2, b3, hB1eq⟩ := hsplit B1 hB1 hp1
  obtain ⟨c0, c1, c2, c3, _, _, _, _, _, _, hB2eq⟩ := isBase_rank4_exists hM hB2
  have hB0' : M.IsBase {p, a1, a2, a3} := hB0eq ▸ hB0
  have hB1' : M.IsBase {p, b1, b2, b3} := hB1eq ▸ hB1
  have hB2' : M.IsBase {c0, c1, c2, c3} := hB2eq ▸ hB2
  let φ : Fin 11 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b1 | 5 => b2 | 6 => b3
    | 7 => c0 | 8 => c1 | 9 => c2 | _ => c3
  have hnl : ∀ i : Fin 11, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨a1', a2', a3', b1', b2', b3', c0', c1', c2', c3', ha_eq, hb_eq, hc_eq, hN0, hN1, hN2⟩ :=
    hP3 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB1')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB2')
  refine ⟨φ a1', φ a2', φ a3', φ b1', φ b2', φ b3', φ c0', φ c1', φ c2', φ c3', ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN0, isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2⟩
  · rw [quad_union13, ← image_triple φ, ha_eq, image_triple, ← quad_union13]; exact hB0eq.symm
  · rw [quad_union13, ← image_triple φ, hb_eq, image_triple, ← quad_union13]; exact hB1eq.symm
  · rw [← image_quad φ, hc_eq, image_quad]; exact hB2eq.symm

/-- Pullback of `P2_15el_72R_p_UNSAT` to ANY rank-4 matroid `M` (explicitly allowing `a10 ∥ p`!). -/
theorem rank4_p2_of_unsat (hP2 : P2_15el_72R_p_UNSAT) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P2Pinned72Swap M := by
  intro p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 B hD1 hD2 hD3 hB hB0 hu hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 15 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => u0 | 3 => u1 | 4 => u2
    | 5 => v1 | 6 => v2 | 7 => v3 | 8 => q2 | 9 => q3 | 10 => a10
    | 11 => b0 | 12 => b1 | 13 => b2 | _ => b3
  have hnl : ∀ i : Fin 15, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨u0', u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN1, hN2, hN3, hN4⟩ :=
    hP2 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hq)
  refine ⟨φ u0', φ u1', φ u2', φ v1', φ v2', φ v3', φ q2', φ q3', φ x0, φ x1, φ x2, φ x3,
    ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2,
    isBase_of_comapI4 hM φ hN3, isBase_of_comapI4 hM φ hN4⟩
  · rw [← image_triple φ, hu_eq, image_triple]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hx_eq, image_quad]; exact hBeq.symm

/-- Pullback of `Insertion144_16el_UNSAT` to ANY rank-4 matroid `M`. -/
theorem rank4_insertion_of_unsat (hIns : Insertion144_16el_UNSAT) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4BasisInsertion M := by
  intro dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 B hD1 hD2 hD3 hB hm hu hv hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 16 → α := fun i =>
    match i.val with
    | 0 => dm2 | 1 => m0 | 2 => m1 | 3 => u0 | 4 => u1 | 5 => u2
    | 6 => v0 | 7 => v1 | 8 => v2 | 9 => q0 | 10 => q1 | 11 => a3
    | 12 => b0 | 13 => b1 | 14 => b2 | _ => b3
  have hnl : ∀ i : Fin 16, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨m0', m1', u0', u1', u2', v0', v1', v2', q0', q1', p0, p1, p2, p3,
    hm_eq, hu_eq, hv_eq, hq_eq, hp_eq, hN0, hN1, hN2, hN3⟩ :=
    hIns (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB')
      (comapI2_of_indep2 φ (by decide) hm)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hv)
      (comapI2_of_indep2 φ (by decide) hq)
  refine ⟨φ m0', φ m1', φ u0', φ u1', φ u2', φ v0', φ v1', φ v2', φ q0', φ q1',
    φ p0, φ p1, φ p2, φ p3, ?_, ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN0, isBase_of_comapI4 hM φ hN1,
    isBase_of_comapI4 hM φ hN2, isBase_of_comapI4 hM φ hN3⟩
  · rw [← image_pair φ, hm_eq, image_pair]; rfl
  · rw [← image_triple φ, hu_eq, image_triple]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hp_eq, image_quad]; exact hBeq.symm

/-- Pullback of `Cyclic3_12el_UNSAT` to `HasCyclicBand M 4 3` for ANY rank-4 matroid `M`. -/
theorem rank4_cyclic3_of_unsat (hC3 : Cyclic3_12el_UNSAT) {M : Matroid α} (hM : M.eRank = 4) :
    HasCyclicBand M 4 3 := by
  apply hasCyclicBand_of_range hM
  intro B hB
  obtain ⟨a0, a1, a2, a3, _, _, _, _, _, _, hB0⟩ := isBase_rank4_exists hM (hB 0)
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hB1⟩ := isBase_rank4_exists hM (hB 1)
  obtain ⟨c0, c1, c2, c3, _, _, _, _, _, _, hB2⟩ := isBase_rank4_exists hM (hB 2)
  have hB0' : M.IsBase {a0, a1, a2, a3} := hB0 ▸ hB 0
  have hB1' : M.IsBase {b0, b1, b2, b3} := hB1 ▸ hB 1
  have hB2' : M.IsBase {c0, c1, c2, c3} := hB2 ▸ hB 2
  let φ : Fin 12 → α := fun i =>
    match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b0 | 5 => b1 | 6 => b2 | 7 => b3
    | 8 => c0 | 9 => c1 | 10 => c2 | _ => c3
  have hnl : ∀ i : Fin 12, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨p0, x0, y0, q0, p1, x1, y1, q1, p2, x2, y2, q2, he0, he1, he2, hN0, hN1, hN2⟩ :=
    hC3 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB1')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB2')
  let f : Fin 3 → Fin 4 → α := fun i d =>
    match i.val, d.val with
    | 0, 0 => φ p0 | 0, 1 => φ x0 | 0, 2 => φ y0 | 0, _ => φ q0
    | 1, 0 => φ p1 | 1, 1 => φ x1 | 1, 2 => φ y1 | 1, _ => φ q1
    | _, 0 => φ p2 | _, 1 => φ x2 | _, 2 => φ y2 | _, _ => φ q2
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · rw [range_fin4_eq]; fin_cases i
    · change ({φ p0, φ x0, φ y0, φ q0} : Set α) = B 0
      rw [← image_quad φ, he0, image_quad]; exact hB0.symm
    · change ({φ p1, φ x1, φ y1, φ q1} : Set α) = B 1
      rw [← image_quad φ, he1, image_quad]; exact hB1.symm
    · change ({φ p2, φ x2, φ y2, φ q2} : Set α) = B 2
      rw [← image_quad φ, he2, image_quad]; exact hB2.symm
  · rw [range_diag4 (by decide)]; fin_cases j
    · change M.IsBase {φ p0, φ x1, φ y2, φ q0}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN0
    · change M.IsBase {φ p1, φ x2, φ y0, φ q1}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN1
    · change M.IsBase {φ p2, φ x0, φ y1, φ q2}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN2

end Rank4Pullback

/-! ### Section 2: Theorem B3 — Rank-4 Pinned Cyclic-Band Packing (`k ≥ 4`, `0 ≤ m ≤ k`) -/

section TheoremB3

variable {α : Type*}

/-- **Pin-Preserving Rank-4 Unpinned Insertion Step (`k → k + 1`, `k ≥ 3`):**
Applies `Rank4BasisInsertion M` across the seam between row `k - 1` and row `0`.
Crucially, **column `0` of EVERY row `0 ≤ i < k - 2` is completely untouched**! -/
theorem rank4_insert_preserving_pins {M : Matroid α} (hM : M.eRank = 4)
    (hins : Rank4BasisInsertion M) {k : ℕ} (hk : 3 ≤ k)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) (B_new : Set α) (hB_new : M.IsBase B_new)
    (f : Fin k → Fin 4 → α)
    (hfrow : ∀ i, Set.range (f i) = B i)
    (hfcol : ∀ j : Fin k, M.IsBase (Set.range fun d : Fin 4 =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) :
    ∃ f' : Fin (k + 1) → Fin 4 → α,
      (∀ i : Fin k, Set.range (f' ⟨i.val, by omega⟩) = B i) ∧
      Set.range (f' ⟨k, by omega⟩) = B_new ∧
      (∀ i : Fin k, i.val < k - 2 → f' ⟨i.val, by omega⟩ 0 = f i 0) ∧
      (∀ j : Fin (k + 1), M.IsBase (Set.range fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let ik3 : Fin k := ⟨k - 3, by omega⟩
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  let ik1 : Fin k := ⟨k - 1, by omega⟩
  let d0 : Fin 4 := 0
  let d1 : Fin 4 := 1
  let d2 : Fin 4 := 2
  let d3 : Fin 4 := 3
  set dm2 := f ik3 d0
  set m0 := f ik2 d0
  set m1 := f ik2 d1
  set u0 := f ik1 d0
  set u1 := f ik1 d1
  set u2 := f ik1 d2
  set v0 := f i0 d1
  set v1 := f i0 d2
  set v2 := f i0 d3
  set q0 := f i1 d2
  set q1 := f i1 d3
  set a3 := f i2 d3
  have hD1 : M.IsBase {dm2, m1, u2, v2} := by
    have h := hfcol ik3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik3.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik3.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (by dsimp [ik3, ik2]; rw [show k - 3 + 1 = k - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik3.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik3, ik1]; rw [show k - 3 + 2 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(ik3.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik3, i0]; rw [show k - 3 + 3 = k by omega, Nat.mod_self])
    rw [e0, e1, e2, e3] at h; exact h
  have hD2 : M.IsBase {m0, u1, v1, q1} := by
    have h := hfcol ik2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik2, ik1]; rw [show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik2, i0]; rw [show k - 2 + 2 = k by omega, Nat.mod_self])
    have e3 : (⟨(ik2.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik2, i1]; rw [show k - 2 + 3 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hD3 : M.IsBase {u0, v0, q0, a3} := by
    have h := hfcol ik1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
    have e2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik1, i1]; rw [show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(ik1.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i2 :=
      Fin.ext (by dsimp [ik1, i2]; rw [show k - 1 + 3 = 2 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hfinj : ∀ i : Fin k, Function.Injective (f i) := fun i =>
    injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM)
  have hrow_indep : ∀ i : Fin k, M.Indep (Set.range (f i)) := fun i => (hfrow i).symm ▸ (hB i).indep
  have hm_ind : Indep2 M m0 m1 :=
    ⟨(hrow_indep ik2).subset (by rintro _ (rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩),
     fun h => absurd (hfinj ik2 h) (by decide)⟩
  have hu_ind : Indep3 M u0 u1 u2 :=
    ⟨(hrow_indep ik1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
     fun h => absurd (hfinj ik1 h) (by decide),
     fun h => absurd (hfinj ik1 h) (by decide),
     fun h => absurd (hfinj ik1 h) (by decide)⟩
  have hv_ind : Indep3 M v0 v1 v2 :=
    ⟨(hrow_indep i0).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
     fun h => absurd (hfinj i0 h) (by decide),
     fun h => absurd (hfinj i0 h) (by decide),
     fun h => absurd (hfinj i0 h) (by decide)⟩
  have hq_ind : Indep2 M q0 q1 :=
    ⟨(hrow_indep i1).subset (by rintro _ (rfl | rfl); exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
     fun h => absurd (hfinj i1 h) (by decide)⟩
  obtain ⟨m0', m1', u0', u1', u2', v0', v1', v2', q0', q1', p0, p1, p2, p3,
    hm_eq, hu_eq, hv_eq, hq_eq, hp_eq, hN0, hN1, hN2, hN3⟩ :=
    hins dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 B_new hD1 hD2 hD3 hB_new hm_ind hu_ind hv_ind hq_ind
  let f1 : Fin k → Fin 4 → α := fun i d =>
    if i = ik2 then if d = d0 then m0' else if d = d1 then m1' else f i d else f i d
  let f2 : Fin k → Fin 4 → α := fun i d =>
    if i = ik1 then if d = d0 then u0' else if d = d1 then u1' else if d = d2 then u2' else f1 i d else f1 i d
  let f3 : Fin k → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v0' else if d = d2 then v1' else if d = d3 then v2' else f2 i d else f2 i d
  let f4 : Fin k → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q0' else if d = d3 then q1' else f3 i d else f3 i d
  let f' : Fin (k + 1) → Fin 4 → α := fun i d =>
    if hlt : i.val < k then f4 ⟨i.val, hlt⟩ d
    else match d.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = ik2
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have c0 : f1 ik2 d0 = m0' := by simp [f1]
      have c1 : f1 ik2 d1 = m1' := by simp [f1, d0, d1]
      have c2 : f1 ik2 d2 = f ik2 d2 := by simp [f1, d0, d1, d2]
      have c3 : f1 ik2 d3 = f ik2 d3 := by simp [f1, d0, d1, d3]
      change ({f1 ik2 d0, f1 ik2 d1, f1 ik2 d2, f1 ik2 d3} : Set α) = {f ik2 d0, f ik2 d1, f ik2 d2, f ik2 d3}
      rw [c0, c1, c2, c3, quad_union22, quad_union22, hm_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = ik1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : ik1 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik1, ik2] at this; omega
      have hf1 : ∀ d, f1 ik1 d = f ik1 d := fun d => by simp [f1, hne]
      have c0 : f2 ik1 d0 = u0' := by simp [f2]
      have c1 : f2 ik1 d1 = u1' := by simp [f2, d0, d1]
      have c2 : f2 ik1 d2 = u2' := by simp [f2, d0, d1, d2]
      have c3 : f2 ik1 d3 = f1 ik1 d3 := by simp [f2, d0, d1, d2, d3]
      change ({f2 ik1 d0, f2 ik1 d1, f2 ik1 d2, f2 ik1 d3} : Set α) = {f1 ik1 d0, f1 ik1 d1, f1 ik1 d2, f1 ik1 d3}
      rw [c0, c1, c2, c3, hf1 d0, hf1 d1, hf1 d2, quad_union31, quad_union31, hu_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne1 : i0 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik1] at this; omega
      have hne2 : i0 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik2] at this; omega
      have hf2 : ∀ d, f2 i0 d = f i0 d := fun d => by simp [f2, f1, hne1, hne2]
      have c0 : f3 i0 d0 = f2 i0 d0 := by simp [f3, d0, d1, d2, d3]
      have c1 : f3 i0 d1 = v0' := by simp [f3]
      have c2 : f3 i0 d2 = v1' := by simp [f3, d1, d2]
      have c3 : f3 i0 d3 = v2' := by simp [f3, d1, d2, d3]
      change ({f3 i0 d0, f3 i0 d1, f3 i0 d2, f3 i0 d3} : Set α) = {f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3}
      rw [c0, c1, c2, c3, hf2 d1, hf2 d2, hf2 d3, quad_union13, quad_union13, hv_eq]
    · simp [f3, hi]
  have hr4 : ∀ i, Set.range (f4 i) = Set.range (f3 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i1, ik1] at this; omega
      have hf3_2 : f3 i1 d2 = q0 := by
        simp only [f3, f2, f1, hne0, hne1, ite_false]
        by_cases h12 : i1 = ik2 <;> simp [h12, q0, d0, d1, d2]
      have hf3_3 : f3 i1 d3 = q1 := by
        simp only [f3, f2, f1, hne0, hne1, ite_false]
        by_cases h12 : i1 = ik2 <;> simp [h12, q1, d0, d1, d3]
      have c0 : f4 i1 d0 = f3 i1 d0 := by simp [f4, d0, d2, d3]
      have c1 : f4 i1 d1 = f3 i1 d1 := by simp [f4, d1, d2, d3]
      have c2 : f4 i1 d2 = q0' := by simp [f4]
      have c3 : f4 i1 d3 = q1' := by simp [f4, d2, d3]
      change ({f4 i1 d0, f4 i1 d1, f4 i1 d2, f4 i1 d3} : Set α) = {f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3}
      rw [c0, c1, c2, c3, hf3_2, hf3_3, quad_union22, quad_union22, hq_eq]
    · simp [f4, hi]
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    have hfeq : f' ⟨i.val, by omega⟩ = f4 i := by funext d; simp [f', i.isLt]
    rw [hfeq, hr4, hr3, hr2, hr1, hfrow]
  · rw [range_fin4_eq]
    have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2, f' ⟨k, by omega⟩ 3} : Set α) =
        {p0, p1, p2, p3} := by simp [f']
    rw [heq, hp_eq]
  · intro i hilt
    have hne_k1 : i ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik1] at this; omega
    have hne_k2 : i ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik2] at this; omega
    dsimp only [f']; rw [dite_eq_left i.isLt]
    change f4 i d0 = f i d0
    simp [f4, f3, f2, f1, hne_k1, hne_k2, d0, d1, d2, d3]
  · intro j
    have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
    have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
    have hne_k1_0 : ik1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i0] at this; omega
    have hne_k1_1 : ik1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i1] at this; omega
    have hne_k1_k2 : ik1 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik1, ik2] at this; omega
    have hne_k2_0 : ik2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik2, i0] at this; omega
    have hne_k3_k1 : ik3 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik3, ik1] at this; omega
    have hne_k3_k2 : ik3 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik3, ik2] at this; omega
    by_cases hj_old : j.val + 3 < k
    · let j0 : Fin k := ⟨j.val, by omega⟩
      have heq : Set.range (fun d : Fin 4 =>
          f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d) =
          Set.range (fun d : Fin 4 =>
            f ⟨(j0.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) := by
        congr 1; funext d
        have hmod1 : (j.val + d.val) % (k + 1) = j.val + d.val :=
          Nat.mod_eq_of_lt (by have := d.isLt; omega)
        have hmod2 : (j0.val + d.val) % k = j.val + d.val :=
          Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
        have hlt_jd : j.val + d.val < k := by have := d.isLt; omega
        simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
        set r : Fin k := ⟨j.val + d.val, hlt_jd⟩
        fin_cases d
        · have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          have hr_k2 : r ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [r, ik2] at this; omega
          simp [f4, f3, f2, f1, hr_k1, hr_k2, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          have hr_k2 : r ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [r, ik2] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_k1, hr_k2, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
          have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_1, hr_k1, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_1, d0, d1, d2, d3]
      rw [heq]; exact hfcol j0
    · rw [range_diag4 (by omega)]
      have hj_cases : j.val = k - 3 ∨ j.val = k - 2 ∨ j.val = k - 1 ∨ j.val = k := by
        have := j.isLt; omega
      rcases hj_cases with hj | hj | hj | hj
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 3, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 1 = k - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 2 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 3 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 3, by omega⟩ 0 = dm2 := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik3 d0 = dm2
          simp [f4, f3, f2, f1, hne_k3_k1, hne_k3_k2, dm2, d0, d1, d2, d3]
        have c1 : f' ⟨k - 2, by omega⟩ 1 = m1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik2 d1 = m1'
          simp [f4, f3, f2, f1, hne_k2_0, hne_k1_k2.symm, d0, d1, d2, d3]
        have c2 : f' ⟨k - 1, by omega⟩ 2 = u2' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d2 = u2'
          simp [f4, f3, f2, hne_k1_1, hne_k1_0, d0, d1, d2, d3]
        have c3 : f' ⟨k, by omega⟩ 3 = p3 := by simp [f']
        rw [c0, c1, c2, c3]; exact hN0
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 2 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 3 = k + 1 by omega, Nat.mod_self])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 2, by omega⟩ 0 = m0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik2 d0 = m0'
          simp [f4, f3, f2, f1, hne_k1_k2.symm, d0, d1, d2, d3]
        have c1 : f' ⟨k - 1, by omega⟩ 1 = u1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d1 = u1'
          simp [f4, f3, f2, hne_k1_0, d0, d1, d2, d3]
        have c2 : f' ⟨k, by omega⟩ 2 = p2 := by simp [f']
        have c3 : f' ⟨0, by omega⟩ 3 = v2' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d3 = v2'
          simp [f4, f3, hne_0_1, d1, d2, d3]
        rw [c0, c1, c2, c3, quad_swap34]; exact hN1
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 2 = k + 1 by omega, Nat.mod_self])
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 3 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 1, by omega⟩ 0 = u0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d0 = u0'
          simp [f4, f3, f2, d0, d1, d2, d3]
        have c1 : f' ⟨k, by omega⟩ 1 = p1 := by simp [f']
        have c2 : f' ⟨0, by omega⟩ 2 = v1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d2 = v1'
          simp [f4, f3, hne_0_1, d1, d2, d3]
        have c3 : f' ⟨1, by omega⟩ 3 = q1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i1 d3 = q1'
          simp [f4, d2, d3]
        rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, Nat.mod_self])
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k + 2 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k + 3 = 2 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k, by omega⟩ 0 = p0 := by simp [f']
        have c1 : f' ⟨0, by omega⟩ 1 = v0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d1 = v0'
          simp [f4, f3, d1, d2, d3]
        have c2 : f' ⟨1, by omega⟩ 2 = q0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i1 d2 = q0'
          simp [f4, d2, d3]
        have c3 : f' ⟨2, by omega⟩ 3 = a3 := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i2 d3 = a3
          simp [f4, f3, f2, f1, hne_2_1, hne_2_0, a3, d0, d1, d2, d3]
        rw [c0, c1, c2, c3, quad_perm_2341]; exact hN3

/-- Rank-4 ordinary cyclic band for ALL `k ≥ 3`. -/
theorem rank4_cyclic_band {M : Matroid α} (hM : M.eRank = 4) (hcert : Rank4LratBundle)
    {k : ℕ} (hk : 3 ≤ k) : HasCyclicBand M 4 k := by
  have hins := rank4_insertion_of_unsat hcert.hIns hM
  induction k, hk using Nat.le_induction with
  | base => exact rank4_cyclic3_of_unsat hcert.hC3 hM
  | succ k hk ih =>
    apply hasCyclicBand_of_range hM
    intro B hB
    obtain ⟨f, hfrow, hfcol⟩ := ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
    obtain ⟨f', hf'sub, hf'k, _, hf'col⟩ :=
      rank4_insert_preserving_pins hM hins hk (fun i => B ⟨i.val, by omega⟩)
        (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
        f (fun i => (hfrow i).2) hfcol
    refine ⟨f', fun i => ?_, hf'col⟩
    by_cases hi : i.val < k
    · exact hf'sub ⟨i.val, hi⟩
    · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hik]; exact hf'k

/-- **P1 Step (`m` pinned → `m` pinned + `1` unpinned, `m ≥ 3`):** -/
theorem rank4_p1_step {M : Matroid α} (hM : M.eRank = 4) (hP1 : Rank4P1Pinned24Swap M)
    {m : ℕ} (hm : 3 ≤ m) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p (m + 1) m := by
  intro B hB hpin
  -- All-pinned `m × 4` band via M / {p} + unconditional `rank3_cyclic_band`!
  obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
    all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank3_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
      (fun i : Fin m => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      (fun i hi => hpin ⟨i.val, by omega⟩ hi)
  have hp_eq : ∀ i : Fin m, f i 0 = p := fun i => hfpin (by decide) i i.isLt
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let im3 : Fin m := ⟨m - 3, by omega⟩
  let im2 : Fin m := ⟨m - 2, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let d0 : Fin 4 := 0; let d1 : Fin 4 := 1; let d2 : Fin 4 := 2; let d3 : Fin 4 := 3
  set a1 := f im2 d1; set u1 := f im1 d1; set u2 := f im1 d2
  set v1 := f i0 d1; set v2 := f i0 d2; set v3 := f i0 d3
  set q2 := f i1 d2; set q3 := f i1 d3; set a9 := f i2 d3
  have hD1 : M.IsBase {p, a1, u2, v3} := by
    have h := hfcol im3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im3.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im3.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 :=
      Fin.ext (by dsimp [im3, im2]; rw [show m - 3 + 1 = m - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(im3.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (by dsimp [im3, im1]; rw [show m - 3 + 2 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(im3.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im3, i0]; rw [show m - 3 + 3 = m by omega, Nat.mod_self])
    rw [e0, e1, e2, e3, hp_eq im3] at h; exact h
  have hD2 : M.IsBase {p, u1, v2, q3} := by
    have h := hfcol im2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (by dsimp [im2, im1]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(im2.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im2, i0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self])
    have e3 : (⟨(im2.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
      Fin.ext (by dsimp [im2, i1]; rw [show m - 2 + 3 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq im2] at h; exact h
  have hD3 : M.IsBase {p, v1, q2, a9} := by
    have h := hfcol im1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im1.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
    have e2 : (⟨(im1.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
      Fin.ext (by dsimp [im1, i1]; rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(im1.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i2 :=
      Fin.ext (by dsimp [im1, i2]; rw [show m - 1 + 3 = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq im1] at h; exact h
  have hB0 : M.IsBase {p, v1, v2, v3} := by
    have hr := (hfrow i0).2; rw [range_fin4_eq, hp_eq i0] at hr; rw [hr]; exact hB ⟨0, by omega⟩
  have hrow_ind : ∀ i : Fin m, M.Indep (Set.range (f i)) := fun i => (hfrow i).2.symm ▸ (hB ⟨i.val, by omega⟩).indep
  have hu_ind : Indep3 M p u1 u2 := by
    rw [← hp_eq im1]
    exact ⟨(hrow_ind im1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
      fun h => absurd ((hfrow im1).1 h) (by decide),
      fun h => absurd ((hfrow im1).1 h) (by decide),
      fun h => absurd ((hfrow im1).1 h) (by decide)⟩
  have hq_ind : Indep3 M p q2 q3 := by
    rw [← hp_eq i1]
    exact ⟨(hrow_ind i1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide)⟩
  obtain ⟨u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN0, hN1, hN2, hN3⟩ :=
    hP1 p a1 u1 u2 v1 v2 v3 q2 q3 a9 (B ⟨m, by omega⟩) hD1 hD2 hD3 (hB ⟨m, by omega⟩) hB0 hu_ind hq_ind
  -- Cell-disjoint sequential updates (all preserve col 0 = p for ALL rows i < m!)
  let f1 : Fin m → Fin 4 → α := fun i d =>
    if i = im1 then if d = d1 then u1' else if d = d2 then u2' else f i d else f i d
  let f2 : Fin m → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v1' else if d = d2 then v2' else if d = d3 then v3' else f1 i d else f1 i d
  let f3 : Fin m → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q2' else if d = d3 then q3' else f2 i d else f2 i d
  let f' : Fin (m + 1) → Fin 4 → α := fun i d =>
    if hi : i.val < m then f3 ⟨i.val, hi⟩ d
    else match d.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = im1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      change ({f1 im1 d0, f1 im1 d1, f1 im1 d2, f1 im1 d3} : Set α) = {f im1 d0, f im1 d1, f im1 d2, f im1 d3}
      have c0 : f1 im1 d0 = f im1 d0 := by simp [f1, d0, d1, d2]
      have c1 : f1 im1 d1 = u1' := by simp [f1]
      have c2 : f1 im1 d2 = u2' := by simp [f1, d1, d2]
      have c3 : f1 im1 d3 = f im1 d3 := by simp [f1, d1, d2, d3]
      have hmid : ∀ a b c d : α, ({a, b, c, d} : Set α) = {b, c} ∪ {a, d} := fun a b c d => by
        ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
      rw [c0, c1, c2, c3, hmid, hmid (f im1 d0), hu_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : i0 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [i0, im1] at this; omega
      have hf1 : ∀ d, f1 i0 d = f i0 d := fun d => by simp [f1, hne]
      change ({f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3} : Set α) = {f1 i0 d0, f1 i0 d1, f1 i0 d2, f1 i0 d3}
      have c0 : f2 i0 d0 = f1 i0 d0 := by simp [f2, d0, d1, d2, d3]
      have c1 : f2 i0 d1 = v1' := by simp [f2]
      have c2 : f2 i0 d2 = v2' := by simp [f2, d1, d2]
      have c3 : f2 i0 d3 = v3' := by simp [f2, d1, d2, d3]
      rw [c0, c1, c2, c3, hf1 d1, hf1 d2, hf1 d3, quad_union13, quad_union13, hv_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [i1, im1] at this; omega
      have hf2_2 : f2 i1 d2 = q2 := by simp [f2, f1, hne0, hne1, q2]
      have hf2_3 : f2 i1 d3 = q3 := by simp [f2, f1, hne0, hne1, q3]
      change ({f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3} : Set α) = {f2 i1 d0, f2 i1 d1, f2 i1 d2, f2 i1 d3}
      have c0 : f3 i1 d0 = f2 i1 d0 := by simp [f3, d0, d2, d3]
      have c1 : f3 i1 d1 = f2 i1 d1 := by simp [f3, d1, d2, d3]
      have c2 : f3 i1 d2 = q2' := by simp [f3]
      have c3 : f3 i1 d3 = q3' := by simp [f3, d2, d3]
      rw [c0, c1, c2, c3, hf2_2, hf2_3, quad_union22, quad_union22, hq_eq]
    · simp [f3, hi]
  have hf'row : ∀ i, Set.range (f' i) = B i := by
    intro i; by_cases hi : i.val < m
    · have hfeq : f' i = f3 ⟨i.val, hi⟩ := by funext d; simp [f', hi]
      rw [hfeq, hr3, hr2, hr1, (hfrow ⟨i.val, hi⟩).2]
    · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [him, range_fin4_eq]
      have heq : ({f' ⟨m, by omega⟩ 0, f' ⟨m, by omega⟩ 1, f' ⟨m, by omega⟩ 2, f' ⟨m, by omega⟩ 3} : Set α) =
          {x0, x1, x2, x3} := by simp [f']
      rw [heq, hx_eq]
  have hf3_0 : ∀ i : Fin m, f3 i d0 = p := fun i => by
    have h01 : d0 ≠ d1 := by decide
    have h02 : d0 ≠ d2 := by decide
    have h03 : d0 ≠ d3 := by decide
    simp only [f3, f2, f1, h01, h02, h03, ite_false, ite_self]
    exact hp_eq i
  refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
    fun _ i hi => by dsimp only [f']; rw [dite_eq_left hi]; exact hf3_0 ⟨i.val, hi⟩, fun j => ?_⟩
  have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
  have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
  have hne_m1_0 : im1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [im1, i0] at this; omega
  have hne_m1_1 : im1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [im1, i1] at this; omega
  have hne_m2_0 : im2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [im2, i0] at this; omega
  have hne_m2_m1 : im2 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [im2, im1] at this; omega
  by_cases hj_old : j.val + 3 < m
  · let j0 : Fin m := ⟨j.val, by omega⟩
    have heq : Set.range (fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (m + 1), Nat.mod_lt _ (by omega)⟩ d) =
        Set.range (fun d : Fin 4 => f ⟨(j0.val + d.val) % m, Nat.mod_lt _ (by omega)⟩ d) := by
      congr 1; funext d
      have hmod1 : (j.val + d.val) % (m + 1) = j.val + d.val := Nat.mod_eq_of_lt (by have := d.isLt; omega)
      have hmod2 : (j0.val + d.val) % m = j.val + d.val := Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
      have hlt_jd : j.val + d.val < m := by have := d.isLt; omega
      simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
      set r : Fin m := ⟨j.val + d.val, hlt_jd⟩
      fin_cases d
      · simp [f3, f2, f1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_m1 : r ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [r, im1] at this; omega
        simp [f3, f2, f1, hr_0, hr_m1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        have hr_m1 : r ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [r, im1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, hr_m1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, d1, d2, d3]
    rw [heq]; exact hfcol j0
  · rw [range_diag4 (by omega)]
    have hj_cases : j.val = m - 3 ∨ j.val = m - 2 ∨ j.val = m - 1 ∨ j.val = m := by have := j.isLt; omega
    rcases hj_cases with hj | hj | hj | hj
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 3, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 1 = m - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 2 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 3 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 3, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im3
      have c1 : f' ⟨m - 2, by omega⟩ 1 = a1 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im2 d1 = a1
        simp [f3, f2, f1, hne_m2_0, hne_m2_m1, a1, d1, d2, d3]
      have c2 : f' ⟨m - 1, by omega⟩ 2 = u2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im1 d2 = u2'
        simp [f3, f2, f1, hne_m1_1, hne_m1_0, d1, d2, d3]
      have c3 : f' ⟨m, by omega⟩ 3 = x3 := by simp [f']
      rw [c0, c1, c2, c3]; exact hN0
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 3 = m + 1 by omega, Nat.mod_self])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 2, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im2
      have c1 : f' ⟨m - 1, by omega⟩ 1 = u1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im1 d1 = u1'
        simp [f3, f2, f1, hne_m1_0, d1, d2, d3]
      have c2 : f' ⟨m, by omega⟩ 2 = x2 := by simp [f']
      have c3 : f' ⟨0, by omega⟩ 3 = v3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d3 = v3'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_swap34]; exact hN1
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 3 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 1, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im1
      have c1 : f' ⟨m, by omega⟩ 1 = x1 := by simp [f']
      have c2 : f' ⟨0, by omega⟩ 2 = v2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d2 = v2'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      have c3 : f' ⟨1, by omega⟩ 3 = q3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d3 = q3'
        simp [f3, d2, d3]
      rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 3 = 2 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m, by omega⟩ 0 = x0 := by simp [f']
      have c1 : f' ⟨0, by omega⟩ 1 = v1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d1 = v1'
        simp [f3, f2, d1, d2, d3]
      have c2 : f' ⟨1, by omega⟩ 2 = q2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d2 = q2'
        simp [f3, d2, d3]
      have c3 : f' ⟨2, by omega⟩ 3 = a9 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i2 d3 = a9
        simp [f3, f2, f1, hne_2_1, hne_2_0, a9, d1, d2, d3]
      rw [c0, c1, c2, c3]; exact hN3

/-- **P3 Base (`m = 2, k = 3`):** -/
theorem rank4_p3_base {M : Matroid α} (hM : M.eRank = 4) (hP3 : Rank4P3BaseK3M2 M) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p 3 2 := by
  intro B hB hpin
  obtain ⟨a1, a2, a3, b1, b2, b3, c0, c1, c2, c3, hB0, hB1, hB2, hD0, hD1, hD2⟩ :=
    hP3 p (B 0) (B 1) (B 2) (hB 0) (hB 1) (hB 2) (hpin 0 (by decide)) (hpin 1 (by decide))
  let f : Fin 3 → Fin 4 → α := fun i d =>
    match i.val, d.val with
    | 0, 0 => p | 0, 1 => a1 | 0, 2 => a2 | 0, _ => a3
    | 1, 0 => p | 1, 1 => b1 | 1, 2 => b2 | 1, _ => b3
    | _, 0 => c0 | _, 1 => c1 | _, 2 => c2 | _, _ => c3
  have hfrow : ∀ i, Set.range (f i) = B i := fun i => by
    rw [range_fin4_eq]; fin_cases i
    · exact hB0
    · exact hB1
    · exact hB2
  refine ⟨f, fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i hi => by fin_cases i <;> simp_all [f], fun j => ?_⟩
  rw [range_diag4 (by decide)]; fin_cases j
  · exact hD0
  · exact hD1
  · exact hD2

/-- **P2 Step (`m` pinned + `1` unpinned → `m` pinned + `2` unpinned, ALL `m ≥ 2`):** -/
theorem rank4_p2_step {M : Matroid α} (hM : M.eRank = 4) (hP2 : Rank4P2Pinned72Swap M)
    {m : ℕ} (hm : 2 ≤ m) (p : α)
    (hprev : HasContiguousPinnedCyclicBand M 4 p (m + 1) m) :
    HasContiguousPinnedCyclicBand M 4 p (m + 2) m := by
  intro B hB hpin
  set k := m + 1
  obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
    hprev (fun i : Fin k => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      (fun i hi => hpin ⟨i.val, by omega⟩ hi)
  have hp_eq : ∀ i : Fin k, i.val < m → f i 0 = p := fun i hi => hfpin (by decide) i hi
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let ik3 : Fin k := ⟨m - 2, by omega⟩
  let ik2 : Fin k := ⟨m - 1, by omega⟩
  let ik1 : Fin k := ⟨m, by omega⟩
  let d0 : Fin 4 := 0; let d1 : Fin 4 := 1; let d2 : Fin 4 := 2; let d3 : Fin 4 := 3
  set a1 := f ik2 d1; set u0 := f ik1 d0; set u1 := f ik1 d1; set u2 := f ik1 d2
  set v1 := f i0 d1; set v2 := f i0 d2; set v3 := f i0 d3
  set q2 := f i1 d2; set q3 := f i1 d3; set a10 := f i2 d3
  have hD1 : M.IsBase {p, a1, u2, v3} := by
    have h := hfcol ik3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik3.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik3.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (by dsimp [ik3, ik2, k]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik3.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik3, ik1, k]; rw [show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(ik3.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik3, i0, k]; rw [show m - 2 + 3 = m + 1 by omega, Nat.mod_self])
    rw [e0, e1, e2, e3, hp_eq ik3 (by dsimp [ik3]; omega)] at h; exact h
  have hD2 : M.IsBase {p, u1, v2, q3} := by
    have h := hfcol ik2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik2, ik1, k]; rw [show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik2, i0, k]; rw [show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
    have e3 : (⟨(ik2.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik2, i1, k]; rw [show m - 1 + 3 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq ik2 (by dsimp [ik2]; omega)] at h; exact h
  have hD3 : M.IsBase {u0, v1, q2, a10} := by
    have h := hfcol ik1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik1, i0, k]; rw [Nat.mod_self])
    have e2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik1, i1, k]; rw [show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(ik1.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i2 :=
      Fin.ext (by dsimp [ik1, i2, k]; rw [show m + 3 = 2 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hB0 : M.IsBase {p, v1, v2, v3} := by
    have hr := (hfrow i0).2; rw [range_fin4_eq, hp_eq i0 (by dsimp [i0]; omega)] at hr
    rw [hr]; exact hB ⟨0, by omega⟩
  have hrow_ind : ∀ i : Fin k, M.Indep (Set.range (f i)) := fun i => (hfrow i).2.symm ▸ (hB ⟨i.val, by omega⟩).indep
  have hu_ind : Indep3 M u0 u1 u2 :=
    ⟨(hrow_ind ik1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
     fun h => absurd ((hfrow ik1).1 h) (by decide),
     fun h => absurd ((hfrow ik1).1 h) (by decide),
     fun h => absurd ((hfrow ik1).1 h) (by decide)⟩
  have hq_ind : Indep3 M p q2 q3 := by
    rw [← hp_eq i1 (by dsimp [i1]; omega)]
    exact ⟨(hrow_ind i1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide)⟩
  obtain ⟨u0', u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN0, hN1, hN2, hN3⟩ :=
    hP2 p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 (B ⟨k, by omega⟩) hD1 hD2 hD3 (hB ⟨k, by omega⟩) hB0 hu_ind hq_ind
  -- Cell-disjoint updates: row ik1 (= m, UNPINNED) cols 0,1,2; row i0 cols 1,2,3; row i1 cols 2,3
  let f1 : Fin k → Fin 4 → α := fun i d =>
    if i = ik1 then if d = d0 then u0' else if d = d1 then u1' else if d = d2 then u2' else f i d else f i d
  let f2 : Fin k → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v1' else if d = d2 then v2' else if d = d3 then v3' else f1 i d else f1 i d
  let f3 : Fin k → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q2' else if d = d3 then q3' else f2 i d else f2 i d
  let f' : Fin (m + 2) → Fin 4 → α := fun i d =>
    if hi : i.val < k then f3 ⟨i.val, hi⟩ d
    else match d.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = ik1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      change ({f1 ik1 d0, f1 ik1 d1, f1 ik1 d2, f1 ik1 d3} : Set α) = {f ik1 d0, f ik1 d1, f ik1 d2, f ik1 d3}
      have c0 : f1 ik1 d0 = u0' := by simp [f1]
      have c1 : f1 ik1 d1 = u1' := by simp [f1, d0, d1]
      have c2 : f1 ik1 d2 = u2' := by simp [f1, d0, d1, d2]
      have c3 : f1 ik1 d3 = f ik1 d3 := by simp [f1, d0, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_union31, quad_union31, hu_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : i0 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik1] at this; omega
      have hf1 : ∀ d, f1 i0 d = f i0 d := fun d => by simp [f1, hne]
      change ({f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3} : Set α) = {f1 i0 d0, f1 i0 d1, f1 i0 d2, f1 i0 d3}
      have c0 : f2 i0 d0 = f1 i0 d0 := by simp [f2, d0, d1, d2, d3]
      have c1 : f2 i0 d1 = v1' := by simp [f2]
      have c2 : f2 i0 d2 = v2' := by simp [f2, d1, d2]
      have c3 : f2 i0 d3 = v3' := by simp [f2, d1, d2, d3]
      rw [c0, c1, c2, c3, hf1 d1, hf1 d2, hf1 d3, quad_union13, quad_union13, hv_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i1, ik1] at this; omega
      have hf2_2 : f2 i1 d2 = q2 := by simp [f2, f1, hne0, hne1, q2]
      have hf2_3 : f2 i1 d3 = q3 := by simp [f2, f1, hne0, hne1, q3]
      change ({f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3} : Set α) = {f2 i1 d0, f2 i1 d1, f2 i1 d2, f2 i1 d3}
      have c0 : f3 i1 d0 = f2 i1 d0 := by simp [f3, d0, d2, d3]
      have c1 : f3 i1 d1 = f2 i1 d1 := by simp [f3, d1, d2, d3]
      have c2 : f3 i1 d2 = q2' := by simp [f3]
      have c3 : f3 i1 d3 = q3' := by simp [f3, d2, d3]
      rw [c0, c1, c2, c3, hf2_2, hf2_3, quad_union22, quad_union22, hq_eq]
    · simp [f3, hi]
  have hf'row : ∀ i, Set.range (f' i) = B i := by
    intro i; by_cases hi : i.val < k
    · have hfeq : f' i = f3 ⟨i.val, hi⟩ := by funext d; simp [f', hi]
      rw [hfeq, hr3, hr2, hr1, (hfrow ⟨i.val, hi⟩).2]
    · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp [k]; omega)
      rw [hik, range_fin4_eq]
      have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2, f' ⟨k, by omega⟩ 3} : Set α) =
          {x0, x1, x2, x3} := by simp [f']
      rw [heq, hx_eq]
  have hf3_0 : ∀ i : Fin k, i.val < m → f3 i d0 = p := fun i hi => by
    have hne : i ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik1] at this; omega
    have h01 : d0 ≠ d1 := by decide
    have h02 : d0 ≠ d2 := by decide
    have h03 : d0 ≠ d3 := by decide
    simp only [f3, f2, f1, hne, h01, h02, h03, ite_false, ite_self]
    exact hp_eq i hi
  refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
    fun _ i hi => by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ⟨i.val, by omega⟩ hi, fun j => ?_⟩
  have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
  have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
  have hne_k1_0 : ik1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i0] at this; omega
  have hne_k1_1 : ik1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i1] at this; omega
  have hne_k2_0 : ik2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik2, i0] at this; omega
  have hne_k2_k1 : ik2 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik2, ik1] at this; omega
  by_cases hj_old : j.val + 3 < k
  · let j0 : Fin k := ⟨j.val, by omega⟩
    have heq : Set.range (fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (m + 2), Nat.mod_lt _ (by omega)⟩ d) =
        Set.range (fun d : Fin 4 => f ⟨(j0.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) := by
      congr 1; funext d
      have hmod1 : (j.val + d.val) % (m + 2) = j.val + d.val := Nat.mod_eq_of_lt (by have := d.isLt; omega)
      have hmod2 : (j0.val + d.val) % k = j.val + d.val := Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
      have hlt_jd : j.val + d.val < k := by have := d.isLt; omega
      simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
      set r : Fin k := ⟨j.val + d.val, hlt_jd⟩
      fin_cases d
      · have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_0, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, d0, d1, d2, d3]
    rw [heq]; exact hfcol j0
  · rw [range_diag4 (by omega)]
    have hj_cases : j.val = m - 2 ∨ j.val = m - 1 ∨ j.val = m ∨ j.val = m + 1 := by
      have := j.isLt; dsimp [k] at hj_old; omega
    rcases hj_cases with hj | hj | hj | hj
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 3 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 2, by omega⟩ 0 = p := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ik3 (by dsimp [ik3]; omega)
      have c1 : f' ⟨m - 1, by omega⟩ 1 = a1 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik2 d1 = a1
        simp [f3, f2, f1, hne_k2_0, hne_k2_k1, a1, d1, d2, d3]
      have c2 : f' ⟨m, by omega⟩ 2 = u2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d2 = u2'
        simp [f3, f2, f1, hne_k1_1, hne_k1_0, d0, d1, d2, d3]
      have c3 : f' ⟨m + 1, by omega⟩ 3 = x3 := by simp [f', k]
      rw [c0, c1, c2, c3]; exact hN0
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 2 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 3 = m + 2 by omega, Nat.mod_self])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 1, by omega⟩ 0 = p := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ik2 (by dsimp [ik2]; omega)
      have c1 : f' ⟨m, by omega⟩ 1 = u1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d1 = u1'
        simp [f3, f2, f1, hne_k1_0, d0, d1, d2, d3]
      have c2 : f' ⟨m + 1, by omega⟩ 2 = x2 := by simp [f', k]
      have c3 : f' ⟨0, by omega⟩ 3 = v3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d3 = v3'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_swap34]; exact hN1
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 3 = 1 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m, by omega⟩ 0 = u0' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d0 = u0'
        simp [f3, f2, f1, d0, d1, d2, d3]
      have c1 : f' ⟨m + 1, by omega⟩ 1 = x1 := by simp [f', k]
      have c2 : f' ⟨0, by omega⟩ 2 = v2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d2 = v2'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      have c3 : f' ⟨1, by omega⟩ 3 = q3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d3 = q3'
        simp [f3, d2, d3]
      rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 1 + 2 = 1 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 1 + 3 = 2 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m + 1, by omega⟩ 0 = x0 := by simp [f', k]
      have c1 : f' ⟨0, by omega⟩ 1 = v1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d1 = v1'
        simp [f3, f2, d1, d2, d3]
      have c2 : f' ⟨1, by omega⟩ 2 = q2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d2 = q2'
        simp [f3, d2, d3]
      have c3 : f' ⟨2, by omega⟩ 3 = a10 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i2 d3 = a10
        simp [f3, f2, f1, hne_2_1, hne_2_0, a10, d0, d1, d2, d3]
      rw [c0, c1, c2, c3]; exact hN3

/-- Helper: inductive extension from `k₀ ≥ m + 2` (with `k₀ ≥ 4`) to any `k ≥ k₀` via `Rank4BasisInsertion`. -/
private lemma rank4_pinned_induct_tail {M : Matroid α} (hM : M.eRank = 4)
    (hins : Rank4BasisInsertion M) {m k0 k : ℕ} (hk0 : 4 ≤ k0) (hm : m + 2 ≤ k0) (hkk : k0 ≤ k) (p : α)
    (hbase : HasContiguousPinnedCyclicBand M 4 p k0 m) :
    HasContiguousPinnedCyclicBand M 4 p k m := by
  induction k, hkk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    intro B hB hpin
    obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
      ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
        (fun i hi => hpin ⟨i.val, by omega⟩ hi)
    obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
      rank4_insert_preserving_pins hM hins (by omega) (fun i => B ⟨i.val, by omega⟩)
        (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
        f (fun i => (hfrow i).2) hfcol
    have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
    refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
      fun _ i hi => ?_, hf'col⟩
    have hilt : i.val < k := by omega
    have hilt2 : i.val < k - 2 := by omega
    calc f' i 0 = f' ⟨i.val, by omega⟩ 0 := rfl
      _ = f ⟨i.val, hilt⟩ 0 := hf'pin ⟨i.val, hilt⟩ hilt2
      _ = p := hfpin (by decide) ⟨i.val, hilt⟩ hi

/-- **Theorem B3 (`rank4_pinned_cyclic_band`):**
For EVERY rank-4 matroid `M` (finite or infinite, simple or non-simple, representable or not),
every element `p`, every `k ≥ 4`, and every `m ≤ k`, `M` admits a contiguous `m`-pinned cyclic
4-band of length `k` at `p`, reduced formally to `Rank4LratBundle`. -/
theorem rank4_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 4) (hcert : Rank4LratBundle)
    {k m : ℕ} (hk : 4 ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p k m := by
  have hins := rank4_insertion_of_unsat hcert.hIns hM
  -- Case 1: m = 0 (unpinned)
  by_cases hm0 : m = 0
  · subst hm0; intro B hB _
    obtain ⟨f, hrow, hcol⟩ := rank4_cyclic_band hM hcert (by omega) B hB
    exact ⟨f, hrow, fun _ i hi => absurd hi (Nat.not_lt_zero _), hcol⟩
  -- Case 2: m = k (all-pinned: 100% ANALYTIC via M / {p} + Rank-3 Cyclic Band!)
  by_cases hmk : m = k
  · subst hmk
    exact all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank3_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
  -- Case 3: m = 1 (base k = 4 via 4×4 cyclic column shift, then induct k ≥ 4)
  by_cases hm1 : m = 1
  · subst hm1
    have hbase4 : HasContiguousPinnedCyclicBand M 4 p 4 1 := by
      intro B hB hpin
      obtain ⟨f, hfrow, hfcol⟩ := rank4_cyclic_band hM hcert (by decide) B hB
      have hp0 : p ∈ Set.range (f 0) := by rw [(hfrow 0).2]; exact hpin 0 (by decide)
      obtain ⟨c, hc⟩ := hp0
      let g : Fin 4 → Fin 4 → α := fun i d => f i ⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hgrow : ∀ i, Set.range (g i) = B i := by
        intro i; rw [← (hfrow i).2]; ext a; simp only [mem_range, g]
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨u, rfl⟩
          refine ⟨⟨(u.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
          congr 1; apply Fin.ext; dsimp; have := u.isLt; have := c.isLt; omega
      refine ⟨g, fun i => ⟨injective_of_range_encard (hgrow i) ((hB i).encard_eq_eRank.trans hM), hgrow i⟩,
        fun _ i hi => ?_, fun j => ?_⟩
      · have hi0 : i = 0 := Fin.ext (by dsimp at hi ⊢; omega)
        rw [hi0]; dsimp only [g]
        have hfin : (⟨(0 + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c :=
          Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
        rw [hfin, hc]
      · let j0 : Fin 4 := ⟨(j.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩
        have hdiag : Set.range (fun d : Fin 4 =>
            g ⟨(j.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩ d) =
            Set.range (fun u : Fin 4 =>
              f ⟨(j0.val + u.val) % 4, Nat.mod_lt _ (by decide)⟩ u) := by
          ext a; simp only [mem_range, g]
          constructor
          · rintro ⟨d, rfl⟩
            let u : Fin 4 := ⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨u, ?_⟩
            have h1 : (j0.val + u.val) % 4 = (j.val + d.val) % 4 := by
              dsimp only [j0, u]; have := j.isLt; have := c.isLt; have := d.isLt; omega
            congr 1; exact Fin.ext h1
          · rintro ⟨u, rfl⟩
            let d : Fin 4 := ⟨(u.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨d, ?_⟩
            have h1 : (j.val + d.val) % 4 = (j0.val + u.val) % 4 := by
              dsimp only [j0, d]; have := j.isLt; have := c.isLt; have := u.isLt; omega
            have h2 : (d.val + c.val) % 4 = u.val := by
              dsimp only [d]; have := c.isLt; have := u.isLt; omega
            have hf1 : (⟨(j.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                ⟨(j0.val + u.val) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
            have hf2 : (⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u := Fin.ext h2
            rw [hf1, hf2]
        rw [hdiag]; exact hfcol j0
    exact rank4_pinned_induct_tail hM hins (by decide) (by decide) hk p hbase4
  -- Case 4: m = 2 (P3 at k=3 -> P2 at k=4 -> 144-swap for all k ≥ 4)
  by_cases hm2 : m = 2
  · subst hm2
    have hk3 : HasContiguousPinnedCyclicBand M 4 p 3 2 :=
      rank4_p3_base hM (rank4_p3_of_unsat hcert.hP3 hM) p
    have hk4 : HasContiguousPinnedCyclicBand M 4 p 4 2 :=
      rank4_p2_step hM (rank4_p2_of_unsat hcert.hP2 hM) (by decide) p hk3
    exact rank4_pinned_induct_tail hM hins (by decide) (by decide) hk p hk4
  -- Case 5: 3 ≤ m ≤ k - 1 (M/{p} -> P1 at m+1 -> P2 at m+2 -> 144-swap for all k ≥ m+2)
  · have hm3 : 3 ≤ m := by omega
    have hkm1 : HasContiguousPinnedCyclicBand M 4 p (m + 1) m :=
      rank4_p1_step hM (rank4_p1_of_unsat hcert.hP1 hM) hm3 p
    by_cases hkeq : k = m + 1
    · subst hkeq; exact hkm1
    · have hkm2_le : m + 2 ≤ k := by omega
      have hkm2 : HasContiguousPinnedCyclicBand M 4 p (m + 2) m :=
        rank4_p2_step hM (rank4_p2_of_unsat hcert.hP2 hM) (by omega) p hkm1
      exact rank4_pinned_induct_tail hM hins (by omega) le_rfl hkm2_le p hkm2

/-- Unified cyclic-band theorem for all ranks `1 ≤ r ≤ 4` and `k ≥ r`. -/
theorem rank_le_four_cyclic_band {M : Matroid α} {r k : ℕ} (hcert : Rank4LratBundle)
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hrk : r ≤ k) :
    HasCyclicBand M r k := by
  by_cases h4 : r = 4
  · subst h4; exact rank4_cyclic_band hM hcert (by omega)
  · exact rank_le_three_cyclic_band hM hr1 (by omega) hrk

/-- Unified pinned cyclic-band theorem for ALL ranks `1 ≤ r ≤ 4`, `k ≥ r`, `m ≤ k`. -/
theorem rank_le_four_pinned_cyclic_band {M : Matroid α} {r k m : ℕ} (hcert : Rank4LratBundle)
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hrk : r ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M r p k m := by
  by_cases h4 : r = 4
  · subst h4; exact rank4_pinned_cyclic_band hM hcert hrk hm p
  · exact rank_le_three_pinned_cyclic_band hM hr1 (by omega) hrk hm p

end TheoremB3

/-! ### Section 3: Corollary B3a — All 2-Sums of Rank ≤ 4 Matroids (Ranks 5, 6, 7) & Direct Sums -/

section CorollaryB3a

private lemma single_le_fin_sum' {t : ℕ} (r : Fin t → ℕ) (s : Fin t) : r s ≤ ∑ u, r u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  exact Nat.le_add_right _ _

/-- **Corollary B3a (Cyclic-Band Form — All 2-Sums of Rank ≤ 4 Matroids, Ranks 1..7):** -/
theorem corollary_B3a_twoSum_rank_le_four_cyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hcert : Rank4LratBundle) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)

/-- **Corollary B3a (Rota's Basis Conjecture for ALL 2-Sums of Rank ≤ 4 Matroids — Ranks 5, 6, 7):**
Covers all non-regular and non-representable 2-sums such as `V₈ ⊕₂ U_{2,4}` (rank 5),
`V₈ ⊕₂ F₇` (rank 6), `V₈ ⊕₂ V₈` (rank 7), `PG(3,2) ⊕₂ U_{2,4}` (rank 5), `PG(3,2) ⊕₂ PG(3,2)`
(rank 7), and all parallel-to-`p` extensions! -/
theorem corollary_B3a_twoSum_rank_le_four_rota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hcert : Rank4LratBundle) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (corollary_B3a_twoSum_rank_le_four_cyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
      hr₁ hr₁4 hr₂ hr₂4 h1 h2 le_rfl hcert)

/-- **Corollary B3a (Arbitrary Finite Direct Sums of Rank ≤ 4 Matroids):** -/
theorem corollary_B3a_sigma_rank_le_four_rota {t : ℕ} {γ : Fin t → Type*}
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hr1 : ∀ s, 1 ≤ r s) (hr4 : ∀ s, r s ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota (Matroid.sigma N) (∑ s, r s) :=
  sigma_satisfiesRota_of_components N r hNr (fun s =>
    rank_le_four_cyclic_band hcert (hNr s) (hr1 s) (hr4 s) (single_le_fin_sum' r s))

/-- **Corollary B3a (Direct Sum of 1 Rank ≤ 4 Two-Sum + Arbitrarily Many Rank ≤ 4 Matroids):** -/
theorem corollary_B3a_directSum_one_twoSum_rank_le_four_rota
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hNr1 : ∀ s, 1 ≤ r s) (hNr4 : ∀ s, r s ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) :=
  rota_directSum_one_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ h1 h2 N r hNr
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)
    (fun s => rank_le_four_cyclic_band hcert (hNr s) (hNr1 s) (hNr4 s)
      (le_trans (single_le_fin_sum' r s) (Nat.le_add_left _ _)))

/-- **Corollary B3a (Venn-4 Direct Sum of 2 Rank ≤ 4 Two-Sums + Arbitrarily Many Rank ≤ 4 Matroids):** -/
theorem corollary_B3a_directSum_two_twoSums_rank_le_four_rota
    {α₁ α₂ β₁ β₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (K₁ : Matroid β₁) (q₁ : β₁) (K₂ : Matroid β₂) (q₂ : β₂)
    [K₁.RankFinite] [K₂.RankFinite]
    (hq₁ : K₁.IsNonloop q₁) (hncq₁ : ¬ K₁.IsColoop q₁)
    (hq₂ : K₂.IsNonloop q₂) (hncq₂ : ¬ K₂.IsColoop q₂)
    {r₁ r₂ s₁ s₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (hs₁ : 1 ≤ s₁) (hs₁4 : s₁ ≤ 4) (hs₂ : 1 ≤ s₂) (hs₂4 : s₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u) (hNr1 : ∀ u, 1 ≤ r u) (hNr4 : ∀ u, r u ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) :=
  rota_directSum_two_twoSums M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
    hr₁ hr₂ hs₁ hs₂ h1 h2 hk1 hk2 N r hNr
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert hk1 hs₁ hs₁4 (by omega) hm q₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert hk2 hs₂ hs₂4 (by omega) hm q₂)
    (fun u => rank_le_four_cyclic_band hcert (hNr u) (hNr1 u) (hNr4 u)
      (le_trans (single_le_fin_sum' r u) (Nat.le_add_left _ _)))

end CorollaryB3a

/-! ### Section 4: Corollary B3b — All Rank-5 Matroids Whose Simplification Is Not 3-Connected
    (Infinite-to-Finite Restriction Preserving Non-3-Connectivity) -/

section CorollaryB3b

/-- A simplification (or isomorphism) map `π : α → β` from `M` to `N`:
every basis of `M` maps injectively to a basis of `N`, and conversely any `A ⊆ M.E` on which
`π` is injective and whose image is a basis of `N` is a basis of `M`. -/
structure IsSimplificationMap {α β : Type*} (M : Matroid α) (N : Matroid β) (π : α → β) : Prop where
  map_base : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B)
  of_map_base : ∀ A, A ⊆ M.E → Set.InjOn π A → N.IsBase (π '' A) → M.IsBase A

lemma eRank_eq_of_simplification {α β : Type*} {M : Matroid α} {N : Matroid β} {π : α → β}
    (hπ : IsSimplificationMap M N π) : M.eRank = N.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨hinj, hNB⟩ := hπ.map_base B hB
  rw [← hB.encard_eq_eRank, ← hNB.encard_eq_eRank, hinj.encard_image]

/-- Rota's Basis Conjecture transfers backwards along any simplification (or isomorphism) map! -/
theorem satisfiesRota_of_simplification {α β : Type*} {M : Matroid α} {N : Matroid β} {π : α → β}
    {n : ℕ} (hπ : IsSimplificationMap M N π) (hN : SatisfiesRota N n) :
    SatisfiesRota M n := by
  classical
  apply satisfiesRota_of_range
  intro hM B hB
  have hNrk : N.eRank = n := (eRank_eq_of_simplification hπ).symm.trans hM
  have hNB : ∀ i, N.IsBase (π '' B i) := fun i => (hπ.map_base (B i) (hB i)).2
  obtain ⟨A', hA'row, hA'col⟩ := hN hNrk (fun i => π '' B i) hNB
  have hlift : ∀ i j, ∃ a ∈ B i, π a = A' i j := fun i j => by
    have hm : A' i j ∈ Set.range (A' i) := ⟨j, rfl⟩
    rw [(hA'row i).2] at hm
    exact hm
  choose A hA_mem hA_eq using hlift
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩; exact hA_mem i j
    · intro a ha
      have hpa : π a ∈ Set.range (A' i) := by rw [(hA'row i).2]; exact ⟨a, ha, rfl⟩
      obtain ⟨j, hj⟩ := hpa
      have heq : A i j = a := (hπ.map_base (B i) (hB i)).1 (hA_mem i j) ha ((hA_eq i j).trans hj)
      exact ⟨j, heq⟩
  · apply hπ.of_map_base
    · rintro _ ⟨i, rfl⟩; exact (hB i).subset_ground (hA_mem i j)
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ heq
      have h12 : A' i₁ j = A' i₂ j := by rw [← hA_eq i₁ j, ← hA_eq i₂ j, heq]
      have : i₁ = i₂ := (hA'col j).1 h12
      subst this; rfl
    · have himg : π '' Set.range (fun i => A i j) = Set.range (fun i => A' i j) := by
        ext b; simp only [mem_image, mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hA_eq i j).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨A i j, ⟨i, rfl⟩, hA_eq i j⟩
      rw [himg]; exact (hA'col j).2

/-- A simple matroid has no loops and no parallel pairs. -/
def IsSimpleMatroid {β : Type*} (N : Matroid β) : Prop :=
  (∀ e ∈ N.E, N.Indep {e}) ∧ (∀ a ∈ N.E, ∀ b ∈ N.E, a ≠ b → N.Indep {a, b})

/-- Disconnected (reducible / 1-separated) matroid: nontrivial disjoint sum `N = (N ↾ X) ⊕ (N ↾ Y)`. -/
def IsDisconnectedMatroid {β : Type*} (N : Matroid β) : Prop :=
  ∃ (X Y : Set β) (hdisj : Disjoint X Y),
    X.Nonempty ∧ Y.Nonempty ∧
    N = (N ↾ X).disjointSum (N ↾ Y)
      (Eq.mpr (congrArg₂ Disjoint (Matroid.restrict_ground_eq (M := N) (R := X)) (Matroid.restrict_ground_eq (M := N) (R := Y))) hdisj)

/-- Standard Tutte/Oxley 2-separation: partition `(X, Y)` of `N.E` with `|X|, |Y| ≥ 2` and `r(X) + r(Y) ≤ r(N) + 1`. -/
def HasTwoSeparation {β : Type*} (N : Matroid β) : Prop :=
  ∃ X Y : Set β,
    Disjoint X Y ∧ X ∪ Y = N.E ∧
    2 ≤ X.encard ∧ 2 ≤ Y.encard ∧
    N.eRk X + N.eRk Y ≤ N.eRank + 1

/-- A simple matroid is not 3-connected iff it is disconnected or admits a 2-separation. -/
def IsNot3Connected {β : Type*} (N : Matroid β) : Prop :=
  IsDisconnectedMatroid N ∨ HasTwoSeparation N

/-- Matroid isomorphism `φ : N ≃i T` preserving ground set and bases. -/
structure IsMatroidIso {β γ : Type*} (N : Matroid β) (T : Matroid γ) (φ : β → γ) : Prop where
  injOn : Set.InjOn φ N.E
  image_ground : φ '' N.E = T.E
  base_iff : ∀ B, B ⊆ N.E → (N.IsBase B ↔ T.IsBase (φ '' B))

lemma IsMatroidIso.toSimplification {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) : IsSimplificationMap N T φ where
  map_base := fun B hB => ⟨hφ.injOn.mono hB.subset_ground, (hφ.base_iff B hB.subset_ground).mp hB⟩
  of_map_base := fun A hAE _ hTB => (hφ.base_iff A hAE).mpr hTB

lemma IsMatroidIso.indep_iff {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) {I : Set β} (hIE : I ⊆ N.E) :
    N.Indep I ↔ T.Indep (φ '' I) := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    exact ((hφ.base_iff B hB.subset_ground).mp hB).indep.subset (Set.image_mono hIB)
  · intro hTI
    obtain ⟨B', hB', hIB'⟩ := hTI.exists_isBase_superset
    have hB'sub : B' ⊆ φ '' N.E := hφ.image_ground ▸ hB'.subset_ground
    let B : Set β := N.E ∩ φ ⁻¹' B'
    have hBsub : B ⊆ N.E := inter_subset_left
    have himg : φ '' B = B' := by
      ext y; simp only [B, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy; obtain ⟨x, hxE, rfl⟩ := hB'sub hy; exact ⟨x, ⟨hxE, hy⟩, rfl⟩
    have hNB : N.IsBase B := (hφ.base_iff B hBsub).mpr (himg.symm ▸ hB')
    exact hNB.indep.subset (fun x hx => ⟨hIE hx, hIB' ⟨x, hx, rfl⟩⟩)

lemma IsMatroidIso.isSimple {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) (hN : IsSimpleMatroid N) : IsSimpleMatroid T := by
  constructor
  · intro y hy
    obtain ⟨x, hxE, rfl⟩ := hφ.image_ground ▸ hy
    have := (hφ.indep_iff (singleton_subset_iff.mpr hxE)).mp (hN.1 x hxE)
    simpa only [Set.image_singleton] using this
  · intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := hφ.image_ground ▸ hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hφ.image_ground ▸ hy₂
    have hxne : x₁ ≠ x₂ := fun h => hne (h ▸ rfl)
    have := (hφ.indep_iff (pair_subset hx₁ hx₂)).mp (hN.2 x₁ hx₁ x₂ hx₂ hxne)
    simpa only [Set.image_insert_eq, Set.image_singleton] using this

/-- **Finite Oxley Theorem 8.3.1 Interface (Explicitly Restricted to Finite Matroids!):**
Every *finite* connected matroid `N` admitting a 2-separation decomposes as a 2-sum
`twoSum M₁ p₁ M₂ p₂` of two finite matroids `M₁, M₂` each having at least 3 elements. -/
def OxleyThm831Finite.{u} : Prop :=
  ∀ {β : Type u} (N : Matroid β),
    N.Finite → ¬ IsDisconnectedMatroid N → HasTwoSeparation N →
    ∃ (n₁ n₂ : ℕ) (M₁ : Matroid (Fin n₁)) (p₁ : Fin n₁) (M₂ : Matroid (Fin n₂)) (p₂ : Fin n₂)
      (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
      (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
      (φ : β → Fin n₁ ⊕ Fin n₂),
      3 ≤ M₁.E.encard ∧ 3 ≤ M₂.E.encard ∧
      IsMatroidIso N (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) φ

/-- In a simple matroid `N`, any subset `X ⊆ N.E` with `2 ≤ X.encard` has `2 ≤ N.eRk X`. -/
lemma simple_two_le_eRk {β : Type*} {N : Matroid β} (hs : IsSimpleMatroid N)
    {X : Set β} (hXE : X ⊆ N.E) (hc : 2 ≤ X.encard) : 2 ≤ N.eRk X := by
  have h1 : 1 < X.encard := lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hc
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h1
  have hind : N.Indep {a, b} := hs.2 a (hXE ha) b (hXE hb) hab
  calc (2 : ℕ∞) = ({a, b} : Set β).encard := (Set.encard_pair hab).symm
    _ = N.eRk {a, b} := hind.eRk_eq_encard.symm
    _ ≤ N.eRk X := N.eRk_mono (pair_subset ha hb)

/-- In a finite-rank matroid `K`, if `(A, B)` partitions `K.E` and `K.eRk A + K.eRk B = K.eRank`,
then `K = (K ↾ A) ⊕ (K ↾ B)`. -/
lemma eq_disjointSum_of_eRk_add_eq {β : Type*} (K : Matroid β) {r : ℕ} (hK : K.eRank = r)
    {A B : Set β} (hdisj : Disjoint A B) (hU : A ∪ B = K.E)
    (hsum : K.eRk A + K.eRk B = K.eRank) :
    K = (K ↾ A).disjointSum (K ↾ B) (by simpa using hdisj) := by
  have hAE : A ⊆ K.E := hU ▸ subset_union_left
  have hBE : B ⊆ K.E := hU ▸ subset_union_right
  apply Matroid.ext_indep
  · simp [hU]
  · intro I hIE
    simp only [Matroid.disjointSum_indep_iff, Matroid.restrict_indep_iff, Matroid.restrict_ground_eq]
    constructor
    · intro hI
      exact ⟨⟨hI.subset inter_subset_left, inter_subset_right⟩,
             ⟨hI.subset inter_subset_left, inter_subset_right⟩, hU ▸ hI.subset_ground⟩
    · rintro ⟨⟨hIA, _⟩, ⟨hIB, _⟩, hIsub⟩
      -- Extend I ∩ A to a basis B₁ of A, and I ∩ B to a basis B₂ of B!
      have hIA_r : (K ↾ A).Indep (I ∩ A) := Matroid.restrict_indep_iff.mpr ⟨hIA, inter_subset_right⟩
      have hIB_r : (K ↾ B).Indep (I ∩ B) := Matroid.restrict_indep_iff.mpr ⟨hIB, inter_subset_right⟩
      obtain ⟨B₁, hB₁r, hIA_sub⟩ := hIA_r.exists_isBase_superset
      obtain ⟨B₂, hB₂r, hIB_sub⟩ := hIB_r.exists_isBase_superset
      have hB₁ : K.IsBasis B₁ A := (Matroid.isBase_restrict_iff hAE).mp hB₁r
      have hB₂ : K.IsBasis B₂ B := (Matroid.isBase_restrict_iff hBE).mp hB₂r
      have hB₁₂_disj : Disjoint B₁ B₂ := hdisj.mono hB₁.subset hB₂.subset
      have hB₁_fin : B₁.Finite := Set.encard_lt_top_iff.mp (by
        rw [← hB₁.indep.eRk_eq_encard, hB₁.eRk_eq_eRk]
        exact lt_of_le_of_lt (K.eRk_le_eRank A) (by rw [hK]; exact ENat.natCast_lt_top r))
      have hB₂_fin : B₂.Finite := Set.encard_lt_top_iff.mp (by
        rw [← hB₂.indep.eRk_eq_encard, hB₂.eRk_eq_eRk]
        exact lt_of_le_of_lt (K.eRk_le_eRank B) (by rw [hK]; exact ENat.natCast_lt_top r))
      have hcard_union : (B₁ ∪ B₂).encard = K.eRank := by
        rw [Set.encard_union_eq hB₁₂_disj, ← hB₁.indep.eRk_eq_encard, ← hB₂.indep.eRk_eq_encard,
          hB₁.eRk_eq_eRk, hB₂.eRk_eq_eRk, hsum]
      have hrk_union : K.eRk (B₁ ∪ B₂) = K.eRank := by
        rw [← K.eRk_closure_eq, ← K.closure_union_closure_left_eq, hB₁.closure_eq_closure,
          K.closure_union_closure_left_eq, ← K.closure_union_closure_right_eq, hB₂.closure_eq_closure,
          K.closure_union_closure_right_eq, K.eRk_closure_eq, hU, K.eRk_ground]
      -- A finite set with `eRk = encard = eRank` is independent!
      obtain ⟨J, hJ⟩ := K.exists_isBasis' (B₁ ∪ B₂)
      have hJcard : J.encard = (B₁ ∪ B₂).encard := by
        rw [← hJ.indep.eRk_eq_encard, hJ.eRk_eq_eRk, hrk_union, hcard_union]
      have hJeq : J = B₁ ∪ B₂ :=
        Set.Finite.eq_of_subset_of_encard_le ((hB₁_fin.union hB₂_fin).subset hJ.subset) hJ.subset (le_of_eq hJcard.symm)
      have hB₁₂_ind : K.Indep (B₁ ∪ B₂) := hJeq ▸ hJ.indep
      have hI_eq : I = (I ∩ A) ∪ (I ∩ B) := by
        ext x; constructor
        · intro hx; rcases hIsub hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hI_eq]
      exact hB₁₂_ind.subset (union_subset_union hIA_sub hIB_sub)

/-- **Infinite-to-Finite Restriction Preservation Theorem (`finite_restriction_preserves_not_3connected`):**
For ANY (finite OR **infinite**!) simple rank-5 matroid `N` that is not 3-connected, and ANY 5
bases `B : Fin 5 → Set β` of `N`, restricting `N` to the finite set `S := ⋃ i, B i` (`|S| ≤ 25`)
yields a **finite** simple rank-5 matroid `N ↾ S` having the same 5 bases `B i` that is STILL
not 3-connected!
In particular, for a 2-separation `(X, Y)` of infinite `N`:
- `|X ∩ S| = 0` is impossible (`r(X) ≥ 2` by simplicity, `r(Y) ≥ r(S) = 5`, contradicting `r(X) + r(Y) ≤ 6`);
- `|X ∩ S| = 1` forces `r(Y ∩ S) = 4`, making the unique element a **coloop** of `N ↾ S` (disconnected!);
- symmetric for `|Y ∩ S| ≤ 1`; otherwise `|X ∩ S|, |Y ∩ S| ≥ 2` is a genuine finite 2-separation! -/
theorem finite_restriction_preserves_not_3connected {β : Type*} (N : Matroid β)
    (hN5 : N.eRank = 5) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (B : Fin 5 → Set β) (hB : ∀ i, N.IsBase (B i)) :
    let S : Set β := ⋃ i : Fin 5, B i
    (N ↾ S).Finite ∧ S.encard ≤ 25 ∧ IsSimpleMatroid (N ↾ S) ∧
    (N ↾ S).eRank = 5 ∧ (∀ i, (N ↾ S).IsBase (B i)) ∧ IsNot3Connected (N ↾ S) := by
  intro S
  have hS_sub : S ⊆ N.E := iUnion_subset (fun i => (hB i).subset_ground)
  have hB_fin : ∀ i : Fin 5, (B i).Finite := fun i =>
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hN5)
  have hS_fin : S.Finite := Set.finite_iUnion hB_fin
  have hS_card : S.encard ≤ 25 := by
    have hU : S = ⋃ i ∈ (Finset.univ : Finset (Fin 5)), B i := by ext x; simp [S]
    rw [hU]
    have hle : ∀ (T : Finset (Fin 5)), (⋃ i ∈ T, B i).encard ≤ ∑ i ∈ T, (B i).encard := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)
    calc (⋃ i ∈ (Finset.univ : Finset (Fin 5)), B i).encard
        ≤ ∑ i : Fin 5, (B i).encard := hle Finset.univ
      _ = ∑ _i : Fin 5, (5 : ℕ∞) := by
          congr 1; funext i; exact (hB i).encard_eq_eRank.trans hN5
      _ = 25 := by decide
  have hNS_simple : IsSimpleMatroid (N ↾ S) := by
    refine ⟨fun e he => ?_, fun a ha b hb hab => ?_⟩
    · rw [Matroid.restrict_indep_iff]
      exact ⟨hNs.1 e (hS_sub he), singleton_subset_iff.mpr he⟩
    · rw [Matroid.restrict_indep_iff]
      exact ⟨hNs.2 a (hS_sub ha) b (hS_sub hb) hab, pair_subset ha hb⟩
  have hNS_base : ∀ i, (N ↾ S).IsBase (B i) := fun i => by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨⟨(hB i).indep, subset_iUnion B i⟩, fun J hJ hBJ => ?_⟩
    exact ((hB i).eq_of_subset_indep hJ.1 hBJ).symm.subset
  have hNS_rk : (N ↾ S).eRank = 5 := by
    rw [← (hNS_base 0).encard_eq_eRank, (hB 0).encard_eq_eRank, hN5]
  refine ⟨N.restrict_finite hS_fin, hS_card, hNS_simple, hNS_rk, hNS_base, ?_⟩
  rcases hNot3 with ⟨X, Y, hdisj, hXne, hYne, hNeq⟩ | ⟨X, Y, hdisj, hU, hXc, hYc, hsep⟩
  · -- Case A: N is disconnected -> N ↾ S is disconnected on (X ∩ S, Y ∩ S)
    left
    have hNE : N.E = X ∪ Y := by rw [hNeq]; simp
    have hXE : X ⊆ N.E := hNE ▸ subset_union_left
    have hYE : Y ⊆ N.E := hNE ▸ subset_union_right
    have hB0_disj : (N ↾ X).IsBase (B 0 ∩ X) ∧ (N ↾ Y).IsBase (B 0 ∩ Y) := by
      have h0 : ((N ↾ X).disjointSum (N ↾ Y) (by simpa using hdisj)).IsBase (B 0) := hNeq ▸ hB 0
      have hiff := (Matroid.disjointSum_isBase_iff).mp h0
      exact ⟨by simpa using hiff.1, by simpa using hiff.2.1⟩
    have hXS_ne : (X ∩ S).Nonempty := by
      obtain ⟨x, hx⟩ := hXne
      have h1 : (1 : ℕ∞) ≤ (N ↾ X).eRank := by
        rw [Matroid.eRank_restrict]
        calc (1 : ℕ∞) = N.eRk {x} := by rw [(hNs.1 x (hXE hx)).eRk_eq_encard, Set.encard_singleton]
          _ ≤ N.eRk X := N.eRk_mono (singleton_subset_iff.mpr hx)
      have hne0 : (B 0 ∩ X).Nonempty := Set.encard_pos.mp (by
        rw [hB0_disj.1.encard_eq_eRank]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
      obtain ⟨a, ha0, haX⟩ := hne0
      exact ⟨a, haX, subset_iUnion B 0 ha0⟩
    have hYS_ne : (Y ∩ S).Nonempty := by
      obtain ⟨y, hy⟩ := hYne
      have h1 : (1 : ℕ∞) ≤ (N ↾ Y).eRank := by
        rw [Matroid.eRank_restrict]
        calc (1 : ℕ∞) = N.eRk {y} := by rw [(hNs.1 y (hYE hy)).eRk_eq_encard, Set.encard_singleton]
          _ ≤ N.eRk Y := N.eRk_mono (singleton_subset_iff.mpr hy)
      have hne0 : (B 0 ∩ Y).Nonempty := Set.encard_pos.mp (by
        rw [hB0_disj.2.encard_eq_eRank]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
      obtain ⟨a, ha0, haY⟩ := hne0
      exact ⟨a, haY, subset_iUnion B 0 ha0⟩
    have hdisjS : Disjoint (X ∩ S) (Y ∩ S) := hdisj.mono inter_subset_left inter_subset_left
    have hUS : (X ∩ S) ∪ (Y ∩ S) = (N ↾ S).E := by
      rw [Matroid.restrict_ground_eq, ← union_inter_distrib_right, ← hNE, inter_eq_self_of_subset_right hS_sub]
    have hsumS : (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) = (N ↾ S).eRank := by
      have hle_tot : (N ↾ S).eRank ≤ (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) := by
        rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
      have hge_tot : (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) ≤ (N ↾ S).eRank := by
        rw [Matroid.restrict_eRk_eq N inter_subset_right, Matroid.restrict_eRk_eq N inter_subset_right,
          hNS_rk, ← hN5]
        have heq_rk : N.eRank = N.eRk X + N.eRk Y := by
          conv_lhs => rw [hNeq]
          rw [eRank_disjointSum, Matroid.eRank_restrict, Matroid.eRank_restrict]
        rw [heq_rk]
        exact add_le_add (N.eRk_mono inter_subset_left) (N.eRk_mono inter_subset_left)
      exact le_antisymm hge_tot hle_tot
    exact ⟨X ∩ S, Y ∩ S, hdisjS, hXS_ne, hYS_ne,
      eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS hsumS⟩
  · -- Case B: N has a 2-separation (X, Y)
    have hXE : X ⊆ N.E := hU ▸ subset_union_left
    have hYE : Y ⊆ N.E := hU ▸ subset_union_right
    have hXr2 : 2 ≤ N.eRk X := simple_two_le_eRk hNs hXE hXc
    have hYr2 : 2 ≤ N.eRk Y := simple_two_le_eRk hNs hYE hYc
    have hsep6 : N.eRk X + N.eRk Y ≤ 6 := by rw [hN5] at hsep; exact hsep
    have hXr4 : N.eRk X ≤ 4 := by
      have hsum : N.eRk X + 2 ≤ 6 := (add_le_add le_rfl hYr2).trans hsep6
      cases hx : N.eRk X with
      | top => rw [hx] at hsum; simp at hsum
      | coe a =>
        rw [hx] at hsum
        have : a + 2 ≤ 6 := by exact_mod_cast hsum
        have : a ≤ 4 := by omega
        exact_mod_cast this
    have hYr4 : N.eRk Y ≤ 4 := by
      have hsum : 2 + N.eRk Y ≤ 6 := (add_le_add hXr2 le_rfl).trans hsep6
      cases hy : N.eRk Y with
      | top => rw [hy] at hsum; simp at hsum
      | coe b =>
        rw [hy] at hsum
        have : 2 + b ≤ 6 := by exact_mod_cast hsum
        have : b ≤ 4 := by omega
        exact_mod_cast this
    let XS := X ∩ S
    let YS := Y ∩ S
    have hdisjS : Disjoint XS YS := hdisj.mono inter_subset_left inter_subset_left
    have hUS : XS ∪ YS = (N ↾ S).E := by
      rw [Matroid.restrict_ground_eq]; dsimp only [XS, YS]
      rw [← union_inter_distrib_right, hU, inter_eq_self_of_subset_right hS_sub]
    have hrk_XS : (N ↾ S).eRk XS = N.eRk XS := Matroid.restrict_eRk_eq N inter_subset_right
    have hrk_YS : (N ↾ S).eRk YS = N.eRk YS := Matroid.restrict_eRk_eq N inter_subset_right
    have hXS_not0 : XS ≠ ∅ := by
      intro hemp
      have hSY : S ⊆ Y := by
        intro s hs
        rcases hU ▸ hS_sub hs with h | h
        · exact False.elim (by have : s ∈ XS := ⟨h, hs⟩; rw [hemp] at this; exact this)
        · exact h
      have h5Y : (5 : ℕ∞) ≤ N.eRk Y := by
        calc (5 : ℕ∞) = (N ↾ S).eRank := hNS_rk.symm
          _ = N.eRk S := rfl
          _ ≤ N.eRk Y := N.eRk_mono hSY
      have := h5Y.trans hYr4
      exact absurd this (by decide)
    have hYS_not0 : YS ≠ ∅ := by
      intro hemp
      have hSX : S ⊆ X := by
        intro s hs
        rcases hU ▸ hS_sub hs with h | h
        · exact h
        · exact False.elim (by have : s ∈ YS := ⟨h, hs⟩; rw [hemp] at this; exact this)
      have h5X : (5 : ℕ∞) ≤ N.eRk X := by
        calc (5 : ℕ∞) = (N ↾ S).eRank := hNS_rk.symm
          _ = N.eRk S := rfl
          _ ≤ N.eRk X := N.eRk_mono hSX
      have := h5X.trans hXr4
      exact absurd this (by decide)
    have hXS_ne : XS.Nonempty := Set.nonempty_iff_ne_empty.mpr hXS_not0
    have hYS_ne : YS.Nonempty := Set.nonempty_iff_ne_empty.mpr hYS_not0
    by_cases hXS2 : 2 ≤ XS.encard
    · by_cases hYS2 : 2 ≤ YS.encard
      · -- Both |XS| ≥ 2 and |YS| ≥ 2 -> genuine finite 2-separation of N ↾ S!
        right
        refine ⟨XS, YS, hdisjS, hUS, hXS2, hYS2, ?_⟩
        rw [hrk_XS, hrk_YS, hNS_rk]
        exact (add_le_add (N.eRk_mono inter_subset_left) (N.eRk_mono inter_subset_left)).trans hsep6
      · -- |YS| = 1 -> YS is a single coloop, so N ↾ S is DISCONNECTED!
        left
        have hYS_le1 : YS.encard ≤ 1 := by
          cases hc : YS.encard with
          | top => rw [hc] at hYS2; exact absurd (le_top) hYS2
          | coe k =>
            rw [hc] at hYS2
            have hk : ¬ 2 ≤ k := fun h => hYS2 (by exact_mod_cast h)
            have : k ≤ 1 := by omega
            exact_mod_cast this
        have hrk_YS1 : (N ↾ S).eRk YS ≤ 1 := ((N ↾ S).eRk_le_encard YS).trans hYS_le1
        have hrk_XS4 : (N ↾ S).eRk XS ≤ 4 := by rw [hrk_XS]; exact (N.eRk_mono inter_subset_left).trans hXr4
        have hle5 : (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ (N ↾ S).eRank := by
          rw [hNS_rk]; calc (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ 4 + 1 := add_le_add hrk_XS4 hrk_YS1
            _ = 5 := by norm_num
        have hge5 : (N ↾ S).eRank ≤ (N ↾ S).eRk XS + (N ↾ S).eRk YS := by
          rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
        exact ⟨XS, YS, hdisjS, hXS_ne, hYS_ne,
          eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS (le_antisymm hle5 hge5)⟩
    · -- |XS| = 1 -> XS is a single coloop, so N ↾ S is DISCONNECTED!
      left
      have hXS_le1 : XS.encard ≤ 1 := by
        cases hc : XS.encard with
        | top => rw [hc] at hXS2; exact absurd (le_top) hXS2
        | coe k =>
          rw [hc] at hXS2
          have hk : ¬ 2 ≤ k := fun h => hXS2 (by exact_mod_cast h)
          have : k ≤ 1 := by omega
          exact_mod_cast this
      have hrk_XS1 : (N ↾ S).eRk XS ≤ 1 := ((N ↾ S).eRk_le_encard XS).trans hXS_le1
      have hrk_YS4 : (N ↾ S).eRk YS ≤ 4 := by rw [hrk_YS]; exact (N.eRk_mono inter_subset_left).trans hYr4
      have hle5 : (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ (N ↾ S).eRank := by
        rw [hNS_rk]; calc (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ 1 + 4 := add_le_add hrk_XS1 hrk_YS4
          _ = 5 := by norm_num
      have hge5 : (N ↾ S).eRank ≤ (N ↾ S).eRk XS + (N ↾ S).eRk YS := by
        rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
      exact ⟨XS, YS, hdisjS, hXS_ne, hYS_ne,
        eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS (le_antisymm hle5 hge5)⟩

/-- **Simplicity Rules Out Rank-1 2-Sum Components (`simple_twoSum_eRank_ge_two`):**
If `twoSum M₁ p₁ M₂ p₂` is simple and `|E(M₁)| ≥ 3`, `|E(M₂)| ≥ 3`, then BOTH `M₁` and `M₂`
have rank `≥ 2` (so at total rank 5, the component ranks MUST be `{3, 3}` or `{4, 2}`)! -/
theorem simple_twoSum_eRank_ge_two
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (hE₁ : 3 ≤ M₁.E.encard) (hE₂ : 3 ≤ M₂.E.encard)
    (hsimp : IsSimpleMatroid (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂)) :
    2 ≤ M₁.eRank ∧ 2 ≤ M₂.eRank := by
  let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  have h1 : 2 ≤ M₁.eRank := by
    have hdiff : 2 ≤ (M₁.E \ {p₁}).encard := by
      have hins := Set.encard_insert_of_notMem (a := p₁) (s := M₁.E \ {p₁}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₁.mem_ground] at hins
      cases hc : (M₁.E \ {p₁}).encard with
      | top => simp
      | coe k =>
        rw [hc] at hins
        have h3 : (3 : ℕ∞) ≤ (k : ℕ∞) + 1 := by rw [← hins]; exact hE₁
        have hk : 3 ≤ k + 1 := by exact_mod_cast h3
        have : 2 ≤ k := by omega
        exact_mod_cast this
    obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiff)
    have hxT : Sum.inl x ∈ T.E := Or.inl ⟨x, hx, rfl⟩
    have hyT : Sum.inl y ∈ T.E := Or.inl ⟨y, hy, rfl⟩
    have hind : T.Indep {Sum.inl x, Sum.inl y} := hsimp.2 _ hxT _ hyT (fun h => hxy (Sum.inl.inj h))
    obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
    have hxy_sub : ({x, y} : Set α₁) ⊆ {u | Sum.inl u ∈ B} := pair_subset (hsub (by simp)) (hsub (by simp))
    have hM₁_ind : M₁.Indep {x, y} := by
      rcases (twoSum_isBase_iff M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ B).mp hB with ⟨_, ⟨hB₁, _⟩ | ⟨hB₁, _⟩⟩
      · exact hB₁.indep.subset hxy_sub
      · exact hB₁.indep.subset (hxy_sub.trans (subset_insert p₁ _))
    calc (2 : ℕ∞) = ({x, y} : Set α₁).encard := (Set.encard_pair hxy).symm
      _ = M₁.eRk {x, y} := hM₁_ind.eRk_eq_encard.symm
      _ ≤ M₁.eRank := M₁.eRk_le_eRank _
  have h2 : 2 ≤ M₂.eRank := by
    have hdiff : 2 ≤ (M₂.E \ {p₂}).encard := by
      have hins := Set.encard_insert_of_notMem (a := p₂) (s := M₂.E \ {p₂}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₂.mem_ground] at hins
      cases hc : (M₂.E \ {p₂}).encard with
      | top => simp
      | coe k =>
        rw [hc] at hins
        have h3 : (3 : ℕ∞) ≤ (k : ℕ∞) + 1 := by rw [← hins]; exact hE₂
        have hk : 3 ≤ k + 1 := by exact_mod_cast h3
        have : 2 ≤ k := by omega
        exact_mod_cast this
    obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiff)
    have hxT : Sum.inr x ∈ T.E := Or.inr ⟨x, hx, rfl⟩
    have hyT : Sum.inr y ∈ T.E := Or.inr ⟨y, hy, rfl⟩
    have hind : T.Indep {Sum.inr x, Sum.inr y} := hsimp.2 _ hxT _ hyT (fun h => hxy (Sum.inr.inj h))
    obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
    have hxy_sub : ({x, y} : Set α₂) ⊆ {v | Sum.inr v ∈ B} := pair_subset (hsub (by simp)) (hsub (by simp))
    have hM₂_ind : M₂.Indep {x, y} := by
      rcases (twoSum_isBase_iff M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ B).mp hB with ⟨_, ⟨_, hB₂⟩ | ⟨_, hB₂⟩⟩
      · exact hB₂.indep.subset (hxy_sub.trans (subset_insert p₂ _))
      · exact hB₂.indep.subset hxy_sub
    calc (2 : ℕ∞) = ({x, y} : Set α₂).encard := (Set.encard_pair hxy).symm
      _ = M₂.eRk {x, y} := hM₂_ind.eRk_eq_encard.symm
      _ ≤ M₂.eRank := M₂.eRk_le_eRank _
  exact ⟨h1, h2⟩

/-- Helper: any finite simple rank-5 matroid that is not 3-connected satisfies `SatisfiesRota _ 5`. -/
theorem finite_simple_rank5_non3connected_rota.{u} {β : Type u} (N : Matroid β)
    (hfin : N.Finite) (hN5 : N.eRank = 5) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (hcert : Rank4LratBundle) (hOxley : OxleyThm831Finite.{u}) :
    SatisfiesRota N 5 := by
  by_cases hdisc : IsDisconnectedMatroid N
  · -- Disconnected simple rank-5 matroid -> nontrivial disjoint sum of ranks r₁ + r₂ = 5, 1 ≤ r₁, r₂ ≤ 4!
    obtain ⟨X, Y, hdisj, hXne, hYne, hNeq⟩ := hdisc
    have hNE : N.E = X ∪ Y := by rw [hNeq]; simp
    have hXE : X ⊆ N.E := hNE ▸ subset_union_left
    have hYE : Y ⊆ N.E := hNE ▸ subset_union_right
    have hsum : (N ↾ X).eRank + (N ↾ Y).eRank = 5 := by
      have := eRank_disjointSum (N ↾ X) (N ↾ Y) (by simpa using hdisj)
      rw [← hNeq, hN5] at this; exact this.symm
    have h1X : 1 ≤ (N ↾ X).eRank := by
      obtain ⟨x, hx⟩ := hXne
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {x} := by rw [(hNs.1 x (hXE hx)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk X := N.eRk_mono (singleton_subset_iff.mpr hx)
    have h1Y : 1 ≤ (N ↾ Y).eRank := by
      obtain ⟨y, hy⟩ := hYne
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {y} := by rw [(hNs.1 y (hYE hy)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk Y := N.eRk_mono (singleton_subset_iff.mpr hy)
    cases hr1 : (N ↾ X).eRank with
    | top => rw [hr1] at hsum; simp at hsum
    | coe r₁ =>
      cases hr2 : (N ↾ Y).eRank with
      | top => rw [hr2] at hsum; simp at hsum
      | coe r₂ =>
        rw [hr1] at hsum h1X
        rw [hr2] at hsum h1Y
        have hadd : r₁ + r₂ = 5 := by exact_mod_cast hsum
        have hr1_pos : 1 ≤ r₁ := by exact_mod_cast h1X
        have hr2_pos : 1 ≤ r₂ := by exact_mod_cast h1Y
        have hrota : SatisfiesRota ((N ↾ X).disjointSum (N ↾ Y) (by simpa using hdisj)) (r₁ + r₂) :=
          disjointSum_satisfiesRota_of_components (N ↾ X) (N ↾ Y) (by simpa using hdisj) hr1 hr2
            (rank_le_four_cyclic_band hcert hr1 hr1_pos (by omega) (by omega))
            (rank_le_four_cyclic_band hcert hr2 hr2_pos (by omega) (by omega))
        rw [hadd] at hrota
        rwa [← hNeq] at hrota
  · -- Connected finite simple rank-5 matroid with a 2-separation -> Oxley 8.3.1 2-sum of ranks {3,3} or {4,2}!
    have h2sep : HasTwoSeparation N := hNot3.resolve_left hdisc
    obtain ⟨n₁, n₂, M₁, p₁, M₂, p₂, hp₁, hnc₁, hp₂, hnc₂, φ, hE₁, hE₂, hiso⟩ :=
      hOxley N hfin hdisc h2sep
    let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
    have hT_simp : IsSimpleMatroid T := hiso.isSimple hNs
    have hT_rk : T.eRank = 5 := (eRank_eq_of_simplification hiso.toSimplification).symm.trans hN5
    have ⟨hge1, hge2⟩ := simple_twoSum_eRank_ge_two M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hE₁ hE₂ hT_simp
    -- Extract finite Nat ranks r₁, r₂ of M₁, M₂ (finite ground sets `Fin n₁`, `Fin n₂`!)
    have hM₁_ne : M₁.eRank ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (M₁.eRk_ground ▸ M₁.eRk_le_encard M₁.E) (Set.encard_lt_top_iff.mpr (Set.toFinite M₁.E)))
    have hM₂_ne : M₂.eRank ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (M₂.eRk_ground ▸ M₂.eRk_le_encard M₂.E) (Set.encard_lt_top_iff.mpr (Set.toFinite M₂.E)))
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, M₁.eRank = r₁ := ⟨M₁.eRank.toNat, (ENat.natCast_toNat hM₁_ne).symm⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℕ, M₂.eRank = r₂ := ⟨M₂.eRank.toNat, (ENat.natCast_toNat hM₂_ne).symm⟩
    have hr₁_ge2 : 2 ≤ r₁ := by rw [hr₁] at hge1; exact_mod_cast hge1
    have hr₂_ge2 : 2 ≤ r₂ := by rw [hr₂] at hge2; exact_mod_cast hge2
    have hTrk_eq : T.eRank = (r₁ + r₂ - 1 : ℕ) :=
      eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
    have hr_sum : r₁ + r₂ - 1 = 5 := by
      have : ((r₁ + r₂ - 1 : ℕ) : ℕ∞) = (5 : ℕ∞) := hTrk_eq.symm.trans hT_rk
      exact_mod_cast this
    have hT_rota : SatisfiesRota T 5 := by
      rw [← hr_sum]
      exact corollary_B3a_twoSum_rank_le_four_rota M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
        (by omega) (by omega) (by omega) (by omega) hr₁ hr₂ hcert
    exact satisfiesRota_of_simplification hiso.toSimplification hT_rota

/-- **Corollary B3b (Main Structural Theorem — ALL Rank-5 Matroids Whose Simplification Is Not 3-Connected):**
For EVERY rank-5 matroid `M : Matroid α` (**finite or infinite, simple or non-simple, representable
or non-representable**!) whose simplification `N : Matroid β` (`IsSimplificationMap M N π`,
`IsSimpleMatroid N`) is not 3-connected (`IsNot3Connected N`), `M` satisfies Rota's Basis
Conjecture (`SatisfiesRota M 5`), modulo `Rank4LratBundle` and finite `OxleyThm831Finite`! -/
theorem corollary_B3b_rank5_non3connected_rota.{u, v} {α : Type u} {β : Type v}
    (M : Matroid α) (N : Matroid β) (π : α → β)
    (hπ : IsSimplificationMap M N π) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (hcert : Rank4LratBundle) (hOxley : OxleyThm831Finite.{v}) :
    SatisfiesRota M 5 := by
  apply satisfiesRota_of_simplification hπ
  intro hN5 B hB
  -- Restrict (possibly infinite) N to the finite set S = ⋃ i, B i (|S| ≤ 25)!
  obtain ⟨hfinS, _, hsimpS, hrkS, hBS, hNot3S⟩ :=
    finite_restriction_preserves_not_3connected N hN5 hNs hNot3 B hB
  have hS_sub : (⋃ i : Fin 5, B i) ⊆ N.E := iUnion_subset (fun i => (hB i).subset_ground)
  have hrotaS : SatisfiesRota (N ↾ ⋃ i : Fin 5, B i) 5 :=
    finite_simple_rank5_non3connected_rota (N ↾ ⋃ i : Fin 5, B i) hfinS hrkS hsimpS hNot3S hcert hOxley
  obtain ⟨A, hArow, hAcol⟩ := hrotaS hrkS B hBS
  refine ⟨A, hArow, fun j => ⟨(hAcol j).1, ?_⟩⟩
  -- Every basis of `N ↾ S` has rank 5 = N.eRank and is N-independent, hence is a basis of N!
  have hBj := (hAcol j).2
  have hI : N.Indep (Set.range fun i => A i j) := (Matroid.restrict_indep_iff.mp hBj.indep).1
  have hc : (Set.range fun i => A i j).encard = 5 := hBj.encard_eq_eRank.trans hrkS
  exact (isBase_iff_indep_encard_eq hN5).mpr ⟨hI, hc⟩

end CorollaryB3b

end Rota2Sum
