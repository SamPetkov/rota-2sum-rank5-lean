module

public import Rota2SumRank5.Matroid2SumCore
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# Module 2: Purely Analytic Pinned Cyclic Bands for Ranks 1, 2, 3 (Theorem B2 & Corollaries B2a–B2b)

This module proves **Theorem B2** and **Corollaries B2a–B2b** from first principles in Lean 4.27 /
Mathlib v4.27.0 with **ZERO SAT certificates, ZERO external axioms, and ZERO simplicity assumptions**
(valid for finite or infinite, non-simple, non-representable matroids):

1. **General Contraction All-Pinned Lifting (`all_pinned_of_contract_cyclic_band`):**
   If `M.contract {p}` has cyclic `(r - 1)`-bands of length `k`, then `M` has all-pinned (`m = k`)
   cyclic `r`-bands of length `k` (used for both Rank 3 from Rank 2 and Rank 4 from Rank 3).
2. **Rank 1 & Rank 2 Arbitrary-Subset Pinned Cyclic Bands (`rank1_arbitrary_pinned_cyclic_band`,
   `rank2_arbitrary_pinned_cyclic_band`):**
   Proved for ANY predicate `P : Fin k → Prop` (not only contiguous arcs!) and all `k ≥ r`.
3. **Rank 3 Universal Basis Insertion (`rank3_basis_insertion`) & Cyclic Bands (`rank3_cyclic_band`):**
   Self-contained geometric proof for all rank-3 matroids and all `k ≥ 2`, yielding Chan's 1995
   theorem (`rota_rank3`) at `k = 3`.
4. **Hall's Marriage Theorem on 3 Lines (`rank3_hall_three_lines_insertion`):**
   Proved via Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`, establishing the
   zero-swap transition from `m` pinned rows to `m + 1` rows (including elements parallel to `p`).
5. **Theorem B2 (`rank3_pinned_cyclic_band`, `rank_le_three_pinned_cyclic_band`):**
   For every matroid `M` of rank `1 ≤ r ≤ 3`, every element `p`, every `k ≥ r`, and every `m ≤ k`,
   `HasContiguousPinnedCyclicBand M r p k m` holds unconditionally.
6. **Corollaries B2a & B2b (100% Unconditional, Zero-SAT Lean 4 Theorems):**
   Every 2-sum of rank ≤ 3 matroids (including connected rank-5 girth-3 non-paving non-SBO
   non-representable `F₇ ⊕₂ F₇⁻` and parallel-to-`p` extensions `F₇^{+p} ⊕₂ F₇⁻`), every finite
   direct sum of rank ≤ 3 matroids, and every finite direct sum with up to 2 two-sums of rank ≤ 3
   matroids plus arbitrarily many rank ≤ 3 matroids satisfies Rota's Basis Conjecture!
-/

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Elementary Rank-1/2/3 Matroid Helpers & Contraction All-Pinned Lifting -/

section SmallRankHelpers

variable {α : Type*} {M : Matroid α}

private lemma triple_swap12 (a b c : α) : ({a, b, c} : Set α) = {b, a, c} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
private lemma triple_swap23 (a b c : α) : ({a, b, c} : Set α) = {a, c, b} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
private lemma triple_swap13 (a b c : α) : ({a, b, c} : Set α) = {c, b, a} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
private lemma triple_rot1 (a b c : α) : ({a, b, c} : Set α) = {b, c, a} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
private lemma triple_rot2 (a b c : α) : ({a, b, c} : Set α) = {c, a, b} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

lemma isBase_iff_indep_encard_eq {I : Set α} {n : ℕ} (hM : M.eRank = n) :
    M.IsBase I ↔ M.Indep I ∧ I.encard = n := by
  constructor
  · intro hB
    exact ⟨hB.indep, hB.encard_eq_eRank.trans hM⟩
  · rintro ⟨hI, hcard⟩
    have hfin : I.Finite := Set.finite_of_encard_eq_coe hcard
    exact hI.isBase_of_eRk_ge hfin (by rw [hI.eRk_eq_encard, hcard, hM])

lemma indep_singleton_of_isBase_mem {B : Set α} {a : α} (hB : M.IsBase B) (ha : a ∈ B) :
    M.Indep {a} :=
  hB.indep.subset (singleton_subset_iff.mpr ha)

/-- Two elements `a, b` form an independent 2-element set. -/
def Indep2 (M : Matroid α) (a b : α) : Prop :=
  M.Indep {a, b} ∧ a ≠ b

lemma Indep2.symm {a b : α} (h : Indep2 M a b) : Indep2 M b a :=
  ⟨by rw [pair_comm]; exact h.1, h.2.symm⟩

lemma Indep2.indep_left {a b : α} (h : Indep2 M a b) : M.Indep {a} :=
  h.1.subset (by simp)

lemma Indep2.indep_right {a b : α} (h : Indep2 M a b) : M.Indep {b} :=
  h.1.subset (by simp)

lemma Indep2.mem_ground_left {a b : α} (h : Indep2 M a b) : a ∈ M.E :=
  h.1.subset_ground (by simp)

lemma Indep2.mem_ground_right {a b : α} (h : Indep2 M a b) : b ∈ M.E :=
  h.1.subset_ground (by simp)

lemma Indep2.encard {a b : α} (h : Indep2 M a b) : ({a, b} : Set α).encard = 2 :=
  Set.encard_pair h.2

lemma Indep2.eRk {a b : α} (h : Indep2 M a b) : M.eRk {a, b} = 2 := by
  rw [h.1.eRk_eq_encard, h.encard]

lemma indep2_iff_notMem_closure {a b : α} (ha : M.Indep {a}) (hb : M.Indep {b}) :
    Indep2 M a b ↔ a ∉ M.closure {b} := by
  constructor
  · intro h hab
    have h1 : M.eRk {a, b} ≤ 1 := by
      have hsub : ({a, b} : Set α) ⊆ M.closure {b} :=
        pair_subset hab (M.mem_closure_self b (hb.subset_ground (mem_singleton b)))
      calc M.eRk {a, b} ≤ M.eRk (M.closure {b}) := M.eRk_mono hsub
        _ = M.eRk {b} := M.eRk_closure_eq {b}
        _ = 1 := by rw [hb.eRk_eq_encard, Set.encard_singleton]
    rw [h.eRk] at h1
    exact absurd h1 (by decide)
  · intro hab
    have hne : a ≠ b := fun h => hab (h ▸ M.mem_closure_self b (hb.subset_ground (mem_singleton b)))
    have hind : M.Indep (insert a {b}) :=
      ((hb.notMem_closure_iff (ha.subset_ground (mem_singleton a))).mp hab).1
    exact ⟨hind, hne⟩

/-- Parallelism for non-loops: `a` and `b` are independent singletons with `a ∈ M.closure {b}`. -/
def Par (M : Matroid α) (a b : α) : Prop :=
  M.Indep {a} ∧ M.Indep {b} ∧ a ∈ M.closure {b}

lemma Par.closure_eq {a b : α} (h : Par M a b) : M.closure {a} = M.closure {b} := by
  apply subset_antisymm
  · exact M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h.2.2)
  · apply M.closure_subset_closure_of_subset_closure
    rw [singleton_subset_iff]
    by_contra hba
    have h2 : Indep2 M b a := (indep2_iff_notMem_closure h.2.1 h.1).mpr hba
    exact (indep2_iff_notMem_closure h.1 h.2.1).mp h2.symm h.2.2

lemma Par.symm {a b : α} (h : Par M a b) : Par M b a :=
  ⟨h.2.1, h.1, h.closure_eq ▸ M.mem_closure_self b (h.2.1.subset_ground (mem_singleton b))⟩

lemma Par.trans {a b c : α} (hab : Par M a b) (hbc : Par M b c) : Par M a c :=
  ⟨hab.1, hbc.2.1, hbc.closure_eq ▸ hab.2.2⟩

lemma par_or_indep2 {a b : α} (ha : M.Indep {a}) (hb : M.Indep {b}) :
    Par M a b ∨ Indep2 M a b := by
  by_cases h : a ∈ M.closure {b}
  · exact Or.inl ⟨ha, hb, h⟩
  · exact Or.inr ((indep2_iff_notMem_closure ha hb).mpr h)

lemma Par.closure_pair_eq_left {a b c : α} (hab : Par M a b) :
    M.closure {a, c} = M.closure {b, c} := by
  have h1 : M.closure {a} = M.closure {b} := hab.closure_eq
  calc M.closure {a, c} = M.closure ({a} ∪ {c}) := rfl
    _ = M.closure (M.closure {a} ∪ {c}) := (M.closure_union_closure_left_eq {a} {c}).symm
    _ = M.closure (M.closure {b} ∪ {c}) := by rw [h1]
    _ = M.closure ({b} ∪ {c}) := M.closure_union_closure_left_eq {b} {c}
    _ = M.closure {b, c} := rfl

lemma Par.closure_pair_eq_right {a b c : α} (hab : Par M a b) :
    M.closure {c, a} = M.closure {c, b} := by
  rw [pair_comm c a, pair_comm c b]
  exact hab.closure_pair_eq_left

lemma Par.indep2_left {a b c : α} (hab : Par M a b) (h : Indep2 M a c) : Indep2 M b c := by
  rw [indep2_iff_notMem_closure hab.2.1 h.indep_right]
  intro hb
  have ha : a ∈ M.closure {c} :=
    M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb) hab.2.2
  exact (indep2_iff_notMem_closure hab.1 h.indep_right).mp h ha

lemma Par.indep2_right {a b c : α} (hab : Par M a b) (h : Indep2 M c a) : Indep2 M c b :=
  (hab.indep2_left h.symm).symm

lemma isBase_rank1_exists {B : Set α} (hM : M.eRank = 1) (hB : M.IsBase B) :
    ∃ a, B = {a} :=
  Set.encard_eq_one.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank2_exists {B : Set α} (hM : M.eRank = 2) (hB : M.IsBase B) :
    ∃ a b, a ≠ b ∧ B = {a, b} :=
  Set.encard_eq_two.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank2_pair_iff {a b : α} (hM : M.eRank = 2)
    (ha : M.Indep {a}) (hb : M.Indep {b}) :
    M.IsBase {a, b} ↔ M.closure {a} ≠ M.closure {b} := by
  constructor
  · intro hB heq
    have h2 : Indep2 M a b := by
      refine ⟨hB.indep, ?_⟩
      intro hab
      have hc : ({a, b} : Set α).encard = 2 := hB.encard_eq_eRank.trans hM
      rw [hab, pair_eq_singleton, Set.encard_singleton] at hc
      exact absurd hc (by decide)
    have hmem : a ∈ M.closure {b} := by
      rw [← heq]; exact M.mem_closure_self a (ha.subset_ground (mem_singleton a))
    exact (indep2_iff_notMem_closure ha hb).mp h2 hmem
  · intro hne
    have hnotmem : a ∉ M.closure {b} := fun hab => hne (Par.closure_eq ⟨ha, hb, hab⟩)
    have h2 : Indep2 M a b := (indep2_iff_notMem_closure ha hb).mpr hnotmem
    exact (isBase_iff_indep_encard_eq hM).mpr ⟨h2.1, h2.encard⟩

lemma isBase_rank3_exists {B : Set α} (hM : M.eRank = 3) (hB : M.IsBase B) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B = {a, b, c} :=
  Set.encard_eq_three.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank3_iff {a b c : α} (hM : M.eRank = 3) (hab : Indep2 M a b) (hc : c ∈ M.E) :
    M.IsBase {a, b, c} ↔ c ∉ M.closure {a, b} := by
  have hcomm : ({a, b, c} : Set α) = insert c {a, b} := triple_rot2 a b c
  constructor
  · intro hB hmem
    have hsub : ({a, b, c} : Set α) ⊆ M.closure {a, b} := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_left
      · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_right
      · exact hmem
    have hle : M.eRk {a, b, c} ≤ 2 := by
      calc M.eRk {a, b, c} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
        _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
        _ = 2 := hab.eRk
    rw [hB.eRk_eq_eRank, hM] at hle
    exact absurd hle (by decide)
  · intro hnot
    have ⟨hind, hcmem⟩ := (hab.1.notMem_closure_iff hc).mp hnot
    rw [← hcomm] at hind
    have hcard : ({a, b, c} : Set α).encard = 3 := by
      rw [hcomm, Set.encard_insert_of_notMem hcmem, hab.encard]; norm_num
    exact (isBase_iff_indep_encard_eq hM).mpr ⟨hind, hcard⟩

lemma isBase_rank3_indep2_12 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M a b := by
  refine ⟨hB.indep.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto), ?_⟩
  intro hab
  have hc : ({a, b, c} : Set α).encard = 3 := hB.encard_eq_eRank.trans hM
  rw [hab] at hc
  have hpair : ({b, b, c} : Set α) = {b, c} := by ext x; simp
  rw [hpair] at hc
  have hle : ({b, c} : Set α).encard ≤ 2 := by
    by_cases hbc : b = c
    · rw [hbc, pair_eq_singleton, Set.encard_singleton]; exact (by decide : (1 : ℕ∞) ≤ 2)
    · rw [Set.encard_pair hbc]
  rw [hc] at hle
  exact absurd hle (by decide)

lemma isBase_rank3_indep2_13 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M a c :=
  isBase_rank3_indep2_12 hM (triple_swap23 a b c ▸ hB)

lemma isBase_rank3_indep2_23 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M b c :=
  isBase_rank3_indep2_12 hM (triple_rot1 a b c ▸ hB)

lemma isBase_rank3_notMem_closure {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    c ∉ M.closure {a, b} :=
  (isBase_rank3_iff hM (isBase_rank3_indep2_12 hM hB) (hB.subset_ground (by simp))).mp hB

/-- **Flat Modularity at Rank 3 (Unique Line Lemma):** -/
lemma closure_pair_eq_of_mem {a b c d : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hcd : Indep2 M c d)
    (hc : c ∈ M.closure {a, b}) (hd : d ∈ M.closure {a, b}) :
    M.closure {c, d} = M.closure {a, b} := by
  apply subset_antisymm
  · exact M.closure_subset_closure_of_subset_closure (pair_subset hc hd)
  · apply M.closure_subset_closure_of_subset_closure
    refine pair_subset ?_ ?_
    · by_contra ha
      have hB : M.IsBase {c, d, a} := (isBase_rank3_iff hM hcd hab.mem_ground_left).mpr ha
      have hsub : ({c, d, a} : Set α) ⊆ M.closure {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact hc
        · exact hd
        · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_left
      have hle : M.eRk {c, d, a} ≤ 2 := by
        calc M.eRk {c, d, a} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
          _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
          _ = 2 := hab.eRk
      rw [hB.eRk_eq_eRank, hM] at hle
      exact absurd hle (by decide)
    · by_contra hb
      have hB : M.IsBase {c, d, b} := (isBase_rank3_iff hM hcd hab.mem_ground_right).mpr hb
      have hsub : ({c, d, b} : Set α) ⊆ M.closure {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact hc
        · exact hd
        · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_right
      have hle : M.eRk {c, d, b} ≤ 2 := by
        calc M.eRk {c, d, b} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
          _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
          _ = 2 := hab.eRk
      rw [hB.eRk_eq_eRank, hM] at hle
      exact absurd hle (by decide)

lemma par_of_mem_inter_ne {a b c d u v : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hcd : Indep2 M c d)
    (hne : M.closure {a, b} ≠ M.closure {c, d})
    (hu : M.Indep {u}) (hv : M.Indep {v})
    (hu1 : u ∈ M.closure {a, b}) (hu2 : u ∈ M.closure {c, d})
    (hv1 : v ∈ M.closure {a, b}) (hv2 : v ∈ M.closure {c, d}) :
    Par M u v := by
  rcases par_or_indep2 hu hv with hpar | hind
  · exact hpar
  · exfalso
    have h1 := closure_pair_eq_of_mem hM hab hind hu1 hv1
    have h2 := closure_pair_eq_of_mem hM hcd hind hu2 hv2
    exact hne (h1.symm.trans h2)

lemma not_all_mem_line {a b x y z : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hB : M.IsBase {x, y, z}) :
    ¬ (x ∈ M.closure {a, b} ∧ y ∈ M.closure {a, b} ∧ z ∈ M.closure {a, b}) := by
  rintro ⟨hx, hy, hz⟩
  have hxy : Indep2 M x y := isBase_rank3_indep2_12 hM hB
  have heq : M.closure {x, y} = M.closure {a, b} := closure_pair_eq_of_mem hM hab hxy hx hy
  exact isBase_rank3_notMem_closure hM hB (heq ▸ hz)

lemma Par.isBase_rank3_left {a a' b c : α} (hM : M.eRank = 3)
    (haa' : Par M a a') (hB : M.IsBase {a, b, c}) : M.IsBase {a', b, c} := by
  have hbc : Indep2 M b c := isBase_rank3_indep2_23 hM hB
  have ha_not : a ∉ M.closure {b, c} :=
    isBase_rank3_notMem_closure hM (triple_rot1 a b c ▸ hB)
  have ha'_not : a' ∉ M.closure {b, c} := by
    intro hmem
    have hsub : M.closure {a'} ⊆ M.closure {b, c} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hmem)
    exact ha_not (hsub haa'.2.2)
  have hres : M.IsBase {b, c, a'} :=
    (isBase_rank3_iff hM hbc (haa'.2.1.subset_ground (mem_singleton a'))).mpr ha'_not
  exact triple_rot2 b c a' ▸ hres

/-- Contraction of a non-loop drops `eRank` by 1. -/
theorem eRank_contract_singleton {p : α} {r : ℕ}
    (hp : M.Indep {p}) (hM : M.eRank = r) (hr : 1 ≤ r) :
    (M.contract {p}).eRank = (r - 1 : ℕ) := by
  obtain ⟨B, hB⟩ := (M.contract {p}).exists_isBase
  have ⟨hBp, hdisj⟩ := hp.contract_isBase_iff.mp hB
  have hp_not : p ∉ B := Set.disjoint_singleton_right.mp hdisj
  have hcard : (B ∪ {p}).encard = r := hBp.encard_eq_eRank.trans hM
  rw [Set.union_singleton, Set.encard_insert_of_notMem hp_not] at hcard
  rw [← hB.encard_eq_eRank]
  cases hc : B.encard with
  | top => rw [hc] at hcard; simp at hcard
  | coe m =>
    rw [hc] at hcard
    have hm : m + 1 = r := by exact_mod_cast hcard
    have : m = r - 1 := by omega
    subst this; rfl

/-- **General All-Pinned (`m = k`) Lifting Theorem via Contraction:**
If `M.contract {p}` admits cyclic `(r - 1)`-bands of length `k` whenever `{p}` is independent,
then `M` admits all-pinned (`m = k`) cyclic `r`-bands of length `k` at `p`. -/
theorem all_pinned_of_contract_cyclic_band {r k : ℕ} {p : α}
    (hM : M.eRank = r) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hcon : M.Indep {p} → HasCyclicBand (M.contract {p}) (r - 1) k) :
    HasContiguousPinnedCyclicBand M r p k k := by
  intro B hB hpin
  have hp_mem : ∀ i : Fin k, p ∈ B i := fun i => hpin i i.isLt
  have hp_ind : M.Indep {p} := indep_singleton_of_isBase_mem (hB ⟨0, hk⟩) (hp_mem ⟨0, hk⟩)
  let B' : Fin k → Set α := fun i => B i \ {p}
  have hB' : ∀ i, (M.contract {p}).IsBase (B' i) := fun i => by
    rw [hp_ind.contract_isBase_iff]
    refine ⟨?_, Set.disjoint_sdiff_left⟩
    have hunion : B i \ {p} ∪ {p} = B i := Set.sdiff_union_of_subset (singleton_subset_iff.mpr (hp_mem i))
    rw [hunion]; exact hB i
  obtain ⟨g, hgrow, hgcol⟩ := hcon hp_ind B' hB'
  let f : Fin k → Fin r → α := fun i d =>
    if hd : d.val = 0 then p else g i ⟨d.val - 1, by omega⟩
  have hfrow : ∀ i, Set.range (f i) = B i := by
    intro i; ext a; simp only [mem_range]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [f]; split_ifs with hd
      · exact hp_mem i
      · have hm : g i ⟨d.val - 1, by omega⟩ ∈ Set.range (g i) := ⟨_, rfl⟩
        rw [(hgrow i).2] at hm; exact hm.1
    · intro ha
      by_cases hap : a = p
      · subst hap; exact ⟨⟨0, hr⟩, by simp [f]⟩
      · have hm : a ∈ Set.range (g i) := by
          rw [(hgrow i).2]; exact ⟨ha, hap⟩
        obtain ⟨u, rfl⟩ := hm
        refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
        have hne : u.val + 1 ≠ 0 := by omega
        dsimp only [f]; rw [dite_eq_right hne]
        rfl
  refine ⟨f, fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i _ => by simp [f], fun j => ?_⟩
  have hk_pos : 0 < k := hk
  let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hbase_con := hgcol j1
  have hdiag_eq : Set.range (fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
      Set.range (fun u : Fin (r - 1) =>
        g ⟨(j1.val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) ∪ {p} := by
    ext a; simp only [mem_range, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [f]
      split_ifs with hd
      · exact Or.inr rfl
      · left; refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
        have hival : (j1.val + (d.val - 1)) % k = (j.val + d.val) % k := by
          dsimp only [j1]; rw [Nat.mod_add_mod]; congr 1; omega
        have hfin : (⟨(j1.val + (d.val - 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]
    · rintro (⟨u, rfl⟩ | rfl)
      · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
        have hne : u.val + 1 ≠ 0 := by omega
        dsimp only [f]; rw [dite_eq_right hne]
        have hival : (j.val + (u.val + 1)) % k = (j1.val + u.val) % k := by
          dsimp only [j1]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 u.val]
        have hfin : (⟨(j.val + (u.val + 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j1.val + u.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]; congr 1
      · exact ⟨⟨0, hr⟩, by simp [f]⟩
  rw [hdiag_eq]
  exact (hp_ind.contract_isBase_iff.mp hbase_con).1

end SmallRankHelpers

/-! ### Section 2: Ranks 1 & 2 — Cyclic Bands & Arbitrary-Subset Pinned Cyclic Bands -/

section Rank1And2

variable {α : Type*}

/-- Rank-1 arbitrary-subset pinned cyclic band (holds for EVERY `P : Fin k → Prop` and `k ≥ 1`). -/
theorem rank1_arbitrary_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 1)
    {k : ℕ} (hk : 1 ≤ k) (p : α) (P : Fin k → Prop) :
    HasArbitraryPinnedCyclicBand M 1 p k P := by
  classical
  intro B hB hpin
  have hex : ∀ i, ∃ a, B i = {a} := fun i => isBase_rank1_exists hM (hB i)
  choose a ha using hex
  let f : Fin k → Fin 1 → α := fun i _ => a i
  have hfrow : ∀ i, Set.range (f i) = B i := fun i => by
    rw [ha i]; ext x; simp [f]
  refine ⟨f, fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i hi => ?_, fun j => ?_⟩
  · have hpm : p ∈ B i := hpin i hi
    rw [ha i, mem_singleton_iff] at hpm
    exact hpm.symm
  · have heq : Set.range (fun d : Fin 1 =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) = B j := by
      rw [ha j]; ext x; simp only [mem_range, mem_singleton_iff, f]
      constructor
      · rintro ⟨d, rfl⟩; fin_cases d; simp [Nat.mod_eq_of_lt j.isLt]
      · rintro rfl; exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
    rw [heq]; exact hB j

/-- Rank-1 contiguous pinned cyclic band. -/
theorem rank1_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 1)
    {k : ℕ} (hk : 1 ≤ k) (p : α) (m : ℕ) :
    HasContiguousPinnedCyclicBand M 1 p k m :=
  rank1_arbitrary_pinned_cyclic_band hM hk p _

/-- Rank-1 ordinary cyclic band. -/
theorem rank1_cyclic_band {M : Matroid α} (hM : M.eRank = 1) {k : ℕ} (hk : 1 ≤ k) :
    HasCyclicBand M 1 k := by
  intro B hB
  obtain ⟨a, _⟩ := isBase_rank1_exists hM (hB ⟨0, hk⟩)
  obtain ⟨f, hrow, _, hcol⟩ := rank1_pinned_cyclic_band hM hk a 0 B hB (fun _ h => absurd h (Nat.not_lt_zero _))
  exact ⟨f, hrow, hcol⟩

/-- Pair form of the Rank-2 Cyclic-Band Theorem (all `k ≥ 2`). -/
theorem rank2_cyclic_band_pairs {M : Matroid α} (hM : M.eRank = 2) {k : ℕ} (hk : 2 ≤ k)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ (x y : Fin k → α),
      (∀ i, {x i, y i} = B i) ∧
      (∀ j : Fin k, M.IsBase {y j, x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩}) := by
  classical
  have hex : ∀ i, ∃ u v, u ≠ v ∧ B i = {u, v} := fun i => isBase_rank2_exists hM (hB i)
  choose u v hne huv using hex
  have hu_ind : ∀ i, M.Indep {u i} := fun i =>
    indep_singleton_of_isBase_mem (hB i) (by rw [huv i]; simp)
  have hv_ind : ∀ i, M.Indep {v i} := fun i =>
    indep_singleton_of_isBase_mem (hB i) (by rw [huv i]; simp)
  have hcl_ne : ∀ i, M.closure {u i} ≠ M.closure {v i} := fun i =>
    (isBase_rank2_pair_iff hM (hu_ind i) (hv_ind i)).mp (by rw [← huv i]; exact hB i)
  let C : Fin k → Set (Set α) := fun i => {M.closure {u i}, M.closure {v i}}
  by_cases hall : ∀ i : Fin k, C i = C ⟨0, by omega⟩
  · let i0 : Fin k := ⟨0, by omega⟩
    let c0 := M.closure {u i0}
    let c1 := M.closure {v i0}
    have hc01 : c0 ≠ c1 := hcl_ne i0
    have hchoice : ∀ i, ∃ a b, {a, b} = B i ∧ M.closure {a} = c0 ∧ M.closure {b} = c1 := by
      intro i
      have hi : C i = C i0 := hall i
      have hu_mem : M.closure {u i} ∈ ({c0, c1} : Set (Set α)) := by
        change M.closure {u i} ∈ C i0; rw [← hi]; exact mem_insert _ _
      have hv_mem : M.closure {v i} ∈ ({c0, c1} : Set (Set α)) := by
        change M.closure {v i} ∈ C i0; rw [← hi]; exact mem_insert_of_mem _ (mem_singleton _)
      rcases hu_mem with hu0 | hu1
      · rcases hv_mem with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) (hcl_ne i)
        · exact ⟨u i, v i, (huv i).symm, hu0, hv1⟩
      · rcases hv_mem with hv0 | hv1
        · exact ⟨v i, u i, by rw [pair_comm, ← huv i], hv0, hu1⟩
        · exact absurd (hu1.trans hv1.symm) (hcl_ne i)
    choose x y hxy hx hy using hchoice
    refine ⟨x, y, hxy, fun j => ?_⟩
    have hyj : M.Indep {y j} :=
      indep_singleton_of_isBase_mem (hB j) (by rw [← hxy j]; exact mem_insert_of_mem _ (mem_singleton _))
    have hxj1 : M.Indep {x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩} :=
      indep_singleton_of_isBase_mem (hB _) (by rw [← hxy _]; exact mem_insert _ _)
    rw [isBase_rank2_pair_iff hM hyj hxj1, hy j, hx _]
    exact hc01.symm
  · push Not at hall
    have hex_step : ∃ m : Fin k, C m ≠ C ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      by_contra hno
      push Not at hno
      have heq0 : ∀ n (hn : n < k), C ⟨n, hn⟩ = C ⟨0, by omega⟩ := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          have hprev := hno ⟨n + 1, hn⟩
          have hmod : (n + 1 + k - 1) % k = n := by
            rw [show n + 1 + k - 1 = n + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(n + 1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨n, by omega⟩ :=
            Fin.ext hmod
          rw [hprev, hfin]
          exact ih (by omega)
      obtain ⟨i, hi⟩ := hall
      exact hi (heq0 i.val i.isLt)
    obtain ⟨m, hm⟩ := hex_step
    let mprev : Fin k := ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hstart : ∃ a b, {a, b} = B m ∧ M.closure {a} ∉ C mprev := by
      by_cases hu_m : M.closure {u m} ∉ C mprev
      · exact ⟨u m, v m, (huv m).symm, hu_m⟩
      · push Not at hu_m
        by_cases hv_m : M.closure {v m} ∉ C mprev
        · exact ⟨v m, u m, by rw [pair_comm, ← huv m], hv_m⟩
        · push Not at hv_m
          exfalso; apply hm
          have hsub : C m ⊆ C mprev := pair_subset hu_m hv_m
          have hc1 : (C m).encard = 2 := Set.encard_pair (hcl_ne m)
          have hc2 : (C mprev).encard = 2 := Set.encard_pair (hcl_ne mprev)
          exact Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub (by rw [hc1, hc2])
    obtain ⟨xm, ym, hB_m, hxm_not⟩ := hstart
    let idx : ℕ → Fin k := fun t => ⟨(m.val + t) % k, Nat.mod_lt _ (by omega)⟩
    let step : ℕ → α × α → α × α := fun t prev =>
      let i := idx (t + 1)
      if M.closure {u i} ≠ M.closure {prev.2} then (u i, v i) else (v i, u i)
    let seq : ℕ → α × α := Nat.rec (xm, ym) step
    have hseq_B : ∀ t, {(seq t).1, (seq t).2} = B (idx t) := by
      intro t
      induction t with
      | zero =>
        have hidx0 : idx 0 = m := Fin.ext (by simp [idx, Nat.mod_eq_of_lt m.isLt])
        rw [hidx0]; exact hB_m
      | succ t _ =>
        change {(step t (seq t)).1, (step t (seq t)).2} = B (idx (t + 1))
        dsimp only [step]
        by_cases h : M.closure {u (idx (t + 1))} ≠ M.closure {(seq t).2}
        · rw [ite_eq_left h]; exact (huv _).symm
        · rw [ite_eq_right h, pair_comm]; exact (huv _).symm
    have hseq_adj : ∀ t, M.closure {(seq t).2} ≠ M.closure {(seq (t + 1)).1} := by
      intro t
      change M.closure {(seq t).2} ≠ M.closure {(step t (seq t)).1}
      dsimp only [step]
      by_cases h : M.closure {u (idx (t + 1))} ≠ M.closure {(seq t).2}
      · rw [ite_eq_left h]; exact h.symm
      · rw [ite_eq_right h]; push Not at h
        intro heq; exact hcl_ne (idx (t + 1)) (h.trans heq)
    let off : Fin k → ℕ := fun i => (i.val + k - m.val) % k
    have hoff_lt : ∀ i, off i < k := fun i => Nat.mod_lt _ (by omega)
    have hidx_off : ∀ i, idx (off i) = i := by
      intro i
      apply Fin.ext; dsimp only [idx, off]
      have h1 : (m.val + (i.val + k - m.val) % k) % k = (m.val + (i.val + k - m.val)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show m.val + (i.val + k - m.val) = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    let x : Fin k → α := fun i => (seq (off i)).1
    let y : Fin k → α := fun i => (seq (off i)).2
    have hxy_B : ∀ i, {x i, y i} = B i := fun i => by
      have := hseq_B (off i); rwa [hidx_off i] at this
    refine ⟨x, y, hxy_B, fun j => ?_⟩
    have hyj : M.Indep {y j} :=
      indep_singleton_of_isBase_mem (hB j) (by rw [← hxy_B j]; exact mem_insert_of_mem _ (mem_singleton _))
    let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hxj1 : M.Indep {x j1} :=
      indep_singleton_of_isBase_mem (hB j1) (by rw [← hxy_B j1]; exact mem_insert _ _)
    rw [isBase_rank2_pair_iff hM hyj hxj1]
    by_cases hjm : j = mprev
    · have hj1m : j1 = m := by
        apply Fin.ext; dsimp only [j1]; rw [hjm]; dsimp only [mprev]
        have hm_lt := m.isLt
        rw [Nat.mod_add_mod, show m.val + k - 1 + 1 = m.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
      have hoff_m : off m = 0 := by
        dsimp only [off]; rw [show m.val + k - m.val = k by omega, Nat.mod_self]
      have hxm_eq : x j1 = xm := by rw [hj1m]; simp [x, hoff_m, seq]
      have hym_mem : M.closure {y j} ∈ C mprev := by
        have hmemB : y j ∈ B mprev := by
          rw [← hjm, ← hxy_B j]; exact mem_insert_of_mem _ (mem_singleton _)
        rw [huv mprev] at hmemB
        rcases hmemB with h | h
        · rw [h]; exact mem_insert _ _
        · rw [h]; exact mem_insert_of_mem _ (mem_singleton _)
      rw [hxm_eq]; intro heq; exact hxm_not (heq ▸ hym_mem)
    · have hoff_succ : off j1 = off j + 1 := by
        have hne_last : off j ≠ k - 1 := by
          intro hlast; apply hjm; rw [← hidx_off j]
          apply Fin.ext; dsimp only [idx, mprev]
          rw [hlast, show m.val + (k - 1) = m.val + k - 1 by omega]
        have hlt : off j + 1 < k := by have := hoff_lt j; omega
        have hmod : off j1 = (off j + 1) % k := by
          dsimp only [off, j1]
          have hmv := m.isLt; have hjv := j.isLt
          have h1 : ((j.val + 1) % k + k - m.val) % k = (j.val + 1 + k - m.val) % k := by
            by_cases hjk : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt hjk]
            · have he : j.val + 1 = k := by omega
              rw [he, Nat.mod_self, Nat.zero_add,
                show k + k - m.val = (k - m.val) + k by omega, Nat.add_mod_right]
          rw [h1, show j.val + 1 + k - m.val = (j.val + k - m.val) + 1 by omega, Nat.mod_add_mod]
        rw [hmod, Nat.mod_eq_of_lt hlt]
      simpa [x, y, hoff_succ] using hseq_adj (off j)

/-- Rank-2 ordinary cyclic band (`HasCyclicBand M 2 k` for all `k ≥ 2`). -/
theorem rank2_cyclic_band {M : Matroid α} (hM : M.eRank = 2) {k : ℕ} (hk : 2 ≤ k) :
    HasCyclicBand M 2 k := by
  apply hasCyclicBand_of_range hM
  intro B hB
  obtain ⟨x, y, hrow, hcol⟩ := rank2_cyclic_band_pairs hM hk B hB
  let f : Fin k → Fin 2 → α := fun i d => if d.val = 0 then y i else x i
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · rw [← hrow i]; ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨1, by simp [f]⟩
      · exact ⟨0, by simp [f]⟩
  · have heq : Set.range (fun d : Fin 2 =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) =
        {y j, x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩} := by
      ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨d, rfl⟩; fin_cases d
        · left; simp [f, Nat.mod_eq_of_lt j.isLt]
        · right; simp [f]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [f, Nat.mod_eq_of_lt j.isLt]⟩
        · exact ⟨1, by simp [f]⟩
    rw [heq]; exact hcol j

/-- Zero-swap insertion lemma for Rank 2: between any two elements `x, y` forming a basis `{x, y}`,
any rank-2 basis `B` can be ordered as `(a, b)` so that both `{x, b}` and `{a, y}` are bases! -/
lemma rank2_orient_between {M : Matroid α} (hM : M.eRank = 2) {x y : α} {B : Set α}
    (hxy : M.IsBase {x, y}) (hB : M.IsBase B) :
    ∃ a b, {a, b} = B ∧ M.IsBase {x, b} ∧ M.IsBase {a, y} := by
  obtain ⟨u, v, _, hBeq⟩ := isBase_rank2_exists hM hB
  have hx : M.Indep {x} := indep_singleton_of_isBase_mem hxy (by simp)
  have hy : M.Indep {y} := indep_singleton_of_isBase_mem hxy (by simp)
  have hu : M.Indep {u} := indep_singleton_of_isBase_mem hB (by rw [hBeq]; simp)
  have hv : M.Indep {v} := indep_singleton_of_isBase_mem hB (by rw [hBeq]; simp)
  have hcl_xy : M.closure {x} ≠ M.closure {y} := (isBase_rank2_pair_iff hM hx hy).mp hxy
  have hcl_uv : M.closure {u} ≠ M.closure {v} := (isBase_rank2_pair_iff hM hu hv).mp (hBeq ▸ hB)
  by_cases h1 : M.closure {x} ≠ M.closure {v} ∧ M.closure {u} ≠ M.closure {y}
  · exact ⟨u, v, hBeq.symm, (isBase_rank2_pair_iff hM hx hv).mpr h1.1,
      (isBase_rank2_pair_iff hM hu hy).mpr h1.2⟩
  · refine ⟨v, u, by rw [pair_comm, ← hBeq], ?_, ?_⟩
    · rw [isBase_rank2_pair_iff hM hx hu]
      intro hxu
      apply h1; constructor
      · intro hxv; exact hcl_uv (hxu.symm.trans hxv)
      · intro huy; exact hcl_xy (hxu.trans huy)
    · rw [isBase_rank2_pair_iff hM hv hy]
      intro hvy
      apply h1; constructor
      · intro hxv; exact hcl_xy (hxv.trans hvy)
      · intro huy; exact hcl_uv (huy.trans hvy.symm)

/-- Cyclic row-rotation invariance of `HasArbitraryPinnedCyclicBand`. -/
lemma hasArbitraryPinnedCyclicBand_rotate {M : Matroid α} {r k : ℕ} {p : α}
    (hk : 1 ≤ k) (off : ℕ) (P : Fin k → Prop)
    (hrot : HasArbitraryPinnedCyclicBand M r p k
      (fun i => P ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩)) :
    HasArbitraryPinnedCyclicBand M r p k P := by
  intro B hB hpin
  let sh : Fin k → Fin k := fun i => ⟨(i.val + off % k) % k, Nat.mod_lt _ hk⟩
  let unsh : Fin k → Fin k := fun i => ⟨(i.val + k - off % k) % k, Nat.mod_lt _ hk⟩
  have ho : off % k < k := Nat.mod_lt off hk
  have hsh_eq : ∀ i : Fin k, (i.val + off) % k = (sh i).val := fun i => by
    dsimp only [sh]; rw [Nat.add_mod_mod]
  have hsh_unsh : ∀ i : Fin k, sh (unsh i) = i := fun i => Fin.ext (by
    dsimp only [sh, unsh]
    rw [Nat.mod_add_mod]
    have hi := i.isLt
    rw [show i.val + k - off % k + off % k = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  have hBsh : ∀ i, M.IsBase (B (sh i)) := fun i => hB (sh i)
  have hPsh : ∀ i, P ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩ → p ∈ B (sh i) := fun i hi => by
    have : sh i = ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩ := Fin.ext (hsh_eq i).symm
    rw [this]; exact hpin _ hi
  obtain ⟨f, hfrow, hfpin, hfcol⟩ := hrot (fun i => B (sh i)) hBsh hPsh
  let g : Fin k → Fin r → α := fun i d => f (unsh i) d
  refine ⟨g, fun i => ?_, fun hr i hi => ?_, fun j => ?_⟩
  · have := hfrow (unsh i); rwa [hsh_unsh i] at this
  · apply hfpin hr (unsh i)
    have hfin : (⟨((unsh i).val + off) % k, Nat.mod_lt _ hk⟩ : Fin k) = i :=
      Fin.ext ((hsh_eq (unsh i)).trans (congrArg Fin.val (hsh_unsh i)))
    rwa [hfin]
  · have hdiag : Set.range (fun d : Fin r =>
        g ⟨(j.val + d.val) % k, Nat.mod_lt _ hk⟩ d) =
        Set.range (fun d : Fin r =>
          f ⟨((unsh j).val + d.val) % k, Nat.mod_lt _ hk⟩ d) := by
      congr 1; funext d; dsimp only [g]; congr 1; apply Fin.ext; dsimp only [unsh]
      rw [Nat.mod_add_mod]
      have hdiv := (Nat.div_add_mod (j.val + d.val) k).symm
      have h1 : ((j.val + d.val) % k + k - off % k) % k = (j.val + d.val + k - off % k) % k := by
        have hsub : j.val + d.val + k - off % k =
            k * ((j.val + d.val) / k) + ((j.val + d.val) % k + k - off % k) := by omega
        rw [hsub, Nat.mul_add_mod]
      rw [h1, show j.val + d.val + k - off % k = j.val + k - off % k + d.val by omega]
    rw [hdiag]; exact hfcol (unsh j)

/-- **Rank-2 Arbitrary-Subset Pinned Cyclic-Band Theorem:**
For ANY rank-2 matroid `M`, ANY `k ≥ 2`, ANY element `p`, and ANY (possibly non-contiguous!)
predicate `P : Fin k → Prop`, `HasArbitraryPinnedCyclicBand M 2 p k P` holds unconditionally! -/
theorem rank2_arbitrary_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 2)
    {k : ℕ} (hk : 2 ≤ k) (p : α) :
    ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M 2 p k P := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro P B hB hpin
    by_cases hAll : ∀ i : Fin 2, P i
    · obtain ⟨f, hrow, hpf, hcol⟩ := all_pinned_of_contract_cyclic_band hM (by decide) (by decide)
        (fun hp => rank1_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by decide))
        B hB (fun i _ => hpin i (hAll i))
      exact ⟨f, hrow, fun hr i _ => hpf hr i i.isLt, hcol⟩
    · by_cases hNone : ∀ i : Fin 2, ¬ P i
      · obtain ⟨f, hrow, hcol⟩ := rank2_cyclic_band hM le_rfl B hB
        exact ⟨f, hrow, fun _ i hi => absurd hi (hNone i), hcol⟩
      · -- Exactly one of {0, 1} satisfies P
        push Not at hAll hNone
        obtain ⟨i_p, hi_p⟩ := hNone
        obtain ⟨i_u, hi_u⟩ := hAll
        have hne : i_p ≠ i_u := fun h => hi_u (h ▸ hi_p)
        obtain ⟨u, v, huv, hBp⟩ := isBase_rank2_exists hM (hB i_p)
        have hp_mem : p ∈ B i_p := hpin i_p hi_p
        have hBp_pq : ∃ q, B i_p = {p, q} := by
          rw [hBp] at hp_mem ⊢
          rcases hp_mem with rfl | rfl
          · exact ⟨v, rfl⟩
          · exact ⟨u, pair_comm u p⟩
        obtain ⟨q, hq⟩ := hBp_pq
        obtain ⟨a, b, hBu, hpb, haq⟩ := rank2_orient_between hM (hq ▸ hB i_p) (hB i_u)
        let f : Fin 2 → Fin 2 → α := fun i d =>
          if i = i_p then (if d.val = 0 then p else q)
          else (if d.val = 0 then a else b)
        have hfrow : ∀ i, Set.range (f i) = B i := by
          intro i; by_cases hi : i = i_p
          · subst hi; rw [hq]; ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff, f, ite_true]
            constructor
            · rintro ⟨d, rfl⟩; fin_cases d <;> simp
            · rintro (rfl | rfl); exact ⟨0, by simp⟩; exact ⟨1, by simp⟩
          · have hiu : i = i_u := by
              fin_cases i <;> fin_cases i_p <;> fin_cases i_u <;> simp_all
            subst hiu; rw [← hBu]; ext z
            simp only [mem_range, mem_insert_iff, mem_singleton_iff, f, ite_eq_right hne.symm]
            constructor
            · rintro ⟨d, rfl⟩; fin_cases d <;> simp
            · rintro (rfl | rfl); exact ⟨0, by simp⟩; exact ⟨1, by simp⟩
        refine ⟨f, fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
          fun _ i hi => ?_, fun j => ?_⟩
        · have hip : i = i_p := by
            by_contra hc
            have : i = i_u := by fin_cases i <;> fin_cases i_p <;> fin_cases i_u <;> simp_all
            exact hi_u (this ▸ hi)
          simp [f, hip]
        · have hdiag : Set.range (fun d : Fin 2 =>
              f ⟨(j.val + d.val) % 2, Nat.mod_lt _ (by omega)⟩ d) =
              {f j 0, f ⟨(j.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ 1} := by
            ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨d, rfl⟩; fin_cases d
              · left; simp [Nat.mod_eq_of_lt j.isLt]
              · right; rfl
            · rintro (rfl | rfl)
              · exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
              · exact ⟨1, rfl⟩
          rw [hdiag]
          fin_cases j <;> fin_cases i_p <;> fin_cases i_u <;> simp_all [f]
  | succ k hk ih =>
    intro P
    by_cases hAll : ∀ i : Fin (k + 1), P i
    · intro B hB hpin
      obtain ⟨f, hrow, hpf, hcol⟩ := all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
        (fun hp => rank1_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
        B hB (fun i _ => hpin i (hAll i))
      exact ⟨f, hrow, fun hr i _ => hpf hr i i.isLt, hcol⟩
    · push Not at hAll
      obtain ⟨r_u, hr_u⟩ := hAll
      -- Cyclically rotate by `r_u + 1` so the unpinned row sits at index `k`!
      apply hasArbitraryPinnedCyclicBand_rotate (by omega) (r_u.val + 1) P
      intro B hB hpin
      let P' : Fin (k + 1) → Prop := fun i => P ⟨(i.val + (r_u.val + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hnotPk : ¬ P' ⟨k, by omega⟩ := by
        dsimp only [P']
        have hmod : (k + (r_u.val + 1)) % (k + 1) = r_u.val := by
          rw [show k + (r_u.val + 1) = r_u.val + (k + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r_u.isLt]
        have hfin : (⟨(k + (r_u.val + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = r_u :=
          Fin.ext hmod
        rwa [hfin]
      -- Apply IH to the first `k` rows
      let P_sub : Fin k → Prop := fun i => P' ⟨i.val, by omega⟩
      let B_sub : Fin k → Set α := fun i => B ⟨i.val, by omega⟩
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih P_sub B_sub (fun i => hB ⟨i.val, by omega⟩) (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      -- Seam diagonal `k - 1` is `{f (k-1) 0, f 0 1}`
      let ik1 : Fin k := ⟨k - 1, by omega⟩
      let i0 : Fin k := ⟨0, by omega⟩
      have hseam : M.IsBase {f ik1 0, f i0 1} := by
        have h := hfcol ik1
        have heq : Set.range (fun d : Fin 2 =>
            f ⟨(ik1.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) = {f ik1 0, f i0 1} := by
          ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d
            · left; congr 1; exact Fin.ext (by dsimp [ik1]; exact Nat.mod_eq_of_lt (by omega))
            · right; congr 1; exact Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
          · rintro (rfl | rfl)
            · exact ⟨0, by congr 1; exact Fin.ext (by dsimp [ik1]; exact Nat.mod_eq_of_lt (by omega))⟩
            · exact ⟨1, by congr 1; exact Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])⟩
        rwa [heq] at h
      obtain ⟨ak, bk, hBk, hxb, hay⟩ := rank2_orient_between hM hseam (hB ⟨k, by omega⟩)
      -- Insert `(ak, bk)` at row `k` with ZERO modifications to rows `0..k-1`!
      let f' : Fin (k + 1) → Fin 2 → α := fun i d =>
        if hi : i.val < k then f ⟨i.val, hi⟩ d
        else if d.val = 0 then ak else bk
      have hf'row : ∀ i, Set.range (f' i) = B i := by
        intro i; by_cases hi : i.val < k
        · have heq : Set.range (f' i) = Set.range (f ⟨i.val, hi⟩) := by
            congr 1; funext d; simp [f', hi]
          rw [heq, (hfrow ⟨i.val, hi⟩).2]
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hik, ← hBk]; ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff, f', lt_irrefl, dite_false]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d <;> simp
          · rintro (rfl | rfl); exact ⟨0, by simp⟩; exact ⟨1, by simp⟩
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun hr i hi => ?_, fun j => ?_⟩
      · have hilt : i.val < k := by
          by_contra hc
          have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          exact hnotPk (hik ▸ hi)
        dsimp only [f']; rw [dite_eq_left hilt]
        exact hfpin hr ⟨i.val, hilt⟩ hi
      · have hdiag_pair : Set.range (fun d : Fin 2 =>
            f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d) =
            {f' j 0, f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1} := by
          ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d
            · left; simp [Nat.mod_eq_of_lt j.isLt]
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
            · exact ⟨1, rfl⟩
        rw [hdiag_pair]
        by_cases hjlt : j.val < k - 1
        · have hm1 : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : f' j 0 = f ⟨j.val, by omega⟩ 0 := by dsimp only [f']; rw [dite_eq_left (by omega)]
          have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by
            have hfin : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val + 1, by omega⟩ :=
              Fin.ext hm1
            rw [hfin]; dsimp only [f']; rw [dite_eq_left (by omega)]
          rw [h1, h2]
          have h := hfcol ⟨j.val, by omega⟩
          have heq : Set.range (fun d : Fin 2 =>
              f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) =
              {f ⟨j.val, by omega⟩ 0, f ⟨j.val + 1, by omega⟩ 1} := by
            ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨d, rfl⟩; fin_cases d
              · left; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
              · right; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
            · rintro (rfl | rfl)
              · exact ⟨0, by congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))⟩
              · exact ⟨1, by congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))⟩
          rwa [heq] at h
        · by_cases hjeq : j.val = k - 1
          · have h1 : f' j 0 = f ik1 0 := by
              dsimp only [f']; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hjeq
            have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 = bk := by
              have hm : (j.val + 1) % (k + 1) = k := by rw [hjeq, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
              dsimp only [f']; simp [hm]
            rw [h1, h2]; exact hxb
          · have hjk : j.val = k := by omega
            have h1 : f' j 0 = ak := by dsimp only [f']; simp [hjk]
            have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 = f i0 1 := by
              have hm : (j.val + 1) % (k + 1) = 0 := by rw [hjk, Nat.mod_self]
              dsimp only [f']; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hm
            rw [h1, h2]; exact hay

/-- Rank-2 contiguous pinned cyclic band. -/
theorem rank2_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 2)
    {k : ℕ} (hk : 2 ≤ k) (p : α) (m : ℕ) :
    HasContiguousPinnedCyclicBand M 2 p k m :=
  rank2_arbitrary_pinned_cyclic_band hM hk p _

end Rank1And2

/-! ### Section 3: Universal Rank-3 Basis Insertion, Rank-3 Cyclic Band & Hall on 3 Lines -/

section Rank3Analytic

variable {α : Type*} {M : Matroid α}

/-- Pure Boolean 3×3 Hall lemma, checked by kernel reduction `rfl` on 512 Bool combinations (zero extra axioms!). -/
private def hall3Check : Bool :=
  [false, true].all fun p00 => [false, true].all fun p01 => [false, true].all fun p02 =>
  [false, true].all fun p10 => [false, true].all fun p11 => [false, true].all fun p12 =>
  [false, true].all fun p20 => [false, true].all fun p21 => [false, true].all fun p22 =>
    (p00 && p10 && p20) ||
    (p01 && p11 && p21) ||
    (p02 && p12 && p22) ||
    (!p00 && !p11 && !p22) ||
    (!p00 && !p21 && !p12) ||
    (!p10 && !p01 && !p22) ||
    (!p10 && !p21 && !p02) ||
    (!p20 && !p01 && !p12) ||
    (!p20 && !p11 && !p02) ||
    ((p00 && p01 && p02) ||
     ((p10 && p11 && p12) ||
      ((p20 && p21 && p22) ||
       (((p00 && p10 && p01 && p11) || ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) || ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) || ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22))))))))

private lemma hall3Check_eq_true : hall3Check = true := rfl

private lemma all_bool_apply {f : Bool → Bool} (h : [false, true].all f = true) (b : Bool) :
    f b = true := by
  cases b <;> simp_all

private lemma and3_decide_eq_false {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ (P ∧ Q ∧ R)) : (decide P && decide Q && decide R) = false := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

private lemma and3_not_decide_eq_false {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ (¬P ∧ ¬Q ∧ ¬R)) : (!decide P && !decide Q && !decide R) = false := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

private lemma hall3_bool (p00 p01 p02 p10 p11 p12 p20 p21 p22 : Bool)
    (h1 : (p00 && p10 && p20) = false)
    (h2 : (p01 && p11 && p21) = false)
    (h3 : (p02 && p12 && p22) = false)
    (hf1 : (!p00 && !p11 && !p22) = false)
    (hf2 : (!p00 && !p21 && !p12) = false)
    (hf3 : (!p10 && !p01 && !p22) = false)
    (hf4 : (!p10 && !p21 && !p02) = false)
    (hf5 : (!p20 && !p01 && !p12) = false)
    (hf6 : (!p20 && !p11 && !p02) = false) :
    ((p00 && p01 && p02) ||
     ((p10 && p11 && p12) ||
      ((p20 && p21 && p22) ||
       (((p00 && p10 && p01 && p11) || ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) || ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) || ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22)))))))) = true := by
  have h := all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply
    (all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply hall3Check_eq_true p00) p01) p02)
    p10) p11) p12) p20) p21) p22
  simp only [h1, h2, h3, hf1, hf2, hf3, hf4, hf5, hf6, Bool.false_or] at h
  exact h

private lemma hall_three_sets_prop {L1 L2 L3 : Set α} {b0 b1 b2 : α}
    (h1 : ¬ (b0 ∈ L1 ∧ b1 ∈ L1 ∧ b2 ∈ L1))
    (h2 : ¬ (b0 ∈ L2 ∧ b1 ∈ L2 ∧ b2 ∈ L2))
    (h3 : ¬ (b0 ∈ L3 ∧ b1 ∈ L3 ∧ b2 ∈ L3))
    (hf1 : ¬ (b0 ∉ L1 ∧ b1 ∉ L2 ∧ b2 ∉ L3))
    (hf2 : ¬ (b0 ∉ L1 ∧ b2 ∉ L2 ∧ b1 ∉ L3))
    (hf3 : ¬ (b1 ∉ L1 ∧ b0 ∉ L2 ∧ b2 ∉ L3))
    (hf4 : ¬ (b1 ∉ L1 ∧ b2 ∉ L2 ∧ b0 ∉ L3))
    (hf5 : ¬ (b2 ∉ L1 ∧ b0 ∉ L2 ∧ b1 ∉ L3))
    (hf6 : ¬ (b2 ∉ L1 ∧ b1 ∉ L2 ∧ b0 ∉ L3)) :
    (b0 ∈ L1 ∧ b0 ∈ L2 ∧ b0 ∈ L3) ∨
    (b1 ∈ L1 ∧ b1 ∈ L2 ∧ b1 ∈ L3) ∨
    (b2 ∈ L1 ∧ b2 ∈ L2 ∧ b2 ∈ L3) ∨
    ((b0 ∈ L1 ∧ b1 ∈ L1 ∧ b0 ∈ L2 ∧ b1 ∈ L2) ∨
     (b0 ∈ L1 ∧ b2 ∈ L1 ∧ b0 ∈ L2 ∧ b2 ∈ L2) ∨
     (b1 ∈ L1 ∧ b2 ∈ L1 ∧ b1 ∈ L2 ∧ b2 ∈ L2)) ∨
    ((b0 ∈ L1 ∧ b1 ∈ L1 ∧ b0 ∈ L3 ∧ b1 ∈ L3) ∨
     (b0 ∈ L1 ∧ b2 ∈ L1 ∧ b0 ∈ L3 ∧ b2 ∈ L3) ∨
     (b1 ∈ L1 ∧ b2 ∈ L1 ∧ b1 ∈ L3 ∧ b2 ∈ L3)) ∨
    ((b0 ∈ L2 ∧ b1 ∈ L2 ∧ b0 ∈ L3 ∧ b1 ∈ L3) ∨
     (b0 ∈ L2 ∧ b2 ∈ L2 ∧ b0 ∈ L3 ∧ b2 ∈ L3) ∨
     (b1 ∈ L2 ∧ b2 ∈ L2 ∧ b1 ∈ L3 ∧ b2 ∈ L3)) := by
  classical
  have hb := hall3_bool
    (decide (b0 ∈ L1)) (decide (b0 ∈ L2)) (decide (b0 ∈ L3))
    (decide (b1 ∈ L1)) (decide (b1 ∈ L2)) (decide (b1 ∈ L3))
    (decide (b2 ∈ L1)) (decide (b2 ∈ L2)) (decide (b2 ∈ L3))
    (and3_decide_eq_false h1) (and3_decide_eq_false h2) (and3_decide_eq_false h3)
    (and3_not_decide_eq_false hf1) (and3_not_decide_eq_false hf2) (and3_not_decide_eq_false hf3)
    (and3_not_decide_eq_false hf4) (and3_not_decide_eq_false hf5) (and3_not_decide_eq_false hf6)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hb
  exact hb

private lemma hall_three_lines {u1 v1 u2 v2 u3 v3 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase {b0, b1, b2})
    (hfail : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z})) :
    let L1 := M.closure {u1, v1}
    let L2 := M.closure {u2, v2}
    let L3 := M.closure {u3, v3}
    (b0 ∈ L1 ∧ b0 ∈ L2 ∧ b0 ∈ L3) ∨
    (b1 ∈ L1 ∧ b1 ∈ L2 ∧ b1 ∈ L3) ∨
    (b2 ∈ L1 ∧ b2 ∈ L2 ∧ b2 ∈ L3) ∨
    (L1 = L2 ∧ (L1 = M.closure {b0, b1} ∨ L1 = M.closure {b0, b2} ∨ L1 = M.closure {b1, b2})) ∨
    (L1 = L3 ∧ (L1 = M.closure {b0, b1} ∨ L1 = M.closure {b0, b2} ∨ L1 = M.closure {b1, b2})) ∨
    (L2 = L3 ∧ (L2 = M.closure {b0, b1} ∨ L2 = M.closure {b0, b2} ∨ L2 = M.closure {b1, b2})) := by
  intro L1 L2 L3
  have hb0E : b0 ∈ M.E := hB.subset_ground (by simp)
  have hb1E : b1 ∈ M.E := hB.subset_ground (by simp)
  have hb2E : b2 ∈ M.E := hB.subset_ground (by simp)
  have h01 : Indep2 M b0 b1 := isBase_rank3_indep2_12 hM hB
  have h02 : Indep2 M b0 b2 := isBase_rank3_indep2_13 hM hB
  have h12 : Indep2 M b1 b2 := isBase_rank3_indep2_23 hM hB
  have hperm : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      x ∈ M.E → y ∈ M.E → z ∈ M.E → ¬ (x ∉ L1 ∧ y ∉ L2 ∧ z ∉ L3) := by
    intro x y z hset hx hy hz ⟨hx1, hy2, hz3⟩
    exact hfail x y z hset
      ⟨(isBase_rank3_iff hM h1 hx).mpr hx1,
       (isBase_rank3_iff hM h2 hy).mpr hy2,
       (isBase_rank3_iff hM h3 hz).mpr hz3⟩
  have hhall := hall_three_sets_prop
    (not_all_mem_line hM h1 hB) (not_all_mem_line hM h2 hB) (not_all_mem_line hM h3 hB)
    (hperm b0 b1 b2 rfl hb0E hb1E hb2E)
    (hperm b0 b2 b1 (triple_swap23 b0 b1 b2).symm hb0E hb2E hb1E)
    (hperm b1 b0 b2 (triple_swap12 b0 b1 b2).symm hb1E hb0E hb2E)
    (hperm b1 b2 b0 (triple_rot1 b0 b1 b2).symm hb1E hb2E hb0E)
    (hperm b2 b0 b1 (triple_rot2 b0 b1 b2).symm hb2E hb0E hb1E)
    (hperm b2 b1 b0 (triple_swap13 b0 b1 b2).symm hb2E hb1E hb0E)
  rcases hhall with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; left
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩
  · right; right; right; right; left
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩
  · right; right; right; right; right
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩

private lemma no_hall_of_disjoint_triple {u1 v1 u2 v2 u3 v3 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase {b0, b1, b2})
    (hne12 : M.closure {u1, v1} ≠ M.closure {u2, v2})
    (hne13 : M.closure {u1, v1} ≠ M.closure {u3, v3})
    (hne23 : M.closure {u2, v2} ≠ M.closure {u3, v3})
    (htri : ∀ b, M.Indep {b} → b ∈ M.closure {u1, v1} → b ∈ M.closure {u2, v2} →
      b ∈ M.closure {u3, v3} → False)
    (hfail : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z})) :
    False := by
  have hall := hall_three_lines hM h1 h2 h3 hB hfail
  rcases hall with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
  · exact htri b0 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact htri b1 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact htri b2 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact hne12 heq
  · exact hne13 heq
  · exact hne23 heq

/-- **Hall's Marriage Theorem on 3 Lines (Direct Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective` Proof):**
Given three pairwise-distinct rank-2 lines `L₀ = cl{u₁,v₁}`, `L₁ = cl{u₂,v₂}`, `L₂ = cl{u₃,v₃}`
whose triple intersection contains no independent point (including all non-simple parallel classes!),
any rank-3 basis `B` can be ordered as `(x, y, z)` so that `{u₁, v₁, x}`, `{u₂, v₂, y}`, and
`{u₃, v₃, z}` are simultaneously bases of `M`. -/
theorem rank3_hall_three_lines_insertion {u1 v1 u2 v2 u3 v3 : α} {B : Set α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase B)
    (hne12 : M.closure {u1, v1} ≠ M.closure {u2, v2})
    (hne13 : M.closure {u1, v1} ≠ M.closure {u3, v3})
    (hne23 : M.closure {u2, v2} ≠ M.closure {u3, v3})
    (htri : ∀ b, M.Indep {b} → b ∈ M.closure {u1, v1} → b ∈ M.closure {u2, v2} →
      b ∈ M.closure {u3, v3} → False) :
    ∃ x y z, {x, y, z} = B ∧
      M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z} := by
  classical
  obtain ⟨b0, b1, b2, h01ne, h02ne, h12ne, hBeq⟩ := isBase_rank3_exists hM hB
  let Bfin : Finset α := {b0, b1, b2}
  have hBfin_coe : (Bfin : Set α) = B := by rw [hBeq]; simp [Bfin]
  have hBfin_card : Bfin.card = 3 := by
    simp [Bfin, h01ne, h02ne, h12ne]
  have hBfin_ind2 : ∀ a b, a ∈ Bfin → b ∈ Bfin → a ≠ b → Indep2 M a b := by
    intro a b ha hb hab
    refine ⟨hB.indep.subset ?_, hab⟩
    intro x hx; rcases hx with rfl | rfl
    · rw [← hBfin_coe]; exact ha
    · rw [← hBfin_coe]; exact hb
  let L : Fin 3 → Set α := fun j =>
    match j.val with
    | 0 => M.closure {u1, v1}
    | 1 => M.closure {u2, v2}
    | _ => M.closure {u3, v3}
  have hL_ind2 : ∀ j : Fin 3, ∃ u v, Indep2 M u v ∧ L j = M.closure {u, v} := fun j => by
    fin_cases j
    · exact ⟨u1, v1, h1, rfl⟩
    · exact ⟨u2, v2, h2, rfl⟩
    · exact ⟨u3, v3, h3, rfl⟩
  have hL_ne : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → L j₁ ≠ L j₂ := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [L, Ne.symm]
  let t : Fin 3 → Finset α := fun j => Bfin.filter (fun b => b ∉ L j)
  have hHall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    have hsc : s.card ≤ 3 := s.card_le_univ.trans (by simp)
    interval_cases hcard : s.card
    · simp
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.singleton_biUnion]
      by_contra hlt
      have hempty : t j = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall_in : ∀ b ∈ Bfin, b ∈ L j := by
        intro b hb
        by_contra hnot
        have hmem : b ∈ t j := Finset.mem_filter.mpr ⟨hb, hnot⟩
        rw [hempty] at hmem; exact Finset.notMem_empty b hmem
      obtain ⟨u, v, huv, hLj⟩ := hL_ind2 j
      exact not_all_mem_line hM huv (hBeq ▸ hB)
        ⟨hLj ▸ hall_in b0 (by simp [Bfin]),
         hLj ▸ hall_in b1 (by simp [Bfin]),
         hLj ▸ hall_in b2 (by simp [Bfin])⟩
    · obtain ⟨j₁, j₂, hjne, rfl⟩ := Finset.card_eq_two.mp hcard
      by_contra hlt
      have hU_sub : ({j₁, j₂} : Finset (Fin 3)).biUnion t ⊆ Bfin := by
        intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp hj).1
      set U := ({j₁, j₂} : Finset (Fin 3)).biUnion t
      have hdiff_card : 2 ≤ (Bfin \ U).card := by
        have := Finset.card_sdiff_add_card_eq_card hU_sub
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Bfin \ U).card)
      have haB : a ∈ Bfin := (Finset.mem_sdiff.mp ha).1
      have hbB : b ∈ Bfin := (Finset.mem_sdiff.mp hb).1
      have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
      have hbU : b ∉ U := (Finset.mem_sdiff.mp hb).2
      have hinL : ∀ x, x ∈ Bfin → x ∉ U → x ∈ L j₁ ∧ x ∈ L j₂ := by
        intro x hxB hxU
        constructor <;> by_contra hnot
        · exact hxU (Finset.mem_biUnion.mpr ⟨j₁, by simp, Finset.mem_filter.mpr ⟨hxB, hnot⟩⟩)
        · exact hxU (Finset.mem_biUnion.mpr ⟨j₂, by simp, Finset.mem_filter.mpr ⟨hxB, hnot⟩⟩)
      have ⟨ha1, ha2⟩ := hinL a haB haU
      have ⟨hb1, hb2⟩ := hinL b hbB hbU
      obtain ⟨u₁, v₁, huv₁, hL1⟩ := hL_ind2 j₁
      obtain ⟨u₂, v₂, huv₂, hL2⟩ := hL_ind2 j₂
      have hab2 : Indep2 M a b := hBfin_ind2 a b haB hbB hab
      have e1 := closure_pair_eq_of_mem hM huv₁ hab2 (hL1 ▸ ha1) (hL1 ▸ hb1)
      have e2 := closure_pair_eq_of_mem hM huv₂ hab2 (hL2 ▸ ha2) (hL2 ▸ hb2)
      exact hL_ne j₁ j₂ hjne (hL1.trans (e1.symm.trans (e2.trans hL2.symm)))
    · have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
      subst hs_univ
      by_contra hlt
      set U := (Finset.univ : Finset (Fin 3)).biUnion t
      have hU_sub : U ⊆ Bfin := by
        intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp hj).1
      have hdiff_ne : (Bfin \ U).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_eq_card hU_sub; omega)
      obtain ⟨b, hb⟩ := hdiff_ne
      have hbB : b ∈ Bfin := (Finset.mem_sdiff.mp hb).1
      have hbU : b ∉ U := (Finset.mem_sdiff.mp hb).2
      have hmemL : ∀ j : Fin 3, b ∈ L j := fun j => by
        by_contra hnot
        exact hbU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hbB, hnot⟩⟩)
      have hb_ind : M.Indep {b} := indep_singleton_of_isBase_mem hB (hBfin_coe ▸ hbB)
      exact htri b hb_ind (hmemL 0) (hmemL 1) (hmemL 2)
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hgB : ∀ j : Fin 3, g j ∈ Bfin := fun j => (Finset.mem_filter.mp (hgmem j)).1
  have hgL : ∀ j : Fin 3, g j ∉ L j := fun j => (Finset.mem_filter.mp (hgmem j)).2
  have himg_eq : Finset.univ.image g = Bfin := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hgB j
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin, hBfin_card]
  have hset_eq : ({g 0, g 1, g 2} : Set α) = B := by
    rw [← hBfin_coe, ← himg_eq]
    ext a; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  refine ⟨g 0, g 1, g 2, hset_eq, ?_, ?_, ?_⟩
  · exact (isBase_rank3_iff hM h1 (hB.subset_ground (hBfin_coe ▸ hgB 0))).mpr (hgL 0)
  · exact (isBase_rank3_iff hM h2 (hB.subset_ground (hBfin_coe ▸ hgB 1))).mpr (hgL 1)
  · exact (isBase_rank3_iff hM h3 (hB.subset_ground (hBfin_coe ▸ hgB 2))).mpr (hgL 2)

private lemma rank3_bridge_step3 {p1 y1 x3 z1 y3 p2 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase {b0, b1, b2})
    (_hy1z1 : Indep2 M y1 z1) (_hx3y3 : Indep2 M x3 y3)
    (hp1z1 : Indep2 M p1 z1) (hx3p2 : Indep2 M x3 p2) (hz1x3 : Indep2 M z1 x3)
    (h0_1 : b0 ∈ M.closure {p1, y1}) (h0_2 : b0 ∈ M.closure {z1, x3}) (h0_3 : b0 ∈ M.closure {y3, p2})
    (h1_1 : b1 ∈ M.closure {p1, z1}) (h1_2 : b1 ∈ M.closure {y1, x3}) (h1_3 : b1 ∈ M.closure {y3, p2})
    (h2_1 : b2 ∈ M.closure {p1, y1}) (h2_2 : b2 ∈ M.closure {z1, y3}) (h2_3 : b2 ∈ M.closure {x3, p2})
    (hfail3 : Indep2 M y1 y3 → ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, y3, y} ∧ M.IsBase {x3, p2, z})) :
    False := by
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have h01 : Indep2 M b0 b1 := isBase_rank3_indep2_12 hM hB
  have h02 : Indep2 M b0 b2 := isBase_rank3_indep2_13 hM hB
  have h12 : Indep2 M b1 b2 := isBase_rank3_indep2_23 hM hB
  have hb0_ind : M.Indep {b0} := h01.indep_left
  have hb1_ind : M.Indep {b1} := h01.indep_right
  have hb2_ind : M.Indep {b2} := h02.indep_right
  have hside01 : M.closure {y3, p2} = M.closure {b0, b1} :=
    (closure_pair_eq_of_mem hM hy3p2 h01 h0_3 h1_3).symm
  have hside02 : M.closure {p1, y1} = M.closure {b0, b2} :=
    (closure_pair_eq_of_mem hM hp1y1 h02 h0_1 h2_1).symm
  have hx3_not02 : x3 ∉ M.closure {b0, b2} := hside02 ▸ isBase_rank3_notMem_closure hM hC1
  have hz1_not01 : z1 ∉ M.closure {b0, b1} :=
    hside01 ▸ isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  have hb2_not01 : b2 ∉ M.closure {b0, b1} := isBase_rank3_notMem_closure hM hB
  have hb1_not02 : b1 ∉ M.closure {b0, b2} :=
    isBase_rank3_notMem_closure hM (triple_swap23 b0 b1 b2 ▸ hB)
  have hb0_not12 : b0 ∉ M.closure {b1, b2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 b0 b1 b2 ▸ hB)
  have hside_ne : M.closure {b0, b1} ≠ M.closure {b0, b2} := fun heq =>
    hb2_not01 (heq ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_right)
  rcases par_or_indep2 hp1y1.indep_right hy3p2.indep_left with hpar13 | hy1y3
  · have hy1_02 : y1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
    have hy1_01 : y1 ∈ M.closure {b0, b1} := hside01 ▸
      M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)) hpar13.2.2
    have hy1_b0 : Par M y1 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
      hp1y1.indep_right hb0_ind hy1_01 hy1_02
      (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
    have hb0x3 : Indep2 M b0 x3 := hy1_b0.indep2_left hy1x3
    have hcl_eq : M.closure {b0, b1} = M.closure {b0, x3} :=
      closure_pair_eq_of_mem hM hb0x3 h01 (M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_left)
        (hy1_b0.closure_pair_eq_left ▸ h1_2)
    have hx3_01 : x3 ∈ M.closure {b0, b1} :=
      hcl_eq ▸ M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_right
    have hp2_01 : p2 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
    exact hb2_not01 ((closure_pair_eq_of_mem hM h01 hx3p2 hx3_01 hp2_01) ▸ h2_3)
  · have hall3 := hall_three_lines hM hp1z1 hy1y3 hx3p2 hB (hfail3 hy1y3)
    have hb0_not_S1 : b0 ∉ M.closure {p1, z1} := fun hb0 =>
      hz1_not01 ((closure_pair_eq_of_mem hM hp1z1 h01 hb0 h1_1) ▸
        M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
    have hb0_not_S3 : b0 ∉ M.closure {x3, p2} := fun hb0 =>
      hx3_not02 ((closure_pair_eq_of_mem hM hx3p2 h02 hb0 h2_3) ▸
        M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left)
    have hS1_ne_S3 : M.closure {p1, z1} ≠ M.closure {x3, p2} := by
      intro heq
      have hS3_12 : M.closure {x3, p2} = M.closure {b1, b2} :=
        (closure_pair_eq_of_mem hM hx3p2 h12 (heq ▸ h1_1) h2_3).symm
      have hz1_12 : z1 ∈ M.closure {b1, b2} :=
        (heq.trans hS3_12) ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right
      have hx3_12 : x3 ∈ M.closure {b1, b2} :=
        hS3_12 ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hz1x3 hz1_12 hx3_12) ▸ h0_2)
    rcases hall3 with ⟨hb0, _, _⟩ | ⟨_, hb1_2, hb1_3⟩ | ⟨hb2_1, hb2_2, _⟩
      | ⟨h12_eq, h12_side⟩ | ⟨h13_eq, _⟩ | ⟨h23_eq, h23_side⟩
    · exact hb0_not_S1 hb0
    · have hp2_01 : p2 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
      have hS3_ne_01 : M.closure {x3, p2} ≠ M.closure {b0, b1} := fun heq => hb2_not01 (heq ▸ h2_3)
      have hb1_p2 : Par M b1 p2 := par_of_mem_inter_ne hM hx3p2 h01 hS3_ne_01
        hb1_ind hy3p2.indep_right hb1_3 (M.mem_closure_of_mem' (by simp) h01.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right) hp2_01
      have hp2_S2 : p2 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb1_2) hb1_p2.symm.2.2
      have hS2_01 : M.closure {y1, y3} = M.closure {b0, b1} :=
        (closure_pair_eq_of_mem hM hy1y3 hy3p2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right) hp2_S2).symm.trans hside01
      have hy1_01 : y1 ∈ M.closure {b0, b1} := hS2_01 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      have hy1_02 : y1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
      have hy1_b0 : Par M y1 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
        hp1y1.indep_right hb0_ind hy1_01 hy1_02
        (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
        (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
      have hb0x3 : Indep2 M b0 x3 := hy1_b0.indep2_left hy1x3
      have hcl_eq : M.closure {b0, b1} = M.closure {b0, x3} :=
        closure_pair_eq_of_mem hM hb0x3 h01 (M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_left)
          (hy1_b0.closure_pair_eq_left ▸ h1_2)
      have hx3_01 : x3 ∈ M.closure {b0, b1} :=
        hcl_eq ▸ M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_right
      exact hb2_not01 ((closure_pair_eq_of_mem hM h01 hx3p2 hx3_01 hp2_01) ▸ h2_3)
    · have hp1_02 : p1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left
      have hS1_ne_02 : M.closure {p1, z1} ≠ M.closure {b0, b2} := fun heq => hb1_not02 (heq ▸ h1_1)
      have hb2_p1 : Par M b2 p1 := par_of_mem_inter_ne hM hp1z1 h02 hS1_ne_02
        hb2_ind hp1y1.indep_left hb2_1 (M.mem_closure_of_mem' (by simp) h02.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hp1_02
      have hp1_S2 : p1 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb2_2) hb2_p1.symm.2.2
      have hS2_02 : M.closure {y1, y3} = M.closure {b0, b2} :=
        (closure_pair_eq_of_mem hM hy1y3 hp1y1 hp1_S2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left)).symm.trans hside02
      have hy3_02 : y3 ∈ M.closure {b0, b2} := hS2_02 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
      have hy3_01 : y3 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left
      have hy3_b0 : Par M y3 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
        hy3p2.indep_left hb0_ind hy3_01 hy3_02
        (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
        (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
      have hz1b0 : Indep2 M z1 b0 := hy3_b0.indep2_right hz1y3
      have hcl_eq : M.closure {b0, b2} = M.closure {z1, b0} :=
        closure_pair_eq_of_mem hM hz1b0 h02 (M.mem_closure_of_mem' (by simp) hz1b0.mem_ground_right)
          (hy3_b0.closure_pair_eq_right ▸ h2_2)
      have hz1_02 : z1 ∈ M.closure {b0, b2} :=
        hcl_eq ▸ M.mem_closure_of_mem' (by simp) hz1b0.mem_ground_left
      exact hb1_not02 ((closure_pair_eq_of_mem hM h02 hp1z1 hp1_02 hz1_02) ▸ h1_1)
    · have hS1_12 : M.closure {p1, z1} = M.closure {b1, b2} := by
        rcases h12_side with h | h | h
        · exact absurd (h ▸ M.mem_closure_of_mem' (by simp) h01.mem_ground_left) hb0_not_S1
        · exact absurd (h ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_left) hb0_not_S1
        · exact h
      have hS2_12 : M.closure {y1, y3} = M.closure {b1, b2} := h12_eq.symm.trans hS1_12
      have hp1_12 : p1 ∈ M.closure {b1, b2} := hS1_12 ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left
      have hy1_12 : y1 ∈ M.closure {b1, b2} := hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hp1y1 hp1_12 hy1_12) ▸ h0_1)
    · exact hS1_ne_S3 h13_eq
    · have hS3_12 : M.closure {x3, p2} = M.closure {b1, b2} := by
        rcases h23_side with h | h | h
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h01.mem_ground_left) hb0_not_S3
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_left) hb0_not_S3
        · exact h23_eq.symm.trans h
      have hS2_12 : M.closure {y1, y3} = M.closure {b1, b2} := h23_eq.trans hS3_12
      have hp2_12 : p2 ∈ M.closure {b1, b2} := hS3_12 ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right
      have hy3_12 : y3 ∈ M.closure {b1, b2} := hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hy3p2 hy3_12 hp2_12) ▸ h0_3)

private lemma rank3_bridge_nondeg {p1 y1 x3 z1 y3 p2 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase {b0, b1, b2})
    (hy1z1 : Indep2 M y1 z1) (hx3y3 : Indep2 M x3 y3)
    (hp1z1 : Indep2 M p1 z1) (hx3p2 : Indep2 M x3 p2) (hz1x3 : Indep2 M z1 x3)
    (hfail0 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, y1, x} ∧ M.IsBase {z1, x3, y} ∧ M.IsBase {y3, p2, z}))
    (hfail1 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, x3, y} ∧ M.IsBase {y3, p2, z}))
    (hfail2 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, y1, x} ∧ M.IsBase {z1, y3, y} ∧ M.IsBase {x3, p2, z}))
    (hfail3 : Indep2 M y1 y3 → ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, y3, y} ∧ M.IsBase {x3, p2, z})) :
    False := by
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have hx3_not_p1y1 : x3 ∉ M.closure {p1, y1} := isBase_rank3_notMem_closure hM hC1
  have hp1_not_y1x3 : p1 ∉ M.closure {y1, x3} :=
    isBase_rank3_notMem_closure hM (triple_rot1 p1 y1 x3 ▸ hC1)
  have hz1_not_y3p2 : z1 ∉ M.closure {y3, p2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  have hp2_not_z1y3 : p2 ∉ M.closure {z1, y3} := isBase_rank3_notMem_closure hM hC2
  have hall0 := hall_three_lines hM hp1y1 hz1x3 hy3p2 hB hfail0
  have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
    hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
  have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
    hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
  have hQ1_ne_Q2 : M.closure {p1, z1} ≠ M.closure {y1, x3} := fun heq =>
    hp1_not_y1x3 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left)
  have hQ1_ne_Q3 : M.closure {p1, z1} ≠ M.closure {y3, p2} := fun heq =>
    hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
  have hR1_ne_R3 : M.closure {p1, y1} ≠ M.closure {x3, p2} := fun heq =>
    hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left)
  have hR2_ne_R3 : M.closure {z1, y3} ≠ M.closure {x3, p2} := fun heq =>
    hp2_not_z1y3 (heq ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right)
  have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := by
    intro heq
    have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := fun h =>
      hx3_not_p1y1 ((h.trans heq.symm) ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right)
    exact no_hall_of_disjoint_triple hM hp1z1 hy1x3 hy3p2 hB hQ1_ne_Q2 hQ1_ne_Q3 hQ2_ne_Q3
      (fun b hb h1 h2 h3 => by
        have hby1 : Par M b y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
          (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
          hb hp1y1.indep_right (heq ▸ h3) h2
          (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
        have hy1_Q1 : y1 ∈ M.closure {p1, z1} :=
          M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h1) hby1.symm.2.2
        have hQ1_L1 : M.closure {p1, z1} = M.closure {p1, y1} :=
          (closure_pair_eq_of_mem hM hp1z1 hp1y1
            (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hy1_Q1).symm
        exact hQ1_ne_Q3 (hQ1_L1.trans heq))
      hfail1
  have hCh0_triple : ∃ u0 u1 u2, {u0, u1, u2} = ({b0, b1, b2} : Set α) ∧
      u0 ∈ M.closure {p1, y1} ∧ u0 ∈ M.closure {z1, x3} ∧ u0 ∈ M.closure {y3, p2} := by
    rcases hall0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨b0, b1, b2, rfl, h1, h2, h3⟩
    · exact ⟨b1, b0, b2, (triple_swap12 b0 b1 b2).symm, h1, h2, h3⟩
    · exact ⟨b2, b0, b1, (triple_rot2 b0 b1 b2).symm, h1, h2, h3⟩
    · exact absurd h hL1_ne_L2
    · exact absurd h hL1_ne_L3
    · exact absurd h hL2_ne_L3
  obtain ⟨u0, u1, u2, hu_eq, hu0_1, hu0_2, hu0_3⟩ := hCh0_triple
  have hBu : M.IsBase {u0, u1, u2} := hu_eq.symm ▸ hB
  have hu0_ind : M.Indep {u0} := indep_singleton_of_isBase_mem hBu (by simp)
  have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := by
    intro heq
    have hu0_y1 : Par M u0 y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
      (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
      hu0_ind hp1y1.indep_right hu0_1 (heq ▸ hu0_3)
      (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
    have hy1_z1x3 : y1 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y1.symm.2.2
    have hcl_eq : M.closure {y1, x3} = M.closure {z1, x3} :=
      closure_pair_eq_of_mem hM hz1x3 hy1x3 hy1_z1x3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    exact hL2_ne_L3 (hcl_eq.symm.trans heq)
  have hCh1_not_u0 : ¬ (u0 ∈ M.closure {p1, z1} ∧ u0 ∈ M.closure {y1, x3} ∧ u0 ∈ M.closure {y3, p2}) := by
    rintro ⟨h1, h2, _⟩
    have hu0_y1 : Par M u0 y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
      (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
      hu0_ind hp1y1.indep_right hu0_1 h2
      (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
    have hy1_p1z1 : y1 ∈ M.closure {p1, z1} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h1) hu0_y1.symm.2.2
    have hz1_p1y1 : z1 ∈ M.closure {p1, y1} :=
      (closure_pair_eq_of_mem hM hp1z1 hp1y1
        (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hy1_p1z1) ▸
      M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right
    have hy1_z1x3 : y1 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y1.symm.2.2
    have e1 := closure_pair_eq_of_mem hM hp1y1 hy1z1 (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right) hz1_p1y1
    have e2 := closure_pair_eq_of_mem hM hz1x3 hy1z1 hy1_z1x3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    exact hL1_ne_L2 (e1.symm.trans e2)
  have hR1_ne_R2 : M.closure {p1, y1} ≠ M.closure {z1, y3} := by
    intro heq
    have hu0_y3 : Par M u0 y3 := par_of_mem_inter_ne hM hz1y3 hy3p2
      (fun h => hz1_not_y3p2 (h ▸ M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_left))
      hu0_ind hy3p2.indep_left (heq ▸ hu0_1) hu0_3
      (M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have hy3_z1x3 : y3 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y3.symm.2.2
    have hcl_eq := closure_pair_eq_of_mem hM hz1x3 hz1y3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left) hy3_z1x3
    exact hL1_ne_L2 (heq.trans hcl_eq)
  have hCh2_not_u0 : ¬ (u0 ∈ M.closure {p1, y1} ∧ u0 ∈ M.closure {z1, y3} ∧ u0 ∈ M.closure {x3, p2}) := by
    rintro ⟨_, h2, h3⟩
    have hu0_y3 : Par M u0 y3 := par_of_mem_inter_ne hM hz1y3 hy3p2
      (fun h => hz1_not_y3p2 (h ▸ M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_left))
      hu0_ind hy3p2.indep_left h2 hu0_3
      (M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have hy3_x3p2 : y3 ∈ M.closure {x3, p2} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h3) hu0_y3.symm.2.2
    have hx3_y3p2 : x3 ∈ M.closure {y3, p2} :=
      (closure_pair_eq_of_mem hM hx3p2 hy3p2 hy3_x3p2
        (M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right)) ▸
      M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left
    have hy3_z1x3 : y3 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y3.symm.2.2
    have e1 := closure_pair_eq_of_mem hM hy3p2 hx3y3 hx3_y3p2 (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have e2 := closure_pair_eq_of_mem hM hz1x3 hx3y3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right) hy3_z1x3
    exact hL2_ne_L3 (e2.symm.trans e1)
  have hall1u := hall_three_lines hM hp1z1 hy1x3 hy3p2 hBu (fun x y z hs => hfail1 x y z (hs.trans hu_eq))
  have hall2u := hall_three_lines hM hp1y1 hz1y3 hx3p2 hBu (fun x y z hs => hfail2 x y z (hs.trans hu_eq))
  have hCh1_u12 : (u1 ∈ M.closure {p1, z1} ∧ u1 ∈ M.closure {y1, x3} ∧ u1 ∈ M.closure {y3, p2}) ∨
      (u2 ∈ M.closure {p1, z1} ∧ u2 ∈ M.closure {y1, x3} ∧ u2 ∈ M.closure {y3, p2}) := by
    rcases hall1u with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hCh1_not_u0
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hQ1_ne_Q2
    · exact absurd h hQ1_ne_Q3
    · exact absurd h hQ2_ne_Q3
  have hCh2_u12 : (u1 ∈ M.closure {p1, y1} ∧ u1 ∈ M.closure {z1, y3} ∧ u1 ∈ M.closure {x3, p2}) ∨
      (u2 ∈ M.closure {p1, y1} ∧ u2 ∈ M.closure {z1, y3} ∧ u2 ∈ M.closure {x3, p2}) := by
    rcases hall2u with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hCh2_not_u0
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hR1_ne_R2
    · exact absurd h hR1_ne_R3
    · exact absurd h hR2_ne_R3
  have hnot_same : ∀ v, Indep2 M u0 v → v ∈ M.closure {p1, y1} → v ∈ M.closure {y3, p2} → False := by
    intro v huv hv1 hv3
    exact hL1_ne_L3 ((closure_pair_eq_of_mem hM hp1y1 huv hu0_1 hv1).symm.trans
      (closure_pair_eq_of_mem hM hy3p2 huv hu0_3 hv3))
  rcases hCh1_u12 with ⟨h11, h12, h13⟩ | ⟨h11, h12, h13⟩
  · rcases hCh2_u12 with ⟨h21, _, _⟩ | ⟨h21, h22, h23⟩
    · exact hnot_same u1 (isBase_rank3_indep2_12 hM hBu) h21 h13
    · exact rank3_bridge_step3 hM hC1 hC2 hBu hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23 (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq))
  · rcases hCh2_u12 with ⟨h21, h22, h23⟩ | ⟨h21, _, _⟩
    · have hBu' : M.IsBase {u0, u2, u1} := triple_swap23 u0 u1 u2 ▸ hBu
      have hu_eq' : ({u0, u2, u1} : Set α) = {b0, b1, b2} := (triple_swap23 u0 u1 u2).symm.trans hu_eq
      exact rank3_bridge_step3 hM hC1 hC2 hBu' hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23 (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq'))
    · exact hnot_same u2 (isBase_rank3_indep2_13 hM hBu) h21 h13

/-- **Universal Rank-3 Basis-Insertion Lemma (100% Analytic, Zero SAT):** -/
theorem rank3_basis_insertion {p1 y1 x3 z1 y3 p2 : α} {B : Set α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase B)
    (hy1z1 : Indep2 M y1 z1) (hx3y3 : Indep2 M x3 y3) :
    ∃ y1' z1' x3' y3' x2 y2 z2,
      ((y1' = y1 ∧ z1' = z1) ∨ (y1' = z1 ∧ z1' = y1)) ∧
      ((x3' = x3 ∧ y3' = y3) ∨ (x3' = y3 ∧ y3' = x3)) ∧
      {x2, y2, z2} = B ∧
      M.IsBase {p1, y1', x2} ∧ M.IsBase {z1', y2, x3'} ∧ M.IsBase {z2, y3', p2} := by
  obtain ⟨b0, b1, b2, _, _, _, hBeq⟩ := isBase_rank3_exists hM hB
  subst hBeq
  by_contra hnone
  have hfail_choice : ∀ y1' z1' x3' y3',
      ((y1' = y1 ∧ z1' = z1) ∨ (y1' = z1 ∧ z1' = y1)) →
      ((x3' = x3 ∧ y3' = y3) ∨ (x3' = y3 ∧ y3' = x3)) →
      ∀ x2 y2 z2, {x2, y2, z2} = ({b0, b1, b2} : Set α) →
        ¬ (M.IsBase {p1, y1', x2} ∧ M.IsBase {z1', x3', y2} ∧ M.IsBase {y3', p2, z2}) := by
    intro y1' z1' x3' y3' h1 h2 x2 y2 z2 hs ⟨ha, hb, hc⟩
    exact hnone ⟨y1', z1', x3', y3', x2, y2, z2, h1, h2, hs, ha,
      triple_swap23 z1' x3' y2 ▸ hb, triple_rot2 y3' p2 z2 ▸ hc⟩
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hp1x3 : Indep2 M p1 x3 := isBase_rank3_indep2_13 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hz1p2 : Indep2 M z1 p2 := isBase_rank3_indep2_13 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have hx3_not_p1y1 : x3 ∉ M.closure {p1, y1} := isBase_rank3_notMem_closure hM hC1
  have hp1_not_y1x3 : p1 ∉ M.closure {y1, x3} :=
    isBase_rank3_notMem_closure hM (triple_rot1 p1 y1 x3 ▸ hC1)
  have hz1_not_y3p2 : z1 ∉ M.closure {y3, p2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  rcases par_or_indep2 hp1y1.indep_left hz1y3.indep_left with hpar_p1z1 | hp1z1
  · have hz1x3 : Indep2 M z1 x3 := hpar_p1z1.indep2_left hp1x3
    have hcl_z1x3 : M.closure {z1, x3} = M.closure {p1, x3} := hpar_p1z1.symm.closure_pair_eq_left
    have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
      hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (heq ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left))
        hpar_p1z1.symm.2.2)
    have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    exact no_hall_of_disjoint_triple hM hp1y1 hz1x3 hy3p2 hB hL1_ne_L2 hL1_ne_L3 hL2_ne_L3
      (fun b hb h1 h2 h3 => by
        have hbp1 : Par M b p1 := par_of_mem_inter_ne hM hp1y1 hz1x3 hL1_ne_L2 hb hp1y1.indep_left
          h1 h2 (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left)
          (hcl_z1x3 ▸ M.mem_closure_of_mem' (by simp) hp1x3.mem_ground_left)
        exact hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h3) (hpar_p1z1.symm.trans hbp1.symm).2.2))
      (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  rcases par_or_indep2 hp1x3.indep_right hy3p2.indep_right with hpar_x3p2 | hx3p2
  · have hz1x3 : Indep2 M z1 x3 := hpar_x3p2.symm.indep2_right hz1p2
    have hcl_z1x3 : M.closure {z1, x3} = M.closure {z1, p2} := hpar_x3p2.closure_pair_eq_right
    have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
      hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := fun heq =>
      hx3_not_p1y1 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (heq.symm ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right))
        hpar_x3p2.2.2)
    exact no_hall_of_disjoint_triple hM hp1y1 hz1x3 hy3p2 hB hL1_ne_L2 hL1_ne_L3 hL2_ne_L3
      (fun b hb h1 h2 h3 => by
        have hbp2 : Par M b p2 := par_of_mem_inter_ne hM hz1x3 hy3p2 hL2_ne_L3 hb hy3p2.indep_right
          h2 h3 (hcl_z1x3 ▸ M.mem_closure_of_mem' (by simp) hz1p2.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right)
        exact hx3_not_p1y1 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h1) (hpar_x3p2.trans hbp2.symm).2.2))
      (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  rcases par_or_indep2 hz1y3.indep_left hp1x3.indep_right with hpar_z1x3 | hz1x3
  · have hcl_p1z1 : M.closure {p1, z1} = M.closure {p1, x3} := hpar_z1x3.closure_pair_eq_right
    have hQ1_ne_Q2 : M.closure {p1, z1} ≠ M.closure {y1, x3} := fun heq =>
      hp1_not_y1x3 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left)
    have hQ1_ne_Q3 : M.closure {p1, z1} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
    have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (heq ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
        hpar_z1x3.2.2)
    exact no_hall_of_disjoint_triple hM hp1z1 hy1x3 hy3p2 hB hQ1_ne_Q2 hQ1_ne_Q3 hQ2_ne_Q3
      (fun b hb h1 h2 h3 => by
        have hbx3 : Par M b x3 := par_of_mem_inter_ne hM hp1z1 hy1x3 hQ1_ne_Q2 hb hy1x3.indep_right
          h1 h2 (hcl_p1z1 ▸ M.mem_closure_of_mem' (by simp) hp1x3.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right)
        exact hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h3) (hpar_z1x3.trans hbx3.symm).2.2))
      (hfail_choice z1 y1 x3 y3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  exact rank3_bridge_nondeg hM hC1 hC2 hB hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
    (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    (hfail_choice z1 y1 x3 y3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    (hfail_choice y1 z1 y3 x3 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
    (fun _ => hfail_choice z1 y1 y3 x3 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))

/-- Elementary symmetric single-element basis exchange for rank-3 matroids. -/
theorem rank3_symm_exchange (hM : M.eRank = 3) {B1 B2 : Set α}
    (hB1 : M.IsBase B1) (hB2 : M.IsBase B2) :
    ∃ x1 y1 z1 x2 y2 z2,
      {x1, y1, z1} = B1 ∧ {x2, y2, z2} = B2 ∧
      M.IsBase {z1, y2, x1} ∧ M.IsBase {z2, y1, x2} := by
  obtain ⟨a, b, c, _, _, _, hB1eq⟩ := isBase_rank3_exists hM hB1
  obtain ⟨d, e, f, _, _, _, hB2eq⟩ := isBase_rank3_exists hM hB2
  subst hB1eq hB2eq
  have hb_ind : M.Indep {b} := indep_singleton_of_isBase_mem hB1 (by simp)
  have hd_ind : M.Indep {d} := indep_singleton_of_isBase_mem hB2 (by simp)
  have he_ind : M.Indep {e} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hf_ind : M.Indep {f} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hB1_bac : M.IsBase {b, a, c} := triple_swap12 a b c ▸ hB1
  rcases par_or_indep2 hb_ind hd_ind with hpar | hbd
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 d a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b e f ▸ hpar.symm.isBase_rank3_left hM hB2
  rcases par_or_indep2 hb_ind he_ind with hpar | hbe
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot2 e a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d f ▸ hpar.symm.isBase_rank3_left hM (triple_swap12 d e f ▸ hB2)
  rcases par_or_indep2 hb_ind hf_ind with hpar | hbf
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 f a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d e ▸ hpar.symm.isBase_rank3_left hM (triple_rot2 d e f ▸ hB2)
  have hac2 : Indep2 M a c := isBase_rank3_indep2_13 hM hB1
  have hde2 : Indep2 M d e := isBase_rank3_indep2_12 hM hB2
  have hdf2 : Indep2 M d f := isBase_rank3_indep2_13 hM hB2
  have hef2 : Indep2 M e f := isBase_rank3_indep2_23 hM hB2
  have hbE : b ∈ M.E := hB1.subset_ground (by simp)
  have hdE : d ∈ M.E := hB2.subset_ground (by simp)
  have heE : e ∈ M.E := hB2.subset_ground (by simp)
  have hfE : f ∈ M.E := hB2.subset_ground (by simp)
  by_cases hd_ok : d ∉ M.closure {a, c} ∧ b ∉ M.closure {e, f}
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c d ▸ (isBase_rank3_iff hM hac2 hdE).mpr hd_ok.1
    · exact triple_rot1 e f b ▸ (isBase_rank3_iff hM hef2 hbE).mpr hd_ok.2
  by_cases he_ok : e ∉ M.closure {a, c} ∧ b ∉ M.closure {d, f}
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot1 a c e ▸ (isBase_rank3_iff hM hac2 heE).mpr he_ok.1
    · exact triple_rot1 d f b ▸ (isBase_rank3_iff hM hdf2 hbE).mpr he_ok.2
  by_cases hf_ok : f ∉ M.closure {a, c} ∧ b ∉ M.closure {d, e}
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c f ▸ (isBase_rank3_iff hM hac2 hfE).mpr hf_ok.1
    · exact triple_rot1 d e b ▸ (isBase_rank3_iff hM hde2 hbE).mpr hf_ok.2
  exfalso
  have hnot_ef_df : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, f}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, f} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hdf2 hne hb_ind hf_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind hf_ind).mp hbf hpar.2.2
  have hnot_ef_de : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hde2 hne hb_ind he_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind he_ind).mp hbe hpar.2.2
  have hnot_df_de : ¬ (b ∈ M.closure {d, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {d, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_swap23 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    have hpar := par_of_mem_inter_ne hM hdf2 hde2 hne hb_ind hd_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    exact (indep2_iff_notMem_closure hb_ind hd_ind).mp hbd hpar.2.2
  have hnot_all_ac := not_all_mem_line hM hac2 hB2
  have hb_not_ac : b ∉ M.closure {a, c} :=
    isBase_rank3_notMem_closure hM (triple_swap23 a b c ▸ hB1)
  by_cases hd_ac : d ∈ M.closure {a, c} <;> by_cases he_ac : e ∈ M.closure {a, c} <;>
    by_cases hf_ac : f ∈ M.closure {a, c}
  · exact hnot_all_ac ⟨hd_ac, he_ac, hf_ac⟩
  · exact hf_ok ⟨hf_ac, (closure_pair_eq_of_mem hM hac2 hde2 hd_ac he_ac) ▸ hb_not_ac⟩
  · exact he_ok ⟨he_ac, (closure_pair_eq_of_mem hM hac2 hdf2 hd_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_df_de ⟨by_contra fun h => he_ok ⟨he_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hd_ok ⟨hd_ac, (closure_pair_eq_of_mem hM hac2 hef2 he_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_ef_de ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩

/-- **Pin-Preserving Rank-3 Unpinned Insertion Step (`k → k + 1`, `k ≥ 3`):**
Given a valid `k × 3` cyclic band `f` for `B 0 .. B (k-1)` with `k ≥ 3` and any new basis `B_new`,
inserts `B_new` at row `k` by swapping ONLY cols `(0, 1)` of row `k - 1` and cols `(1, 2)` of row `0`.
In particular, **column `0` of EVERY row `0 ≤ i < k - 1` is completely untouched**! -/
theorem rank3_insert_preserving_pins {k : ℕ} (hk : 3 ≤ k) (hM : M.eRank = 3)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) (B_new : Set α) (hB_new : M.IsBase B_new)
    (f : Fin k → Fin 3 → α)
    (hfrow : ∀ i, Set.range (f i) = B i)
    (hfcol : ∀ j : Fin k, M.IsBase (Set.range fun d : Fin 3 =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) :
    ∃ f' : Fin (k + 1) → Fin 3 → α,
      (∀ i : Fin k, Set.range (f' ⟨i.val, by omega⟩) = B i) ∧
      Set.range (f' ⟨k, by omega⟩) = B_new ∧
      (∀ i : Fin k, i.val < k - 1 → f' ⟨i.val, by omega⟩ 0 = f i 0) ∧
      (∀ j : Fin (k + 1), M.IsBase (Set.range fun d : Fin 3 =>
        f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let ik1 : Fin k := ⟨k - 1, by omega⟩
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  have hrange3_diag : ∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin 3 → α) (j : Fin n),
      Set.range (fun d : Fin 3 => g ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ d) =
      {g ⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ 0,
       g ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ 1,
       g ⟨(j.val + 2) % n, Nat.mod_lt _ hn⟩ 2} := fun hn g j => by
    rw [hrange3]; rfl
  have hC1 : M.IsBase {f ik2 0, f ik1 1, f i0 2} := by
    have h := hfcol ik2
    rw [hrange3_diag (by omega)] at h
    have hm0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp only [ik2, ik1]; rw [show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have hm2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik2, i0]; rw [show k - 2 + 2 = k by omega, Nat.mod_self])
    rw [hm0, hm1, hm2] at h; exact h
  have hC2 : M.IsBase {f ik1 0, f i0 1, f i1 2} := by
    have h := hfcol ik1
    rw [hrange3_diag (by omega)] at h
    have hm0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
    have hm2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp only [ik1, i1]; rw [show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [hm0, hm1, hm2] at h; exact h
  have hBik1 : M.IsBase {f ik1 0, f ik1 1, f ik1 2} := by
    rw [← hrange3 (f ik1), hfrow ik1]; exact hB ik1
  have hBi0 : M.IsBase {f i0 0, f i0 1, f i0 2} := by
    rw [← hrange3 (f i0), hfrow i0]; exact hB i0
  have hy1z1 : Indep2 M (f ik1 1) (f ik1 0) := (isBase_rank3_indep2_12 hM hBik1).symm
  have hx3y3 : Indep2 M (f i0 2) (f i0 1) := (isBase_rank3_indep2_23 hM hBi0).symm
  obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
    rank3_basis_insertion hM hC1 hC2 hB_new hy1z1 hx3y3
  let f' : Fin (k + 1) → Fin 3 → α := fun i d =>
    if h0 : i.val = 0 then
      match d.val with | 0 => f i0 0 | 1 => y3' | _ => x3'
    else if hk1 : i.val = k - 1 then
      match d.val with | 0 => z1' | 1 => y1' | _ => f ik1 2
    else if hlt : i.val < k then f ⟨i.val, hlt⟩ d
    else
      match d.val with | 0 => z2 | 1 => y2 | _ => x2
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hrange3]
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0
      subst hi0
      have heq : ({f' ⟨0, by omega⟩ 0, f' ⟨0, by omega⟩ 1, f' ⟨0, by omega⟩ 2} : Set α) =
          {f i0 0, y3', x3'} := by simp [f']
      rw [heq, ← hfrow i0, hrange3]
      rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact triple_swap23 (f i0 0) (f i0 2) (f i0 1)
    · by_cases hk1 : i.val = k - 1
      · have hik1 : i = ik1 := Fin.ext hk1
        subst hik1
        have h0' : (k - 1 : ℕ) ≠ 0 := by omega
        have heq : ({f' ⟨k - 1, by omega⟩ 0, f' ⟨k - 1, by omega⟩ 1, f' ⟨k - 1, by omega⟩ 2} : Set α) =
            {z1', y1', f ik1 2} := by simp [f', h0']
        rw [heq, ← hfrow ik1, hrange3]
        rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact triple_swap12 (f ik1 1) (f ik1 0) (f ik1 2)
      · have heq : ({f' ⟨i.val, by omega⟩ 0, f' ⟨i.val, by omega⟩ 1, f' ⟨i.val, by omega⟩ 2} : Set α) =
            {f i 0, f i 1, f i 2} := by simp [f', h0, hk1, i.isLt]
        rw [heq, ← hrange3, hfrow i]
  · rw [hrange3]
    have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2} : Set α) = {z2, y2, x2} := by
      simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
    rw [heq, triple_swap13, hrowk]
  · intro i hilt
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0; subst hi0; simp [f', i0]
    · have hk1 : i.val ≠ k - 1 := by omega
      simp [f', h0, hk1, i.isLt]
  · intro j
    rw [hrange3_diag (by omega)]
    have hjlt := j.isLt
    by_cases hjk2 : j.val < k - 2
    · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm0 : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm1 : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm2 : (⟨(j.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h0, h1, h2]
      have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by
        by_cases hj0 : j.val = 0
        · have hfin : (⟨j.val, by omega⟩ : Fin k) = i0 := Fin.ext hj0
          rw [hfin]; dsimp only [f']; rw [dite_eq_left hj0]; rfl
        · dsimp only [f']; rw [dite_eq_right hj0, dite_eq_right (by omega), dite_eq_left (by omega)]
      have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by
        dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by
        by_cases hj2 : j.val + 2 = k - 1
        · have hfin : (⟨j.val + 2, by omega⟩ : Fin k) = ik1 := Fin.ext hj2
          rw [hfin]; dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_left hj2]; rfl
        · dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_right hj2, dite_eq_left (by omega)]
      rw [e0, e1, e2]
      have hc := hfcol ⟨j.val, by omega⟩
      rw [hrange3_diag (by omega)] at hc
      rw [hm0, hm1, hm2] at hc; exact hc
    · by_cases hjeq2 : j.val = k - 2
      · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
        have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2, show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2, show k - 2 + 2 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        rw [h0, h1, h2]
        have e0 : f' ⟨k - 2, by omega⟩ 0 = f ik2 0 := by
          simp [f', show k - 2 ≠ 0 by omega, show k - 2 ≠ k - 1 by omega, show k - 2 < k by omega, ik2]
        have e1 : f' ⟨k - 1, by omega⟩ 1 = y1' := by
          simp [f', show k - 1 ≠ 0 by omega]
        have e2 : f' ⟨k, by omega⟩ 2 = x2 := by
          simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
        rw [e0, e1, e2]; exact hN1
      · by_cases hjeq1 : j.val = k - 1
        · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
          have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1, show k - 1 + 2 = k + 1 by omega, Nat.mod_self])
          rw [h0, h1, h2]
          have e0 : f' ⟨k - 1, by omega⟩ 0 = z1' := by
            simp [f', show k - 1 ≠ 0 by omega]
          have e1 : f' ⟨k, by omega⟩ 1 = y2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e2 : f' ⟨0, by omega⟩ 2 = x3' := by simp [f']
          rw [e0, e1, e2]; exact hN2
        · have hjeqk : j.val = k := by omega
          have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk, Nat.mod_self])
          have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk, show k + 2 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          rw [h0, h1, h2]
          have e0 : f' ⟨k, by omega⟩ 0 = z2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e1 : f' ⟨0, by omega⟩ 1 = y3' := by simp [f']
          have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by
            simp [f', show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ k - 1 by omega, show 1 < k by omega, i1]
          rw [e0, e1, e2]; exact hN3

/-- **Rank-3 Cyclic-Band Theorem (`HasCyclicBand M 3 k` for all `k ≥ 2`, 100% Analytic):** -/
theorem rank3_cyclic_band (hM : M.eRank = 3) {k : ℕ} (hk : 2 ≤ k) :
    HasCyclicBand M 3 k := by
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  -- First prove k = 2 and k = 3, then induct k ≥ 3 via `rank3_insert_preserving_pins`!
  have hk2 : HasCyclicBand M 3 2 := by
    apply hasCyclicBand_of_range hM
    intro B hB
    obtain ⟨x0, y0, z0, x1, y1, z1, h0, h1, hc0, hc1⟩ :=
      rank3_symm_exchange hM (hB 0) (hB 1)
    let f : Fin 2 → Fin 3 → α := fun i d =>
      if i.val = 0 then (match d.val with | 0 => z0 | 1 => y0 | _ => x0)
      else (match d.val with | 0 => z1 | 1 => y1 | _ => x1)
    refine ⟨f, fun i => ?_, fun j => ?_⟩
    · rw [hrange3]; fin_cases i
      · simpa [f, triple_swap13] using h0
      · simpa [f, triple_swap13] using h1
    · rw [hrange3]; fin_cases j
      · simpa [f] using hc0
      · simpa [f] using hc1
  by_cases heq2 : k = 2
  · subst heq2; exact hk2
  · have hk3 : 3 ≤ k := by omega
    clear heq2 hk
    induction k, hk3 using Nat.le_induction with
    | base =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f2, hf2row, hf2col⟩ := hk2 (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      have hC1 : M.IsBase {f2 0 0, f2 1 1, f2 0 2} := by
        have h := hf2col 0; rw [hrange3] at h; simpa using h
      have hC2 : M.IsBase {f2 1 0, f2 0 1, f2 1 2} := by
        have h := hf2col 1; rw [hrange3] at h; simpa using h
      have hB1 : M.IsBase {f2 1 0, f2 1 1, f2 1 2} := by
        rw [← hrange3 (f2 1), (hf2row 1).2]; exact hB 1
      have hB0 : M.IsBase {f2 0 0, f2 0 1, f2 0 2} := by
        rw [← hrange3 (f2 0), (hf2row 0).2]; exact hB 0
      obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
        rank3_basis_insertion hM hC1 hC2 (hB 2)
          (isBase_rank3_indep2_12 hM hB1).symm (isBase_rank3_indep2_23 hM hB0).symm
      let f : Fin 3 → Fin 3 → α := fun i d =>
        match i.val, d.val with
        | 0, 0 => f2 0 0 | 0, 1 => y3' | 0, _ => x3'
        | 1, 0 => z1' | 1, 1 => y1' | 1, _ => f2 1 2
        | _, 0 => z2 | _, 1 => y2 | _, _ => x2
      refine ⟨f, fun i => ?_, fun j => ?_⟩
      · rw [hrange3]; fin_cases i
        · dsimp only [f]
          have hb0 : B ⟨0, by decide⟩ = Set.range (f2 0) := (hf2row 0).2.symm
          rw [hb0, hrange3]
          rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap23 (f2 0 0) (f2 0 2) (f2 0 1)
        · dsimp only [f]
          have hb1 : B ⟨1, by decide⟩ = Set.range (f2 1) := (hf2row 1).2.symm
          rw [hb1, hrange3]
          rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap12 (f2 1 1) (f2 1 0) (f2 1 2)
        · dsimp only [f]; rw [triple_swap13]; exact hrowk
      · rw [hrange3]; fin_cases j
        · exact hN1
        · exact hN2
        · exact hN3
    | succ k hk ih =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f, hfrow, hfcol⟩ := ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      obtain ⟨f', hf'sub, hf'k, _, hf'col⟩ :=
        rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      refine ⟨f', fun i => ?_, hf'col⟩
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hik]; exact hf'k

/-- **Wendy Chan's 1995 Theorem (`rota_rank3`):** Rota's Basis Conjecture holds for every rank-3 matroid. -/
theorem rota_rank3 (M : Matroid α) : SatisfiesRota M 3 := fun hM =>
  satisfiesRota_of_hasCyclicBand (rank3_cyclic_band hM (by omega)) hM

/-- **Theorem B2 (`rank3_pinned_cyclic_band`, 100% Purely Analytic, ZERO SAT):**
For EVERY rank-3 matroid `M` (finite or infinite, simple or non-simple, representable or not),
every element `p`, every `k ≥ 3`, and every `m ≤ k`, `M` admits a contiguous `m`-pinned cyclic
3-band of length `k` at `p`. -/
theorem rank3_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 3)
    {k m : ℕ} (hk : 3 ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 3 p k m := by
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  have hrange3_diag : ∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin 3 → α) (j : Fin n),
      Set.range (fun d : Fin 3 => g ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ d) =
      {g ⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ 0,
       g ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ 1,
       g ⟨(j.val + 2) % n, Nat.mod_lt _ hn⟩ 2} := fun hn g j => by
    rw [hrange3]; rfl
  -- Case 1: m = 0 (unpinned)
  by_cases hm0 : m = 0
  · subst hm0; intro B hB _
    obtain ⟨f, hrow, hcol⟩ := rank3_cyclic_band hM (by omega) B hB
    exact ⟨f, hrow, fun _ i hi => absurd hi (Nat.not_lt_zero _), hcol⟩
  -- Case 2: m = k (all-pinned via M / {p} + Rank-2 Cyclic Band)
  by_cases hmk : m = k
  · subst hmk
    exact all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
  -- Case 3: m = 1 (base k = 3 via 3×3 cyclic column shift, then induct k ≥ 3)
  by_cases hm1 : m = 1
  · subst hm1
    induction k, hk using Nat.le_induction with
    | base =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfcol⟩ := rank3_cyclic_band hM (by decide) B hB
      have hp0 : p ∈ Set.range (f 0) := by rw [(hfrow 0).2]; exact hpin 0 (by decide)
      obtain ⟨c, hc⟩ := hp0
      let g : Fin 3 → Fin 3 → α := fun i d => f i ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hgrow : ∀ i, Set.range (g i) = B i := by
        intro i; rw [← (hfrow i).2]; ext a; simp only [mem_range, g]
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨u, rfl⟩
          refine ⟨⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
          congr 1; apply Fin.ext; dsimp; have := u.isLt; have := c.isLt; omega
      refine ⟨g, fun i => ⟨injective_of_range_encard (hgrow i) ((hB i).encard_eq_eRank.trans hM), hgrow i⟩,
        fun _ i hi => ?_, fun j => ?_⟩
      · have hi0 : i = 0 := Fin.ext (by dsimp at hi ⊢; omega)
        rw [hi0]; dsimp only [g]
        have hfin : (⟨(0 + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c :=
          Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
        rw [hfin, hc]
      · let j0 : Fin 3 := ⟨(j.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
        have hdiag : Set.range (fun d : Fin 3 =>
            g ⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ d) =
            Set.range (fun u : Fin 3 =>
              f ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ u) := by
          ext a; simp only [mem_range, g]
          constructor
          · rintro ⟨d, rfl⟩
            let u : Fin 3 := ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨u, ?_⟩
            have h1 : (j0.val + u.val) % 3 = (j.val + d.val) % 3 := by
              dsimp only [j0, u]; have := j.isLt; have := c.isLt; have := d.isLt; omega
            congr 1; exact Fin.ext h1
          · rintro ⟨u, rfl⟩
            let d : Fin 3 := ⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨d, ?_⟩
            have h1 : (j.val + d.val) % 3 = (j0.val + u.val) % 3 := by
              dsimp only [j0, d]; have := j.isLt; have := c.isLt; have := u.isLt; omega
            have h2 : (d.val + c.val) % 3 = u.val := by
              dsimp only [d]; have := c.isLt; have := u.isLt; omega
            have hf1 : (⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
                ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
            have hf2 : (⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = u := Fin.ext h2
            rw [hf1, hf2]
        rw [hdiag]; exact hfcol j0
    | succ k hk ih =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih (by omega) (by omega) (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
          (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
        rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
        by_cases hi : i.val < k
        · exact hf'sub ⟨i.val, hi⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => ?_, hf'col⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp at hi ⊢; omega)
      rw [hi0]
      calc f' ⟨0, by omega⟩ 0 = f ⟨0, by omega⟩ 0 := hf'pin ⟨0, by omega⟩ (by omega)
        _ = p := hfpin (by decide) ⟨0, by omega⟩ (by omega)
  -- Case 4: 2 ≤ m ≤ k - 1 (base k = m + 1 via M/{p} + Hall-on-3-lines, then induct k ≥ m + 1)
  · have hm2 : 2 ≤ m := by omega
    have hkm1 : m + 1 ≤ k := by omega
    induction k, hkm1 using Nat.le_induction with
    | base =>
      intro B hB hpin
      -- First build all-pinned m × 3 cyclic band on rows 0..m-1 via M / {p}
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
          (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) hm2)
          (fun i : Fin m => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩)
          (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let im1 : Fin m := ⟨m - 1, by omega⟩
      let im2 : Fin m := ⟨m - 2, by omega⟩
      have hp_eq : ∀ i : Fin m, f i 0 = p := fun i => hfpin (by decide) i i.isLt
      have hDm2 : M.IsBase {p, f im1 1, f i0 2} := by
        have h := hfcol im2
        rw [hrange3_diag (by omega)] at h
        have hm0 : (⟨(im2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(im2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
          Fin.ext (by dsimp only [im2, im1]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have hm2' : (⟨(im2.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
          Fin.ext (by dsimp only [im2, i0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self])
        rw [hm0, hm1, hm2', hp_eq im2] at h; exact h
      have hDm1 : M.IsBase {p, f i0 1, f i1 2} := by
        have h := hfcol im1
        rw [hrange3_diag (by omega)] at h
        have hm0 : (⟨(im1.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(im1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
          Fin.ext (by dsimp only [im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
        have hm2' : (⟨(im1.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
          Fin.ext (by dsimp only [im1, i1]; rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hm0, hm1, hm2', hp_eq im1] at h; exact h
      -- Verify the 3 lines L0 = cl{y0, z1}, L1 = cl{p, z0}, L2 = cl{p, y_{m-1}} satisfy Hall's conditions!
      have hI0 : Indep2 M (f i0 1) (f i1 2) := isBase_rank3_indep2_23 hM hDm1
      have hI1 : Indep2 M p (f i0 2) := isBase_rank3_indep2_13 hM hDm2
      have hI2 : Indep2 M p (f im1 1) := isBase_rank3_indep2_12 hM hDm2
      have hp_not0 : p ∉ M.closure {f i0 1, f i1 2} :=
        isBase_rank3_notMem_closure hM (triple_rot1 p (f i0 1) (f i1 2) ▸ hDm1)
      have hz0_not2 : f i0 2 ∉ M.closure {p, f im1 1} := isBase_rank3_notMem_closure hM hDm2
      have hne01 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f i0 2} := fun heq =>
        hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
      have hne02 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f im1 1} := fun heq =>
        hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
      have hne12 : M.closure {p, f i0 2} ≠ M.closure {p, f im1 1} := fun heq =>
        hz0_not2 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_right)
      have htri : ∀ b, M.Indep {b} → b ∈ M.closure {f i0 1, f i1 2} →
          b ∈ M.closure {p, f i0 2} → b ∈ M.closure {p, f im1 1} → False := by
        intro b hb hb0 hb1 hb2
        have hbp : Par M b p := par_of_mem_inter_ne hM hI1 hI2 hne12 hb hI1.indep_left
          hb1 hb2 (M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
          (M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
        exact hp_not0 (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb0) hbp.symm.2.2)
      -- Apply Hall's Marriage Theorem on 3 lines!
      obtain ⟨xm, ym, zm, hBm_eq, hD_m, hD_m1, hD_m2⟩ :=
        rank3_hall_three_lines_insertion hM hI0 hI1 hI2 (hB ⟨m, by omega⟩) hne01 hne02 hne12 htri
      -- Append row m = (xm, ym, zm) with ZERO swaps on rows 0..m-1!
      let f' : Fin (m + 1) → Fin 3 → α := fun i d =>
        if hi : i.val < m then f ⟨i.val, hi⟩ d
        else match d.val with | 0 => xm | 1 => ym | _ => zm
      have hf'row : ∀ i, Set.range (f' i) = B i := by
        intro i; by_cases hi : i.val < m
        · have heq : Set.range (f' i) = Set.range (f ⟨i.val, hi⟩) := by
            congr 1; funext d; simp [f', hi]
          rw [heq, (hfrow ⟨i.val, hi⟩).2]
        · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [him, hrange3]
          have heq : ({f' ⟨m, by omega⟩ 0, f' ⟨m, by omega⟩ 1, f' ⟨m, by omega⟩ 2} : Set α) = {xm, ym, zm} := by
            simp [f']
          rw [heq, hBm_eq]
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => by dsimp only [f']; rw [dite_eq_left hi]; exact hp_eq ⟨i.val, hi⟩, fun j => ?_⟩
      rw [hrange3_diag (by omega)]
      have hjlt := j.isLt
      by_cases hjm2 : j.val < m - 2
      · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm0 : (⟨(j.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm2' : (⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h0, h1, h2]
        have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by simp [f', show j.val < m by omega]
        have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by simp [f', show j.val + 1 < m by omega]
        have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by simp [f', show j.val + 2 < m by omega]
        rw [e0, e1, e2]
        have hc := hfcol ⟨j.val, by omega⟩
        rw [hrange3_diag (by omega)] at hc
        rw [hm0, hm1, hm2'] at hc; exact hc
      · by_cases hjeq2 : j.val = m - 2
        · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
            Fin.ext (by rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by rw [hjeq2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
          have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
            Fin.ext (by rw [hjeq2, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
          rw [h0, h1, h2]
          have e0 : f' ⟨m - 2, by omega⟩ 0 = p := by
            simp only [f', show m - 2 < m by omega, dite_true]; exact hp_eq im2
          have e1 : f' ⟨m - 1, by omega⟩ 1 = f im1 1 := by simp [f', show m - 1 < m by omega, im1]
          have e2 : f' ⟨m, by omega⟩ 2 = zm := by simp [f']
          rw [e0, e1, e2]; exact hD_m2
        · by_cases hjeq1 : j.val = m - 1
          · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
            have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
            have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1, show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
            rw [h0, h1, h2]
            have e0 : f' ⟨m - 1, by omega⟩ 0 = p := by
              simp only [f', show m - 1 < m by omega, dite_true]; exact hp_eq im1
            have e1 : f' ⟨m, by omega⟩ 1 = ym := by simp [f']
            have e2 : f' ⟨0, by omega⟩ 2 = f i0 2 := by simp [f', show 0 < m by omega, i0]
            rw [e0, e1, e2]; exact triple_swap23 p (f i0 2) ym ▸ hD_m1
          · have hjeqm : j.val = m := by omega
            have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm]; exact Nat.mod_eq_of_lt (by omega))
            have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm, Nat.mod_self])
            have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm, show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            rw [h0, h1, h2]
            have e0 : f' ⟨m, by omega⟩ 0 = xm := by simp [f']
            have e1 : f' ⟨0, by omega⟩ 1 = f i0 1 := by simp [f', show 0 < m by omega, i0]
            have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by simp [f', show 1 < m by omega, i1]
            rw [e0, e1, e2]; exact triple_rot2 (f i0 1) (f i1 2) xm ▸ hD_m
    | succ k hkm ih =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih (by omega) (by omega) (by omega) (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
        rank3_insert_preserving_pins (by omega) hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
        by_cases hi : i.val < k
        · exact hf'sub ⟨i.val, hi⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => ?_, hf'col⟩
      have hilt : i.val < k := by omega
      have hilt1 : i.val < k - 1 := by omega
      calc f' i 0 = f' ⟨i.val, by omega⟩ 0 := rfl
        _ = f ⟨i.val, hilt⟩ 0 := hf'pin ⟨i.val, hilt⟩ hilt1
        _ = p := hfpin (by decide) ⟨i.val, hilt⟩ hi

/-- Unified cyclic-band theorem for all ranks `1 ≤ r ≤ 3` and `k ≥ r` (100% Analytic). -/
theorem rank_le_three_cyclic_band {M : Matroid α} {r k : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) :
    HasCyclicBand M r k := by
  interval_cases r
  · exact rank1_cyclic_band hM hrk
  · exact rank2_cyclic_band hM hrk
  · exact rank3_cyclic_band hM (by omega)

/-- Unified Theorem B2: contiguous pinned cyclic band for ALL ranks `1 ≤ r ≤ 3`, `k ≥ r`, `m ≤ k`. -/
theorem rank_le_three_pinned_cyclic_band {M : Matroid α} {r k m : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M r p k m := by
  interval_cases r
  · exact rank1_pinned_cyclic_band hM hrk p m
  · exact rank2_pinned_cyclic_band hM hrk p m
  · exact rank3_pinned_cyclic_band hM hrk hm p

end Rank3Analytic

/-! ### Section 4: Unconditional Corollaries B2a & B2b (100% Purely Analytic, ZERO SAT!) -/

section CorollariesB2

/-- **Corollary B2a (Cyclic-Band Form — 100% Unconditional, Zero SAT):**
For EVERY pair of matroids `M₁, M₂` of ranks `1 ≤ r₁ ≤ 3` and `1 ≤ r₂ ≤ 3`, non-loop non-coloop
basepoints `p₁, p₂`, and EVERY `k ≥ r₁ + r₂ - 1`, `twoSum M₁ p₁ M₂ p₂` admits cyclic
`(r₁ + r₂ - 1)`-bands of length `k` (up to row permutation). -/
theorem corollary_B2a_twoSum_rank_le_three_cyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)

/-- **Corollary B2a (Rota's Basis Conjecture — 100% Unconditional, Zero SAT, Zero External Hypotheses!):**
Every 2-sum of rank ≤ 3 matroids — including connected rank-5 girth-3 non-paving non-SBO
non-representable `F₇ ⊕₂ F₇⁻` and parallel-to-`p` extensions `F₇^{+p} ⊕₂ F₇⁻` — satisfies
Rota's Basis Conjecture! -/
theorem corollary_B2a_twoSum_rank_le_three_rota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (corollary_B2a_twoSum_rank_le_three_cyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
      hr₁ hr₁3 hr₂ hr₂3 h1 h2 le_rfl)

/-- **Order-Preserving Cyclic Bands for All 2-Sums of Rank ≤ 2 Matroids (Arbitrary-Subset Pinned Bands):** -/
theorem corollary_B2b_twoSum_rank_le_two_cyclicBand
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁2 : r₁ ≤ 2) (hr₂ : 1 ≤ r₂) (hr₂2 : r₂ ≤ 2)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k) :
    HasCyclicBand (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBand_of_arbitrary_pinned M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun P => by
      interval_cases r₁
      · exact rank1_arbitrary_pinned_cyclic_band h1 (by omega) p₁ P
      · exact rank2_arbitrary_pinned_cyclic_band h1 (by omega) p₁ P)
    (fun P => by
      interval_cases r₂
      · exact rank1_arbitrary_pinned_cyclic_band h2 (by omega) p₂ P
      · exact rank2_arbitrary_pinned_cyclic_band h2 (by omega) p₂ P)

private lemma single_le_fin_sum {t : ℕ} (r : Fin t → ℕ) (s : Fin t) : r s ≤ ∑ u, r u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  exact Nat.le_add_right _ _

/-- **Corollary B2b (Arbitrary Finite Direct Sums of Rank ≤ 3 Matroids — Zero SAT):** -/
theorem corollary_B2b_sigma_rank_le_three_rota {t : ℕ} {γ : Fin t → Type*}
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hr1 : ∀ s, 1 ≤ r s) (hr3 : ∀ s, r s ≤ 3) :
    SatisfiesRota (Matroid.sigma N) (∑ s, r s) :=
  sigma_satisfiesRota_of_components N r hNr (fun s =>
    rank_le_three_cyclic_band (hNr s) (hr1 s) (hr3 s) (single_le_fin_sum r s))

/-- **Corollary B2b (Direct Sum of 1 Rank ≤ 3 Two-Sum + Arbitrarily Many Rank ≤ 3 Matroids — Zero SAT):** -/
theorem corollary_B2b_directSum_one_twoSum_rank_le_three_rota
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hNr1 : ∀ s, 1 ≤ r s) (hNr3 : ∀ s, r s ≤ 3) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) :=
  rota_directSum_one_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ h1 h2 N r hNr
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)
    (fun s => rank_le_three_cyclic_band (hNr s) (hNr1 s) (hNr3 s)
      (le_trans (single_le_fin_sum r s) (Nat.le_add_left _ _)))

/-- **Corollary B2b (Venn-4 Direct Sum of 2 Rank ≤ 3 Two-Sums + Arbitrarily Many Rank ≤ 3 Matroids — Zero SAT):** -/
theorem corollary_B2b_directSum_two_twoSums_rank_le_three_rota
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
    (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (hs₁ : 1 ≤ s₁) (hs₁3 : s₁ ≤ 3) (hs₂ : 1 ≤ s₂) (hs₂3 : s₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u) (hNr1 : ∀ u, 1 ≤ r u) (hNr3 : ∀ u, r u ≤ 3) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) :=
  rota_directSum_two_twoSums M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
    hr₁ hr₂ hs₁ hs₂ h1 h2 hk1 hk2 N r hNr
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)
    (fun m hm => rank_le_three_pinned_cyclic_band hk1 hs₁ hs₁3 (by omega) hm q₁)
    (fun m hm => rank_le_three_pinned_cyclic_band hk2 hs₂ hs₂3 (by omega) hm q₂)
    (fun u => rank_le_three_cyclic_band (hNr u) (hNr1 u) (hNr3 u)
      (le_trans (single_le_fin_sum r u) (Nat.le_add_left _ _)))

end CorollariesB2

end Rota2Sum
