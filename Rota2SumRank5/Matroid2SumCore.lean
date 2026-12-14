module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Module 1: Canonical Matroid 2-Sum Core, Theorem B1 & Direct-Sum Lifting

This module establishes the foundational matroid, cyclic-band, 2-sum, and direct-sum
machinery for Rota's Basis Conjecture in Lean 4.27.0 / Mathlib v4.27.0:

1. **Canonical General Matroids (`MatroidB := Matroid`):**
   Uses Mathlib's basis-exchange matroid `Matroid α` (supporting finite or infinite ground
   sets, loops, parallel elements, and non-representable matroids).
2. **Rota's Basis Conjecture & Cyclic-Band Definitions:**
   - `SatisfiesRota M n`
   - `HasCyclicBand M r k` (order-preserving cyclic `r`-band of length `k`)
   - `HasCyclicBandUpToPerm M r k` (cyclic `r`-band after row permutation)
   - `HasContiguousPinnedCyclicBand M r p k m` (rows `0..m-1` pinned to `p` at col `0`)
   - `HasArbitraryPinnedCyclicBand M r p k P` (rows in arbitrary predicate `P` pinned to `p`)
   - Pullback (`satisfiesRota_pullback`, `hasCyclicBand_pullback`) and isomorphism transfer.
3. **Genuine Mathlib 2-Sum Construction (`twoSum`):**
   Constructs `twoSum M₁ p₁ M₂ p₂ : Matroid (α₁ ⊕ α₂)` via `Matroid.ofExistsFiniteIsBase`
   along non-loop non-coloop basepoints `p₁, p₂` (with ZERO simplicity assumptions,
   explicitly permitting elements parallel to `p₁` or `p₂`!) and proves `eRank_twoSum`.
4. **Theorem B1 (`two_sum_arbitrary_pinned_packing` & `two_sum_pinned_cyclic_band_packing`):**
   General-rank (`r₁, r₂ ≥ 1`, all `k ≥ r₁ + r₂ - 1`) 2-sum pinned cyclic-band packing,
   proving both cyclic-diagonal validity and exact row injectivity/range equality,
   proved warning-free directly against Mathlib v4.27.0.
5. **Direct-Sum Lifting Theorems:**
   - `sigma_hasCyclicBand_of_components` & `sigma_satisfiesRota_of_components`
   - `disjointSum_satisfiesRota_of_components` & `sum_satisfiesRota_of_components`
   - Venn-4 simultaneous contiguity lifting: `rota_directSum_one_twoSum` and
     `rota_directSum_two_twoSums` (arbitrary finite direct sums containing up to 2
     two-sum summands + arbitrarily many cyclic-band summands satisfy Rota's Basis Conjecture).
-/

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Core Definitions and Basic Transfers -/

section Definitions

/-- Canonical basis-exchange matroid type (Mathlib's general `Matroid`). -/
abbrev MatroidB (α : Type*) := Matroid α

variable {α : Type*}

/-- Canonical statement of Rota's Basis Conjecture for a matroid `M` of finite rank `n`. -/
def SatisfiesRota (M : Matroid α) (n : ℕ) : Prop :=
  M.eRank = n →
  ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
  ∃ A : Fin n → Fin n → α,
    (∀ i, Function.Injective (A i) ∧ Set.range (A i) = B i) ∧
    (∀ j, Function.Injective (fun i => A i j) ∧ M.IsBase (Set.range fun i => A i j))

/-- Order-preserving cyclic `r`-band of length `k` on `M`:
for every `k` bases `B 0, ..., B (k-1)` in their given order, there is a `k × r` array `f`
with bijective rows onto `B i` whose cyclic `r`-diagonals `D_j = {f ((j + d) % k) d}` are all bases. -/
def HasCyclicBand (M : Matroid α) (r k : ℕ) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
  ∃ f : Fin k → Fin r → α,
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Unordered cyclic `r`-band of length `k` (allowing a row permutation `σ` of `B`). -/
def HasCyclicBandUpToPerm (M : Matroid α) (r k : ℕ) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
  ∃ (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin r → α),
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B (σ i)) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Arbitrary-subset `P`-pinned cyclic `r`-band of length `k` at element `p`:
every row `i` with `P i` has `p` pinned at column `0`. -/
def HasArbitraryPinnedCyclicBand (M : Matroid α) (r : ℕ) (p : α) (k : ℕ) (P : Fin k → Prop) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) → (∀ i, P i → p ∈ B i) →
  ∃ f : Fin k → Fin r → α,
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
    (∀ (hr : 0 < r) (i : Fin k), P i → f i ⟨0, hr⟩ = p) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Contiguous `m`-pinned cyclic `r`-band of length `k` at element `p`:
rows `0 ≤ i < m` are pinned to `p` at column `0`. -/
def HasContiguousPinnedCyclicBand (M : Matroid α) (r : ℕ) (p : α) (k m : ℕ) : Prop :=
  HasArbitraryPinnedCyclicBand M r p k (fun i => i.val < m)

lemma injective_of_range_encard {n : ℕ} {f : Fin n → α} {S : Set α}
    (hr : Set.range f = S) (hc : S.encard = n) : Function.Injective f := by
  have hfin : (Set.range f).encard = (univ : Set (Fin n)).encard := by
    rw [hr, hc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hinj : Set.InjOn f univ := by
    rw [← Set.image_univ] at hfin
    exact Set.Finite.injOn_of_encard_image_eq Set.finite_univ hfin
  intro a b hab
  exact hinj (mem_univ a) (mem_univ b) hab

lemma satisfiesRota_of_range {M : Matroid α} {n : ℕ}
    (h : M.eRank = n → ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
      ∃ A : Fin n → Fin n → α,
        (∀ i, Set.range (A i) = B i) ∧
        (∀ j, M.IsBase (Set.range fun i => A i j))) :
    SatisfiesRota M n := by
  intro hr B hB
  obtain ⟨A, hrow, hcol⟩ := h hr B hB
  refine ⟨A, fun i => ⟨injective_of_range_encard (hrow i) ((hB i).encard_eq_eRank.trans hr), hrow i⟩,
    fun j => ⟨injective_of_range_encard rfl ((hcol j).encard_eq_eRank.trans hr), hcol j⟩⟩

lemma hasCyclicBand_of_range {M : Matroid α} {r k : ℕ} (hM : M.eRank = r)
    (h : ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
      ∃ f : Fin k → Fin r → α,
        (∀ i, Set.range (f i) = B i) ∧
        (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))) :
    HasCyclicBand M r k := by
  intro B hB
  obtain ⟨f, hrow, hcol⟩ := h B hB
  exact ⟨f, fun i => ⟨injective_of_range_encard (hrow i) ((hB i).encard_eq_eRank.trans hM), hrow i⟩, hcol⟩

/-- Modular subtraction inverse identity on `Fin n`. -/
lemma shift_cancel_right {n : ℕ} (i k : Fin n) :
    (i.val + n - (i.val + n - k.val) % n) % n = k.val := by
  have hi := i.isLt; have hk := k.isLt
  by_cases h : k.val ≤ i.val
  · have h1 : (i.val + n - k.val) % n = i.val - k.val := by
      rw [show i.val + n - k.val = (i.val - k.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val + n - (i.val - k.val) = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (i.val + n - k.val) % n = i.val + n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val + n - (i.val + n - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]

/-- Modular addition inverse identity on `Fin n`. -/
lemma shift_cancel_left {n : ℕ} (j k : Fin n) :
    ((j.val + k.val) % n + n - j.val) % n = k.val := by
  have hj := j.isLt; have hk := k.isLt
  by_cases h : j.val + k.val < n
  · rw [Nat.mod_eq_of_lt h, show j.val + k.val + n - j.val = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (j.val + k.val) % n = j.val + k.val - n := by
      conv_lhs => rw [show j.val + k.val = (j.val + k.val - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j.val + k.val - n + n - j.val = k.val by omega, Nat.mod_eq_of_lt hk]

/-- An unordered cyclic `n`-band of length `n` immediately yields Rota's Basis Conjecture at rank `n`. -/
theorem satisfiesRota_of_hasCyclicBandUpToPerm {M : Matroid α} {n : ℕ}
    (hcb : HasCyclicBandUpToPerm M n n) : SatisfiesRota M n := by
  apply satisfiesRota_of_range
  intro _ B hB
  obtain ⟨σ, f, hrow, hcol⟩ := hcb B hB
  let A : Fin n → Fin n → α := fun i j =>
    let i' := σ.symm i
    f i' ⟨(i'.val + n - j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · let i' := σ.symm i
    have hBi : B i = B (σ i') := by simp [i']
    rw [hBi, ← (hrow i').2]
    ext a; simp only [mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      refine ⟨⟨(i'.val + n - d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩, ?_⟩
      dsimp only [A, i']
      congr 1; exact Fin.ext (shift_cancel_right i' d)
  · have heq : Set.range (fun i => A i j) =
        Set.range (fun d : Fin n =>
          f ⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext a; simp only [mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        let i' := σ.symm i
        let d : Fin n := ⟨(i'.val + n - j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
        refine ⟨d, ?_⟩
        have hi : (j.val + d.val) % n = i'.val := by
          dsimp only [d]; have hj := j.isLt; have hi' := i'.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.val + (i'.val + n - j.val) = i'.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        have hfin : (⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin n) = i' :=
          Fin.ext hi
        rw [hfin]
      · rintro ⟨d, rfl⟩
        let i' : Fin n := ⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        refine ⟨σ i', ?_⟩
        dsimp only [A]
        rw [Equiv.symm_apply_apply]
        congr 1; exact Fin.ext (shift_cancel_left j d)
    rw [heq]; exact hcol j

/-- An order-preserving cyclic `n`-band of length `n` yields Rota's Basis Conjecture at rank `n`. -/
theorem satisfiesRota_of_hasCyclicBand {M : Matroid α} {n : ℕ}
    (hcb : HasCyclicBand M n n) : SatisfiesRota M n :=
  satisfiesRota_of_hasCyclicBandUpToPerm fun B hB =>
    let ⟨f, hrow, hcol⟩ := hcb B hB
    ⟨Equiv.refl (Fin n), f, hrow, hcol⟩

/-- Transfer `HasCyclicBand` along a matroid equivalence `M.mapEquiv e`. -/
theorem hasCyclicBand_mapEquiv {β : Type*} {M : Matroid α} (e : α ≃ β) {r k : ℕ}
    (hcb : HasCyclicBand M r k) : HasCyclicBand (M.mapEquiv e) r k := by
  intro B hB
  let B' : Fin k → Set α := fun i => e.symm '' B i
  have hB' : ∀ i, M.IsBase (B' i) := fun i => Matroid.mapEquiv_isBase_iff.mp (hB i)
  obtain ⟨f, hrow, hcol⟩ := hcb B' hB'
  refine ⟨fun i d => e (f i d), fun i => ⟨e.injective.comp (hrow i).1, ?_⟩, fun j => ?_⟩
  · change Set.range (e ∘ f i) = B i
    rw [Set.range_comp, (hrow i).2]
    ext y; simp [B']
  · rw [Matroid.mapEquiv_isBase_iff]
    have heq : e.symm '' Set.range (fun d : Fin r =>
        e (f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) =
        Set.range (fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext x; simp [e.injective.eq_iff]
    rw [heq]; exact hcol j

/-- Transfer `SatisfiesRota` along a matroid equivalence `M.mapEquiv e`. -/
theorem satisfiesRota_mapEquiv {β : Type*} {M : Matroid α} (e : α ≃ β) {n : ℕ}
    (hR : SatisfiesRota M n) : SatisfiesRota (M.mapEquiv e) n := by
  apply satisfiesRota_of_range
  intro hrank B hB
  have hMrank : M.eRank = n := by
    have h1 : (M.mapEquiv e).eRank = M.eRank := by
      obtain ⟨B0, hB0⟩ := M.exists_isBase
      have hB0' : (M.mapEquiv e).IsBase (e '' B0) := by
        rw [Matroid.mapEquiv_isBase_iff]
        have : e.symm '' (e '' B0) = B0 := by ext x; simp
        rwa [this]
      rw [← hB0'.encard_eq_eRank, ← hB0.encard_eq_eRank, e.injective.encard_image]
    rw [← h1, hrank]
  let B' : Fin n → Set α := fun i => e.symm '' B i
  have hB' : ∀ i, M.IsBase (B' i) := fun i => Matroid.mapEquiv_isBase_iff.mp (hB i)
  obtain ⟨A, hrow, hcol⟩ := hR hMrank B' hB'
  refine ⟨fun i j => e (A i j), fun i => ?_, fun j => ?_⟩
  · change Set.range (e ∘ A i) = B i
    rw [Set.range_comp, (hrow i).2]
    ext y; simp [B']
  · rw [Matroid.mapEquiv_isBase_iff]
    have heq : e.symm '' Set.range (fun i => e (A i j)) = Set.range (fun i => A i j) := by
      ext x; simp [e.injective.eq_iff]
    rw [heq]; exact (hcol j).2

/-- **Simplification / Parallel-Extension Pullback for Cyclic Bands:**
If `π : α → β` maps bases of `M` bijectively onto bases of `N` and reflects bases of `N`
on subsets of `M.E`, then `HasCyclicBand N r k → HasCyclicBand M r k`. -/
theorem hasCyclicBand_pullback {β : Type*} {M : Matroid α} {N : Matroid β} {r k : ℕ}
    (π : α → β) (hN : N.eRank = r)
    (hfwd : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B))
    (hbwd : ∀ S, S ⊆ M.E → Set.InjOn π S → N.IsBase (π '' S) → M.IsBase S)
    (hcb : HasCyclicBand N r k) : HasCyclicBand M r k := by
  classical
  intro B hB
  obtain ⟨g, hgrow, hgcol⟩ := hcb (fun i => π '' B i) (fun i => (hfwd (B i) (hB i)).2)
  have hpick : ∀ (i : Fin k) (d : Fin r), ∃ x ∈ B i, π x = g i d := fun i d => by
    have hmem : g i d ∈ π '' B i := by rw [← (hgrow i).2]; exact ⟨d, rfl⟩
    exact hmem
  choose f hfB hfπ using hpick
  have hinj_row : ∀ i, Function.Injective (f i) := fun i d₁ d₂ hEq =>
    (hgrow i).1 (by rw [← hfπ i d₁, ← hfπ i d₂, hEq])
  refine ⟨f, fun i => ⟨hinj_row i, ?_⟩, fun j => ?_⟩
  · apply subset_antisymm
    · rintro x ⟨d, rfl⟩; exact hfB i d
    · intro x hx
      have hmem : π x ∈ Set.range (g i) := by rw [(hgrow i).2]; exact ⟨x, hx, rfl⟩
      obtain ⟨d, hd⟩ := hmem
      have hEq : f i d = x := (hfwd (B i) (hB i)).1 (hfB i d) hx (by rw [hfπ i d, hd])
      exact ⟨d, hEq⟩
  · let D : Set α := Set.range (fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)
    have hDsub : D ⊆ M.E := by
      rintro _ ⟨d, rfl⟩
      exact (hB _).subset_ground (hfB _ d)
    have hDimg : π '' D = Set.range (fun d : Fin r =>
        g ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext y; simp only [D, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, (hfπ _ d).symm⟩
      · rintro ⟨d, rfl⟩; exact ⟨_, ⟨d, rfl⟩, hfπ _ d⟩
    have hDbase : N.IsBase (π '' D) := hDimg.symm ▸ hgcol j
    have hDcard_le : D.encard ≤ r := by
      have hDu : D = (fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) '' univ := by
        simp [D]
      calc D.encard ≤ (univ : Set (Fin r)).encard := by
            rw [hDu]; exact Set.encard_image_le _ _
        _ = r := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hImgcard : (π '' D).encard = r := hDbase.encard_eq_eRank.trans hN
    have hDcard_eq : (π '' D).encard = D.encard := by
      apply le_antisymm (Set.encard_image_le π D)
      rw [hImgcard]; exact hDcard_le
    have hDfin : D.Finite := Set.finite_range _
    have hDinj : Set.InjOn π D := Set.Finite.injOn_of_encard_image_eq hDfin hDcard_eq
    exact hbwd D hDsub hDinj hDbase

/-- **Simplification / Parallel-Extension Pullback for Rota's Basis Conjecture:** -/
theorem satisfiesRota_pullback {β : Type*} {M : Matroid α} {N : Matroid β} {n : ℕ}
    (π : α → β) (hN : N.eRank = n)
    (hfwd : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B))
    (hbwd : ∀ S, S ⊆ M.E → Set.InjOn π S → N.IsBase (π '' S) → M.IsBase S)
    (hR : SatisfiesRota N n) : SatisfiesRota M n := by
  classical
  apply satisfiesRota_of_range
  intro _ B hB
  obtain ⟨A', hA'row, hA'col⟩ := hR hN (fun i => π '' B i) (fun i => (hfwd (B i) (hB i)).2)
  have hpick : ∀ i j : Fin n, ∃ x ∈ B i, π x = A' i j := fun i j => by
    have hmem : A' i j ∈ π '' B i := by rw [← (hA'row i).2]; exact ⟨j, rfl⟩
    exact hmem
  choose A hAB hAπ using hpick
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · apply subset_antisymm
    · rintro x ⟨j, rfl⟩; exact hAB i j
    · intro x hx
      have hmem : π x ∈ Set.range (A' i) := by rw [(hA'row i).2]; exact ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hEq : A i j = x := (hfwd (B i) (hB i)).1 (hAB i j) hx (by rw [hAπ i j, hj])
      exact ⟨j, hEq⟩
  · let C : Set α := Set.range (fun i => A i j)
    have hCsub : C ⊆ M.E := by rintro _ ⟨i, rfl⟩; exact (hB i).subset_ground (hAB i j)
    have hCimg : π '' C = Set.range (fun i => A' i j) := by
      ext y; simp only [C, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hAπ i j).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hAπ i j⟩
    have hCbase : N.IsBase (π '' C) := hCimg.symm ▸ (hA'col j).2
    have hCcard_le : C.encard ≤ n := by
      have hCu : C = (fun i : Fin n => A i j) '' univ := by simp [C]
      calc C.encard ≤ (univ : Set (Fin n)).encard := by
            rw [hCu]; exact Set.encard_image_le _ _
        _ = n := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hCcard_eq : (π '' C).encard = C.encard := by
      apply le_antisymm (Set.encard_image_le π C)
      rw [hCbase.encard_eq_eRank.trans hN]; exact hCcard_le
    exact hbwd C hCsub (Set.Finite.injOn_of_encard_image_eq (Set.finite_range _) hCcard_eq) hCbase

end Definitions

/-! ### Section 2: Genuine Mathlib Matroid 2-Sum Construction (`twoSum`) -/

section TwoSumConstruction

variable {α₁ α₂ : Type*}

/-- Abstract 2-sum basis predicate on `α₁ ⊕ α₂` (Oxley §7.1):
- Type I:  `Sum.inl ⁻¹' S` is a basis of `M₁` and `insert p₂ (Sum.inr ⁻¹' S)` is a basis of `M₂`;
- Type II: `insert p₁ (Sum.inl ⁻¹' S)` is a basis of `M₁` and `Sum.inr ⁻¹' S` is a basis of `M₂`. -/
def IsTwoSumBase
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    (S : Set (α₁ ⊕ α₂)) : Prop :=
  (IsB₁ {x | Sum.inl x ∈ S} ∧ IsB₂ (insert p₂ {y | Sum.inr y ∈ S})) ∨
  (IsB₁ (insert p₁ {x | Sum.inl x ∈ S}) ∧ IsB₂ {y | Sum.inr y ∈ S})

/-- Ground set of the 2-sum `M₁ ⊕₂ M₂`: `(M₁.E \ {p₁}) ⊔ (M₂.E \ {p₂})`. -/
def twoSumGround (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂) : Set (α₁ ⊕ α₂) :=
  (Sum.inl '' (M₁.E \ {p₁})) ∪ (Sum.inr '' (M₂.E \ {p₂}))

/-- Basis predicate of `twoSum M₁ p₁ M₂ p₂`: subsets of `twoSumGround` satisfying `IsTwoSumBase`. -/
def twoSumIsBasePred (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    (S : Set (α₁ ⊕ α₂)) : Prop :=
  S ⊆ twoSumGround M₁ p₁ M₂ p₂ ∧ IsTwoSumBase M₁.IsBase p₁ M₂.IsBase p₂ S

private lemma notMem_left_of_subset_twoSumGround {M₁ : Matroid α₁} {p₁ : α₁}
    {M₂ : Matroid α₂} {p₂ : α₂} {S : Set (α₁ ⊕ α₂)}
    (hS : S ⊆ twoSumGround M₁ p₁ M₂ p₂) : p₁ ∉ ({x | Sum.inl x ∈ S} : Set α₁) := by
  intro hp
  rcases hS hp with ⟨x, hx, hEq⟩ | ⟨y, _, hEq⟩
  · cases hEq; exact hx.2 rfl
  · cases hEq

private lemma notMem_right_of_subset_twoSumGround {M₁ : Matroid α₁} {p₁ : α₁}
    {M₂ : Matroid α₂} {p₂ : α₂} {S : Set (α₁ ⊕ α₂)}
    (hS : S ⊆ twoSumGround M₁ p₁ M₂ p₂) : p₂ ∉ ({y | Sum.inr y ∈ S} : Set α₂) := by
  intro hp
  rcases hS hp with ⟨x, _, hEq⟩ | ⟨y, hy, hEq⟩
  · cases hEq
  · cases hEq; exact hy.2 rfl

private lemma inl_preimage_insert_inl (S : Set (α₁ ⊕ α₂)) (f : α₁) :
    {x | Sum.inl x ∈ insert (Sum.inl f) S} = insert f {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_insert_inl (S : Set (α₁ ⊕ α₂)) (f : α₁) :
    {y | Sum.inr y ∈ insert (Sum.inl f) S} = {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_diff_inl (S : Set (α₁ ⊕ α₂)) (a : α₁) :
    {x | Sum.inl x ∈ S \ {Sum.inl a}} = {x | Sum.inl x ∈ S} \ {a} := by
  ext x; simp

private lemma inr_preimage_diff_inl (S : Set (α₁ ⊕ α₂)) (a : α₁) :
    {y | Sum.inr y ∈ S \ {Sum.inl a}} = {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_insert_inr (S : Set (α₁ ⊕ α₂)) (g : α₂) :
    {x | Sum.inl x ∈ insert (Sum.inr g) S} = {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_insert_inr (S : Set (α₁ ⊕ α₂)) (g : α₂) :
    {y | Sum.inr y ∈ insert (Sum.inr g) S} = insert g {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_diff_inr (S : Set (α₁ ⊕ α₂)) (c : α₂) :
    {x | Sum.inl x ∈ S \ {Sum.inr c}} = {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_diff_inr (S : Set (α₁ ⊕ α₂)) (c : α₂) :
    {y | Sum.inr y ∈ S \ {Sum.inr c}} = {y | Sum.inr y ∈ S} \ {c} := by
  ext y; simp

private lemma insert_diff_comm_of_ne {γ : Type*} (S : Set γ) {p a f : γ} (hpa : a ≠ p) :
    insert f (insert p S \ {a}) = insert p (insert f (S \ {a})) := by
  ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨rfl | hx, hne⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hx, hne⟩)
  · rintro (rfl | rfl | ⟨hx, hne⟩)
    · exact Or.inr ⟨Or.inl rfl, hpa.symm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr hx, hne⟩

/-- Basis-exchange proof for one side (`e = Sum.inl a`) of `twoSum`. -/
private lemma twoSum_exchange_left {M₁ : Matroid α₁} {p₁ : α₁} {M₂ : Matroid α₂} {p₂ : α₂}
    {B B' : Set (α₁ ⊕ α₂)} (hB : twoSumIsBasePred M₁ p₁ M₂ p₂ B)
    (hB' : twoSumIsBasePred M₁ p₁ M₂ p₂ B') {a : α₁} (ha : Sum.inl a ∈ B \ B') :
    ∃ f ∈ B' \ B, twoSumIsBasePred M₁ p₁ M₂ p₂ (insert f (B \ {Sum.inl a})) := by
  set A : Set α₁ := {x | Sum.inl x ∈ B}
  set C : Set α₂ := {y | Sum.inr y ∈ B}
  set A' : Set α₁ := {x | Sum.inl x ∈ B'}
  set C' : Set α₂ := {y | Sum.inr y ∈ B'}
  have hp₁A : p₁ ∉ A := notMem_left_of_subset_twoSumGround hB.1
  have hp₁A' : p₁ ∉ A' := notMem_left_of_subset_twoSumGround hB'.1
  have hp₂C : p₂ ∉ C := notMem_right_of_subset_twoSumGround hB.1
  have hp₂C' : p₂ ∉ C' := notMem_right_of_subset_twoSumGround hB'.1
  have haA : a ∈ A := ha.1
  have haA' : a ∉ A' := ha.2
  have hap₁ : a ≠ p₁ := fun h => hp₁A (h ▸ haA)
  have hsub_of : ∀ z ∈ B', insert z (B \ {Sum.inl a}) ⊆ twoSumGround M₁ p₁ M₂ p₂ := fun z hz =>
    insert_subset (hB'.1 hz) (sdiff_subset.trans hB.1)
  rcases hB.2 with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · rcases hB'.2 with ⟨hA', _⟩ | ⟨hA', hC'⟩
    · -- Type I / Type I
      obtain ⟨f, ⟨hfA', hfA⟩, hAf⟩ := hA.exchange hA' ⟨haA, haA'⟩
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inl ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
    · -- Type I / Type II
      have ha_diff : a ∈ A \ insert p₁ A' := ⟨haA, by simp [hap₁, haA']⟩
      obtain ⟨f, ⟨hf1, hfA⟩, hAf⟩ := hA.exchange hA' ha_diff
      rcases hf1 with rfl | hfA'
      · -- f = p₁: transfer exchange to M₂!
        have hp₂_diff : p₂ ∈ insert p₂ C \ C' := ⟨mem_insert _ _, hp₂C'⟩
        obtain ⟨g, ⟨hgC', hgC⟩, hCg⟩ := hC.exchange hC' hp₂_diff
        have hgC_not : g ∉ C := fun h => hgC (mem_insert_of_mem p₂ h)
        have hCdiff : insert p₂ C \ {p₂} = C := by
          ext y; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hy, hne⟩; exact absurd rfl hne; exact hy
          · intro hy; exact ⟨Or.inr hy, fun h => hp₂C (h ▸ hy)⟩
        rw [hCdiff] at hCg
        refine ⟨Sum.inr g, ⟨hgC', hgC_not⟩, hsub_of _ hgC', Or.inr ⟨?_, ?_⟩⟩
        · simpa only [inl_preimage_insert_inr, inl_preimage_diff_inl] using hAf
        · simpa only [inr_preimage_insert_inr, inr_preimage_diff_inl] using hCg
      · -- f ∈ A' \ A
        refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inl ⟨?_, ?_⟩⟩
        · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
        · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
  · rcases hB'.2 with ⟨hA', _⟩ | ⟨hA', _⟩
    · -- Type II / Type I
      have ha_diff : a ∈ insert p₁ A \ A' := ⟨mem_insert_of_mem p₁ haA, haA'⟩
      obtain ⟨f, ⟨hfA', hf1⟩, hAf⟩ := hA.exchange hA' ha_diff
      have hfA : f ∉ A := fun h => hf1 (mem_insert_of_mem p₁ h)
      rw [insert_diff_comm_of_ne A hap₁] at hAf
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inr ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
    · -- Type II / Type II
      have ha_diff : a ∈ insert p₁ A \ insert p₁ A' := ⟨mem_insert_of_mem p₁ haA, by simp [hap₁, haA']⟩
      obtain ⟨f, ⟨hf1, hf2⟩, hAf⟩ := hA.exchange hA' ha_diff
      have hfp₁ : f ≠ p₁ := fun h => hf2 (h ▸ mem_insert p₁ A)
      have hfA' : f ∈ A' := hf1.resolve_left hfp₁
      have hfA : f ∉ A := fun h => hf2 (mem_insert_of_mem p₁ h)
      rw [insert_diff_comm_of_ne A hap₁] at hAf
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inr ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC

/-- Full basis-exchange property for `twoSum` (by symmetry between left and right summands). -/
lemma twoSum_exchange (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂) :
    ExchangeProperty (twoSumIsBasePred M₁ p₁ M₂ p₂) := by
  intro B B' hB hB' e he
  rcases e with a | c
  · exact twoSum_exchange_left hB hB' he
  · -- Symmetrically swap `α₁ ⊕ α₂` via `Sum.swap`
    let sw : α₁ ⊕ α₂ → α₂ ⊕ α₁ := Sum.swap
    have hsw_inv : ∀ x, Sum.swap (Sum.swap x : α₂ ⊕ α₁) = x := fun x => by cases x <;> rfl
    have hpred_swap : ∀ S : Set (α₁ ⊕ α₂),
        twoSumIsBasePred M₁ p₁ M₂ p₂ S ↔ twoSumIsBasePred M₂ p₂ M₁ p₁ (sw '' S) := by
      intro S
      have hL : {y | Sum.inl y ∈ sw '' S} = {y | Sum.inr y ∈ S} := by
        ext y; constructor
        · rintro ⟨z, hz, hEq⟩; cases z <;> simp [sw] at hEq; cases hEq; exact hz
        · intro hy; exact ⟨Sum.inr y, hy, rfl⟩
      have hR : {x | Sum.inr x ∈ sw '' S} = {x | Sum.inl x ∈ S} := by
        ext x; constructor
        · rintro ⟨z, hz, hEq⟩; cases z <;> simp [sw] at hEq; cases hEq; exact hz
        · intro hx; exact ⟨Sum.inl x, hx, rfl⟩
      have hsub : S ⊆ twoSumGround M₁ p₁ M₂ p₂ ↔ sw '' S ⊆ twoSumGround M₂ p₂ M₁ p₁ := by
        constructor
        · rintro hS _ ⟨z, hz, rfl⟩
          rcases hS hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · exact Or.inr ⟨x, hx, rfl⟩
          · exact Or.inl ⟨y, hy, rfl⟩
        · intro hS z hz
          rcases hS ⟨z, hz, rfl⟩ with ⟨y, hy, hEq⟩ | ⟨x, hx, hEq⟩
          · cases z <;> simp [sw] at hEq; cases hEq; exact Or.inr ⟨y, hy, rfl⟩
          · cases z <;> simp [sw] at hEq; cases hEq; exact Or.inl ⟨x, hx, rfl⟩
      simp only [twoSumIsBasePred, IsTwoSumBase, hL, hR, hsub]
      tauto
    have hc_mem : Sum.inl c ∈ sw '' B \ sw '' B' := by
      refine ⟨⟨Sum.inr c, he.1, rfl⟩, ?_⟩
      rintro ⟨z, hz, hEq⟩
      cases z <;> simp [sw] at hEq
      cases hEq; exact he.2 hz
    obtain ⟨f', ⟨hfB', hfB⟩, hres⟩ :=
      twoSum_exchange_left ((hpred_swap B).mp hB) ((hpred_swap B').mp hB') hc_mem
    obtain ⟨f, hfB'_orig, rfl⟩ := hfB'
    refine ⟨f, ⟨hfB'_orig, fun h => hfB ⟨f, h, rfl⟩⟩, (hpred_swap _).mpr ?_⟩
    have himg : sw '' insert f (B \ {Sum.inr c}) = insert (sw f) (sw '' B \ {Sum.inl c}) := by
      ext z; simp only [mem_image, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | ⟨hw, hne⟩, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨w, hw, rfl⟩, fun h => hne ?_⟩
          have := congrArg Sum.swap h; simpa [sw] using this
      · rintro (rfl | ⟨⟨w, hw, rfl⟩, hne⟩)
        · exact ⟨f, Or.inl rfl, rfl⟩
        · refine ⟨w, Or.inr ⟨hw, fun h => hne (by rw [h]; rfl)⟩, rfl⟩
    rwa [himg]

/-- Existence of a finite 2-sum base when `M₁, M₂` have finite rank and `p₁, p₂` are
neither loops nor coloops. -/
lemma twoSum_exists_finite_base (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hnc₁ : ¬ M₁.IsColoop p₁) (hp₂ : M₂.IsNonloop p₂) :
    ∃ B, twoSumIsBasePred M₁ p₁ M₂ p₂ B ∧ B.Finite := by
  have hB₁_ex : ∃ B₁, M₁.IsBase B₁ ∧ p₁ ∉ B₁ := by
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hnc₁
    push Not at hnc₁
    exact hnc₁
  obtain ⟨B₁, hB₁, hp₁_not⟩ := hB₁_ex
  obtain ⟨B₂, hB₂, hp₂_mem⟩ := hp₂.exists_mem_isBase
  let B : Set (α₁ ⊕ α₂) := (Sum.inl '' B₁) ∪ (Sum.inr '' (B₂ \ {p₂}))
  have hBsub : B ⊆ twoSumGround M₁ p₁ M₂ p₂ := by
    rintro z (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩)
    · exact Or.inl ⟨x, ⟨hB₁.subset_ground hx, fun h => hp₁_not (h ▸ hx)⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hB₂.subset_ground hy, hne⟩, rfl⟩
  have hL : {x | Sum.inl x ∈ B} = B₁ := by
    ext x; simp [B]
  have hR : insert p₂ {y | Sum.inr y ∈ B} = B₂ := by
    ext y; simp only [B, mem_insert_iff, mem_ofPred_eq, mem_union, mem_image, mem_sdiff,
      mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro (rfl | ⟨_, _, h⟩ | ⟨hy, _⟩)
      · exact hp₂_mem
      · exact False.elim h
      · exact hy
    · intro hy; by_cases h : y = p₂
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hy, h⟩)
  refine ⟨B, ⟨hBsub, Or.inl ⟨hL.symm ▸ hB₁, hR.symm ▸ hB₂⟩⟩, ?_⟩
  exact (hB₁.finite.image _).union ((hB₂.finite.sdiff).image _)

/-- **Canonical Matroid 2-Sum `twoSum M₁ p₁ M₂ p₂` as a Mathlib `Matroid (α₁ ⊕ α₂)`:**
Requires ZERO simplicity assumptions on `M₁` or `M₂` (elements parallel to `p₁` or `p₂` are
explicitly permitted!). -/
def twoSum (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (_hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (_hnc₂ : ¬ M₂.IsColoop p₂) : Matroid (α₁ ⊕ α₂) :=
  Matroid.ofExistsFiniteIsBase
    (twoSumGround M₁ p₁ M₂ p₂)
    (twoSumIsBasePred M₁ p₁ M₂ p₂)
    (twoSum_exists_finite_base M₁ p₁ M₂ p₂ hnc₁ hp₂)
    (twoSum_exchange M₁ p₁ M₂ p₂)
    (fun _ hB => hB.1)

@[simp] lemma twoSum_ground_eq (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).E = twoSumGround M₁ p₁ M₂ p₂ := rfl

@[simp] lemma twoSum_isBase_iff (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂) (B : Set (α₁ ⊕ α₂)) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase B ↔ twoSumIsBasePred M₁ p₁ M₂ p₂ B := Iff.rfl

/-- Exact rank formula for the 2-sum: `rk(M₁ ⊕₂ M₂) = r₁ + r₂ - 1`. -/
theorem eRank_twoSum (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hr₂ : 1 ≤ r₂) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).eRank = (r₁ + r₂ - 1 : ℕ) := by
  have hB₁_ex : ∃ B₁, M₁.IsBase B₁ ∧ p₁ ∉ B₁ := by
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hnc₁; push Not at hnc₁; exact hnc₁
  obtain ⟨B₁, hB₁, hp₁_not⟩ := hB₁_ex
  obtain ⟨B₂, hB₂, hp₂_mem⟩ := hp₂.exists_mem_isBase
  let B : Set (α₁ ⊕ α₂) := (Sum.inl '' B₁) ∪ (Sum.inr '' (B₂ \ {p₂}))
  have hB : (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase B := by
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rintro z (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩)
      · exact Or.inl ⟨x, ⟨hB₁.subset_ground hx, fun h => hp₁_not (h ▸ hx)⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hB₂.subset_ground hy, hne⟩, rfl⟩
    · have hL : {x | Sum.inl x ∈ B} = B₁ := by ext x; simp [B]
      rwa [hL]
    · have hR : insert p₂ {y | Sum.inr y ∈ B} = B₂ := by
        ext y; simp only [B, mem_insert_iff, mem_ofPred_eq, mem_union, mem_image, mem_sdiff,
          mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, exists_eq_right]
        constructor
        · rintro (rfl | ⟨_, _, h⟩ | ⟨hy, _⟩)
          · exact hp₂_mem
          · exact False.elim h
          · exact hy
        · intro hy; by_cases h : y = p₂
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hy, h⟩)
      rwa [hR]
  have hdisj : Disjoint (Sum.inl '' B₁) (Sum.inr '' (B₂ \ {p₂})) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, _, rfl⟩ ⟨y, _, hEq⟩; cases hEq
  have hc₁ : ((Sum.inl : α₁ → α₁ ⊕ α₂) '' B₁).encard = r₁ := by
    rw [Sum.inl_injective.encard_image, hB₁.encard_eq_eRank, h1]
  have hc₂ : (B₂ \ {p₂}).encard = (r₂ - 1 : ℕ) := by
    have hins := Set.encard_insert_of_notMem (a := p₂) (s := B₂ \ {p₂}) (by simp)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₂_mem, hB₂.encard_eq_eRank, h2] at hins
    cases hc : (B₂ \ {p₂}).encard with
    | top => rw [hc] at hins; simp at hins
    | coe m =>
      rw [hc] at hins
      have hm : m + 1 = r₂ := by exact_mod_cast hins.symm
      have : m = r₂ - 1 := by omega
      subst this; rfl
  rw [← hB.encard_eq_eRank, Set.encard_union_eq hdisj, hc₁,
    Sum.inr_injective.encard_image, hc₂]
  norm_cast; omega

end TwoSumConstruction

/-! ### Section 3: Theorem B1 — General-Rank 2-Sum Pinned Cyclic-Band Packing -/

section TheoremB1

/-- **Theorem B1 (General Arbitrary-Subset Form, Warning-Free):**
Given any `r₁, r₂ ≥ 1`, `k ≥ r₁ + r₂ - 1`, any predicate `P : Fin k → Prop` (identifying Type-I
rows vs Type-II rows), a backward cyclic band `f₁` pinned to `p₁` on `¬ P i`, and a forward
cyclic band `f₂` pinned to `p₂` on `P i`, the assembled `k × (r₁ + r₂ - 1)` array `g` satisfies:
1. Every cyclic `(r₁ + r₂ - 1)`-diagonal of `g` satisfies `IsTwoSumBase IsB₁ p₁ IsB₂ p₂`;
2. Every row of `g` is injective;
3. Every Type-I row (`P i`) has exact range `(Sum.inl '' range (f₁ i)) ∪ (Sum.inr '' (range (f₂ i) \ {p₂}))`,
   and every Type-II row (`¬ P i`) has exact range `(Sum.inl '' (range (f₁ i) \ {p₁})) ∪ (Sum.inr '' range (f₂ i))`. -/
theorem two_sum_arbitrary_pinned_packing
    {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k : ℕ}
    (P : Fin k → Prop) [DecidablePred P]
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁)
    (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i))
    (hpin₁ : ∀ i : Fin k, ¬ P i → f₁ i ⟨0, hr₁⟩ = p₁)
    (hpin₂ : ∀ i : Fin k, P i → f₂ i ⟨0, hr₂⟩ = p₂)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ v))) :
    let r := r₁ + r₂ - 1
    let g : Fin k → Fin r → α₁ ⊕ α₂ := fun i d =>
      if hlt : d.val < r₁ - 1 then
        Sum.inl (f₁ i ⟨r₁ - 1 - d.val, Nat.lt_of_le_of_lt (Nat.sub_le (r₁ - 1) d.val) (Nat.sub_lt hr₁ Nat.zero_lt_one)⟩)
      else if _heq : d.val = r₁ - 1 then
        if P i then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
      else
        Sum.inr (f₂ i ⟨d.val - (r₁ - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (Nat.lt_of_lt_of_eq d.isLt (Nat.sub_add_comm hr₁))⟩)
    (∀ s : Fin k,
      IsTwoSumBase IsB₁ p₁ IsB₂ p₂
        (Set.range (fun d : Fin r => g ⟨(s.val + d.val) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ d))) ∧
    (∀ i : Fin k, Function.Injective (g i)) ∧
    (∀ i : Fin k, P i →
      Set.range (g i) =
        (Sum.inl '' Set.range (f₁ i)) ∪ (Sum.inr '' (Set.range (f₂ i) \ {p₂}))) ∧
    (∀ i : Fin k, ¬ P i →
      Set.range (g i) =
        (Sum.inl '' (Set.range (f₁ i) \ {p₁})) ∪ (Sum.inr '' Set.range (f₂ i))) := by
  intro r g
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Every cyclic r-diagonal is a valid 2-sum basis
    intro s
    let j : Fin k := ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩
    let S : Set (α₁ ⊕ α₂) :=
      Set.range (fun d : Fin r => g ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)
    have hmod_sub : ∀ u : Fin r₁, u.val ≥ 1 →
        (s.val + (r₁ - 1 - u.val)) % k = (j.val + k - u.val % k) % k := by
      intro u hu
      have hu_lt : u.val < k := by omega
      rw [Nat.mod_eq_of_lt hu_lt]
      dsimp only [j]
      set a := s.val + (r₁ - 1)
      have hdiv : k * (a / k) + a % k = a := Nat.div_add_mod a k
      have h1 : a + k - u.val = k * (a / k) + (a % k + k - u.val) := by omega
      have h2 : a + k - u.val = (s.val + (r₁ - 1 - u.val)) + k := by omega
      calc (s.val + (r₁ - 1 - u.val)) % k
          = (s.val + (r₁ - 1 - u.val) + k) % k := (Nat.add_mod_right _ k).symm
        _ = (a + k - u.val) % k := by rw [← h2]
        _ = (k * (a / k) + (a % k + k - u.val)) % k := by rw [h1]
        _ = (a % k + k - u.val) % k := Nat.mul_add_mod k (a / k) _
    have hmod_add : ∀ v : Fin r₂,
        (s.val + (r₁ - 1 + v.val)) % k = (j.val + v.val) % k := by
      intro v
      dsimp only [j]
      calc (s.val + (r₁ - 1 + v.val)) % k
          = (s.val + (r₁ - 1) + v.val) % k := by rw [Nat.add_assoc]
        _ = ((s.val + (r₁ - 1)) % k + v.val) % k := (Nat.mod_add_mod (s.val + (r₁ - 1)) k v.val).symm
    have hidx_eq : ∀ d : Fin r, d.val = r₁ - 1 →
        (⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
      intro d hd; exact Fin.ext (by dsimp [j]; rw [hd])
    by_cases hj : P j
    · left
      constructor
      · have hset : {x | Sum.inl x ∈ S} =
            Set.range (fun u : Fin r₁ =>
              f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u) := by
          ext x
          constructor
          · rintro ⟨d, hd⟩
            dsimp only [g] at hd
            by_cases hlt : d.val < r₁ - 1
            · simp only [hlt, ↓reduceDIte] at hd
              cases hd
              let u : Fin r₁ := ⟨r₁ - 1 - d.val, by omega⟩
              refine ⟨u, ?_⟩
              dsimp only
              have hu1 : u.val ≥ 1 := by dsimp [u]; omega
              have hidx := hmod_sub u hu1
              have hd_eq : r₁ - 1 - u.val = d.val := by dsimp [u]; omega
              rw [hd_eq] at hidx
              have hfin : (⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                          ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
              rw [hfin]
            · by_cases heq : d.val = r₁ - 1
              · have hPj : P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                  rw [hidx_eq d heq]; exact hj
                rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_left hPj] at hd
                cases hd
                refine ⟨⟨0, hr₁⟩, ?_⟩
                dsimp only
                have h0 : (j.val + k - 0 % k) % k = j.val := by
                  simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                            ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ :=
                  (Fin.ext h0).trans (hidx_eq d heq).symm
                rw [hfin]
              · simp only [hlt, heq, ↓reduceDIte] at hd
                cases hd
          · rintro ⟨u, rfl⟩
            by_cases hu0 : u.val = 0
            · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩
              dsimp only [g]
              have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
              have h3 : P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ := hj
              simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
              have h0 : (j.val + k - u.val % k) % k = j.val := by
                rw [hu0]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              have hfin1 : (⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext h0.symm
              have hfin2 : (⟨0, hr₁⟩ : Fin r₁) = u := Fin.ext hu0.symm
              rw [hfin1, hfin2]
            · have hu1 : u.val ≥ 1 := by omega
              refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩
              dsimp only [g]
              have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
              simp only [hlt, ↓reduceDIte]
              have hfin1 : (⟨(s.val + (r₁ - 1 - u.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hmod_sub u hu1)
              have hfin2 : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
                Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
        rw [hset]; exact hdiag₁ j
      · have hset : insert p₂ {y | Sum.inr y ∈ S} =
            Set.range (fun v : Fin r₂ =>
              f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v) := by
          ext y
          constructor
          · rintro (rfl | ⟨d, hd⟩)
            · refine ⟨⟨0, hr₂⟩, ?_⟩
              dsimp only
              have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
                Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
              rw [hfin]; exact hpin₂ j hj
            · dsimp only [g] at hd
              by_cases hlt : d.val < r₁ - 1
              · simp only [hlt, ↓reduceDIte] at hd; cases hd
              · by_cases heq : d.val = r₁ - 1
                · have hPj : P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                    rw [hidx_eq d heq]; exact hj
                  rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_left hPj] at hd; cases hd
                · simp only [hlt, heq, ↓reduceDIte] at hd
                  cases hd
                  let v : Fin r₂ := ⟨d.val - (r₁ - 1), by omega⟩
                  refine ⟨v, ?_⟩
                  dsimp only
                  have hidx := hmod_add v
                  have hd_eq : r₁ - 1 + v.val = d.val := by dsimp [v]; omega
                  rw [hd_eq] at hidx
                  have hfin : (⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                              ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
                  rw [hfin]
          · rintro ⟨v, rfl⟩
            by_cases hv0 : v.val = 0
            · left
              have hv_fin : v = ⟨0, hr₂⟩ := Fin.ext hv0
              rw [hv_fin]
              dsimp only
              have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
                Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
              rw [hfin, hpin₂ j hj]
            · right
              refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩
              dsimp only [g]
              have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
              have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hfin1 : (⟨(s.val + (r₁ - 1 + v.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hmod_add v)
              have hfin2 : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
                Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
        rw [hset]; exact hdiag₂ j
    · right
      constructor
      · have hset : insert p₁ {x | Sum.inl x ∈ S} =
            Set.range (fun u : Fin r₁ =>
              f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u) := by
          ext x
          constructor
          · rintro (rfl | ⟨d, hd⟩)
            · refine ⟨⟨0, hr₁⟩, ?_⟩
              dsimp only
              have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
                Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
              rw [hfin]; exact hpin₁ j hj
            · dsimp only [g] at hd
              by_cases hlt : d.val < r₁ - 1
              · simp only [hlt, ↓reduceDIte] at hd
                cases hd
                let u : Fin r₁ := ⟨r₁ - 1 - d.val, by omega⟩
                refine ⟨u, ?_⟩
                dsimp only
                have hu1 : u.val ≥ 1 := by dsimp [u]; omega
                have hidx := hmod_sub u hu1
                have hd_eq : r₁ - 1 - u.val = d.val := by dsimp [u]; omega
                rw [hd_eq] at hidx
                have hfin : (⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                            ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
                rw [hfin]
              · by_cases heq : d.val = r₁ - 1
                · have hPj : ¬ P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                    rw [hidx_eq d heq]; exact hj
                  rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_right hPj] at hd; cases hd
                · simp only [hlt, heq, ↓reduceDIte] at hd; cases hd
          · rintro ⟨u, rfl⟩
            by_cases hu0 : u.val = 0
            · left
              have hu_fin : u = ⟨0, hr₁⟩ := Fin.ext hu0
              rw [hu_fin]
              dsimp only
              have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
                Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
              rw [hfin, hpin₁ j hj]
            · right
              have hu1 : u.val ≥ 1 := by omega
              refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩
              dsimp only [g]
              have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
              simp only [hlt, ↓reduceDIte]
              have hfin1 : (⟨(s.val + (r₁ - 1 - u.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hmod_sub u hu1)
              have hfin2 : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
                Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
        rw [hset]; exact hdiag₁ j
      · have hset : {y | Sum.inr y ∈ S} =
            Set.range (fun v : Fin r₂ =>
              f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v) := by
          ext y
          constructor
          · rintro ⟨d, hd⟩
            dsimp only [g] at hd
            by_cases hlt : d.val < r₁ - 1
            · simp only [hlt, ↓reduceDIte] at hd; cases hd
            · by_cases heq : d.val = r₁ - 1
              · have hPj : ¬ P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                  rw [hidx_eq d heq]; exact hj
                rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_right hPj] at hd
                cases hd
                refine ⟨⟨0, hr₂⟩, ?_⟩
                dsimp only
                have h0 : (j.val + 0) % k = j.val := by simp [Nat.mod_eq_of_lt j.isLt]
                have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                            ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ :=
                  (Fin.ext h0).trans (hidx_eq d heq).symm
                rw [hfin]
              · simp only [hlt, heq, ↓reduceDIte] at hd
                cases hd
                let v : Fin r₂ := ⟨d.val - (r₁ - 1), by omega⟩
                refine ⟨v, ?_⟩
                dsimp only
                have hidx := hmod_add v
                have hd_eq : r₁ - 1 + v.val = d.val := by dsimp [v]; omega
                rw [hd_eq] at hidx
                have hfin : (⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                            ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
                rw [hfin]
          · rintro ⟨v, rfl⟩
            by_cases hv0 : v.val = 0
            · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩
              dsimp only [g]
              have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
              have h3 : ¬ P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ := hj
              simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
              have h0 : (j.val + v.val) % k = j.val := by
                rw [hv0]; simp [Nat.mod_eq_of_lt j.isLt]
              have hfin1 : (⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext h0.symm
              have hfin2 : (⟨0, hr₂⟩ : Fin r₂) = v := Fin.ext hv0.symm
              rw [hfin1, hfin2]
            · refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩
              dsimp only [g]
              have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
              have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hfin1 : (⟨(s.val + (r₁ - 1 + v.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                           ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hmod_add v)
              have hfin2 : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
                Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
        rw [hset]; exact hdiag₂ j
  · -- Part 2: Every row of g is injective (clean case split — ZERO linter warnings!)
    intro i d₁ d₂ hEq
    dsimp only [g] at hEq
    split_ifs at hEq with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals
      first
      | exact Fin.ext (by omega)
      | (have h := congrArg Fin.val (hinj₁ i (Sum.inl.inj hEq)); dsimp at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (hinj₂ i (Sum.inr.inj hEq)); dsimp at h; exact Fin.ext (by omega))
  · -- Part 3: Type-I row range (`P i`)
    intro i hi
    ext z
    constructor
    · rintro ⟨d, rfl⟩
      dsimp only [g]
      split_ifs with hlt heq
      · left; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · left; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · right
        refine ⟨f₂ i ⟨d.val - (r₁ - 1), by omega⟩, ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
        intro hne
        rw [Set.mem_singleton_iff, ← hpin₂ i hi] at hne
        have h := congrArg Fin.val (hinj₂ i hne)
        dsimp at h
        omega
    · rintro (⟨x, ⟨u, rfl⟩, rfl⟩ | ⟨y, ⟨⟨v, rfl⟩, hne⟩, rfl⟩)
      · by_cases hu : u.val = 0
        · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩
          dsimp only [g]
          have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
          have huf : u = ⟨0, hr₁⟩ := Fin.ext hu
          simp only [h1, hi, ↓reduceDIte, ↓reduceIte, huf]
        · refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩
          dsimp only [g]
          have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
      · have hv : v.val ≠ 0 := by
          intro hv0
          apply hne
          have hvf : v = ⟨0, hr₂⟩ := Fin.ext hv0
          rw [hvf, hpin₂ i hi]
          exact Set.mem_singleton p₂
        refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩
        dsimp only [g]
        have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
        have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hfin : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
  · -- Part 4: Type-II row range (`¬ P i`)
    intro i hi
    ext z
    constructor
    · rintro ⟨d, rfl⟩
      dsimp only [g]
      split_ifs with hlt heq
      · left
        refine ⟨f₁ i ⟨r₁ - 1 - d.val, by omega⟩, ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
        intro hne
        rw [Set.mem_singleton_iff, ← hpin₁ i hi] at hne
        have h := congrArg Fin.val (hinj₁ i hne)
        dsimp at h
        omega
      · right; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · right; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro (⟨x, ⟨⟨u, rfl⟩, hne⟩, rfl⟩ | ⟨y, ⟨v, rfl⟩, rfl⟩)
      · have hu : u.val ≠ 0 := by
          intro hu0
          apply hne
          have huf : u = ⟨0, hr₁⟩ := Fin.ext hu0
          rw [huf, hpin₁ i hi]
          exact Set.mem_singleton p₁
        refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩
        dsimp only [g]
        have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
      · by_cases hv : v.val = 0
        · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩
          dsimp only [g]
          have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
          have hvf : v = ⟨0, hr₂⟩ := Fin.ext hv
          simp only [h1, hi, ↓reduceDIte, ↓reduceIte, hvf]
        · refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩
          dsimp only [g]
          have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
          have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hfin : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
            Fin.ext (by dsimp; omega)
          rw [hfin]

/-- **Theorem B1 (Contiguous Form — Pinned Cyclic-Band Packing for 2-Sums):** -/
theorem two_sum_pinned_cyclic_band_packing
    {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k k₁ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁)
    (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i))
    (hpin₁ : ∀ i : Fin k, k₁ ≤ i.val → f₁ i ⟨0, hr₁⟩ = p₁)
    (hpin₂ : ∀ i : Fin k, i.val < k₁ → f₂ i ⟨0, hr₂⟩ = p₂)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v))) :
    let r := r₁ + r₂ - 1
    let g : Fin k → Fin r → α₁ ⊕ α₂ := fun i d =>
      if hlt : d.val < r₁ - 1 then
        Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
      else if _heq : d.val = r₁ - 1 then
        if i.val < k₁ then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
      else
        Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
    (∀ s : Fin k,
      IsTwoSumBase IsB₁ p₁ IsB₂ p₂
        (Set.range (fun d : Fin r => g ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d))) ∧
    (∀ i : Fin k, Function.Injective (g i)) ∧
    (∀ i : Fin k, i.val < k₁ →
      Set.range (g i) =
        (Sum.inl '' Set.range (f₁ i)) ∪ (Sum.inr '' (Set.range (f₂ i) \ {p₂}))) ∧
    (∀ i : Fin k, k₁ ≤ i.val →
      Set.range (g i) =
        (Sum.inl '' (Set.range (f₁ i) \ {p₁})) ∪ (Sum.inr '' Set.range (f₂ i))) := by
  have h := two_sum_arbitrary_pinned_packing IsB₁ p₁ IsB₂ p₂ (fun i : Fin k => i.val < k₁)
    hr₁ hr₂ hk f₁ f₂ hinj₁ hinj₂
    (fun i hnot => hpin₁ i (Nat.le_of_not_lt hnot)) hpin₂ hdiag₁ hdiag₂
  exact ⟨h.1, h.2.1, h.2.2.1, fun i hi => h.2.2.2 i (Nat.not_lt.mpr hi)⟩

private lemma rev_mod_sub_eq {k : ℕ} (j : Fin k) (u : ℕ) (hu : u < k) :
    k - 1 - (j.val + k - u % k) % k = (k - 1 - j.val + u) % k := by
  have hj := j.isLt
  rw [Nat.mod_eq_of_lt hu]
  by_cases h : u ≤ j.val
  · have h1 : (j.val + k - u) % k = j.val - u := by
      rw [show j.val + k - u = (j.val - u) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (j.val + k - u) % k = j.val + k - u := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k - 1 - j.val + u = (u - j.val - 1) + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Order-Preserving 2-Sum Cyclic-Band Packing on Cyclically Contiguous Type-I Arcs:**
Given bases `B : Fin k → Set (α₁ ⊕ α₂)` of `twoSum M₁ p₁ M₂ p₂` whose Type-I bases form a
cyclically contiguous arc `(i.val + k - off % k) % k < k₁`, contiguous pinned cyclic bands
on `M₁` and `M₂` assemble directly into an **order-preserving** cyclic `(r₁ + r₂ - 1)`-band on `B`. -/
theorem twoSum_hasCyclicBand_of_contiguous_arc
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₁ r₁ p₁ k m)
    (hpin₂ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₂ r₂ p₂ k m)
    (B : Fin k → Set (α₁ ⊕ α₂))
    (hB : ∀ i, (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase (B i))
    (off k₁ : ℕ) (hk₁ : k₁ ≤ k)
    (harc : ∀ i : Fin k,
      ((i.val + k - off % k) % k < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})) ∧
      (k₁ ≤ (i.val + k - off % k) % k →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B i}) ∧ M₂.IsBase {y | Sum.inr y ∈ B i})) :
    ∃ g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂,
      (∀ i, Function.Injective (g i) ∧ Set.range (g i) = B i) ∧
      (∀ s : Fin k, (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase
        (Set.range fun d : Fin (r₁ + r₂ - 1) =>
          g ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) := by
  have hk_pos : 0 < k := by omega
  let o := off % k
  have ho_lt : o < k := Nat.mod_lt off hk_pos
  -- Shifted bases `B_sh i = B ((i + o) % k)` have Type-I on `i < k₁` and Type-II on `k₁ ≤ i`
  let sh : Fin k → Fin k := fun i => ⟨(i.val + o) % k, Nat.mod_lt _ hk_pos⟩
  let unsh : Fin k → Fin k := fun i => ⟨(i.val + k - o) % k, Nat.mod_lt _ hk_pos⟩
  have hunsh_sh : ∀ i : Fin k, unsh (sh i) = i := fun i => Fin.ext (by
    dsimp only [unsh, sh]
    exact shift_cancel_left ⟨o, ho_lt⟩ i |> fun h => by
      simpa [Nat.add_comm] using h)
  have hsh_unsh : ∀ i : Fin k, sh (unsh i) = i := fun i => Fin.ext (by
    dsimp only [sh, unsh]
    have hi := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases h : o ≤ i.val
    · have : i.val + k - o + o = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have : i.val + k - o + o = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  let Bsh : Fin k → Set (α₁ ⊕ α₂) := fun i => B (sh i)
  have hBsh_type : ∀ i : Fin k,
      (i.val < k₁ → M₁.IsBase {x | Sum.inl x ∈ Bsh i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ Bsh i})) ∧
      (k₁ ≤ i.val → M₁.IsBase (insert p₁ {x | Sum.inl x ∈ Bsh i}) ∧ M₂.IsBase {y | Sum.inr y ∈ Bsh i}) := by
    intro i
    have hidx : ((sh i).val + k - off % k) % k = i.val := congrArg Fin.val (hunsh_sh i)
    simpa only [Bsh, hidx] using harc (sh i)
  -- Build M₁ backward band via row reversal `rev t = k - 1 - t`
  let rev : Fin k → Fin k := fun t => ⟨k - 1 - t.val, by omega⟩
  have hrev_rev : ∀ t : Fin k, rev (rev t) = t := fun t => Fin.ext (by dsimp [rev]; omega)
  let B₁_rev : Fin k → Set α₁ := fun t =>
    if (rev t).val < k₁ then {x | Sum.inl x ∈ Bsh (rev t)} else insert p₁ {x | Sum.inl x ∈ Bsh (rev t)}
  have hB₁_rev_base : ∀ t, M₁.IsBase (B₁_rev t) := fun t => by
    dsimp only [B₁_rev]
    split_ifs with hlt
    · exact ((hBsh_type (rev t)).1 hlt).1
    · exact ((hBsh_type (rev t)).2 (Nat.le_of_not_lt hlt)).1
  have hB₁_rev_pin : ∀ t : Fin k, t.val < k - k₁ → p₁ ∈ B₁_rev t := fun t ht => by
    have hnot : ¬ (rev t).val < k₁ := by dsimp [rev]; omega
    simp [B₁_rev, hnot]
  obtain ⟨f₁_rev, hf₁_row, hf₁_pin, hf₁_diag⟩ :=
    hpin₁ (k - k₁) (by omega) B₁_rev hB₁_rev_base hB₁_rev_pin
  let f₁ : Fin k → Fin r₁ → α₁ := fun i u => f₁_rev (rev i) u
  have hf₁_inj : ∀ i, Function.Injective (f₁ i) := fun i => (hf₁_row (rev i)).1
  have hf₁_p : ∀ i : Fin k, k₁ ≤ i.val → f₁ i ⟨0, hr₁⟩ = p₁ := fun i hi =>
    hf₁_pin hr₁ (rev i) (by dsimp [rev]; omega)
  have hf₁_bwd : ∀ j : Fin k, M₁.IsBase (Set.range (fun u : Fin r₁ =>
      f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u)) := by
    intro j
    have heq : Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u) =
        Set.range (fun u : Fin r₁ =>
          f₁_rev ⟨((rev j).val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) := by
      congr 1; funext u
      dsimp only [f₁]
      congr 1; apply Fin.ext
      dsimp only [rev]
      exact rev_mod_sub_eq j u.val (by omega)
    rw [heq]; exact hf₁_diag (rev j)
  -- Build M₂ forward band
  let B₂_sh : Fin k → Set α₂ := fun i =>
    if i.val < k₁ then insert p₂ {y | Sum.inr y ∈ Bsh i} else {y | Sum.inr y ∈ Bsh i}
  have hB₂_sh_base : ∀ i, M₂.IsBase (B₂_sh i) := fun i => by
    dsimp only [B₂_sh]
    split_ifs with hlt
    · exact ((hBsh_type i).1 hlt).2
    · exact ((hBsh_type i).2 (Nat.le_of_not_lt hlt)).2
  have hB₂_sh_pin : ∀ i : Fin k, i.val < k₁ → p₂ ∈ B₂_sh i := fun i hi => by
    simp [B₂_sh, hi]
  obtain ⟨f₂, hf₂_row, hf₂_pin, hf₂_diag⟩ :=
    hpin₂ k₁ hk₁ B₂_sh hB₂_sh_base hB₂_sh_pin
  -- Apply Theorem B1 on shifted rows
  have hpack := two_sum_pinned_cyclic_band_packing
    M₁.IsBase p₁ M₂.IsBase p₂ hr₁ hr₂ hk f₁ f₂
    hf₁_inj (fun i => (hf₂_row i).1) hf₁_p (fun i hi => hf₂_pin hr₂ i hi) hf₁_bwd hf₂_diag
  let gsh : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d =>
    if hlt : d.val < r₁ - 1 then
      Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
    else if heq : d.val = r₁ - 1 then
      if i.val < k₁ then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
    else
      Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
  have hgsh_row : ∀ i : Fin k, Set.range (gsh i) = Bsh i := by
    intro i
    have hsub := (hB (sh i)).1
    have hp₁_not := notMem_left_of_subset_twoSumGround hsub
    have hp₂_not := notMem_right_of_subset_twoSumGround hsub
    by_cases hi : i.val < k₁
    · rw [hpack.2.2.1 i hi]
      have h1 : Set.range (f₁ i) = {x | Sum.inl x ∈ Bsh i} := by
        change Set.range (f₁_rev (rev i)) = _
        rw [(hf₁_row (rev i)).2]; simp [B₁_rev, hrev_rev, hi]
      have h2 : Set.range (f₂ i) \ {p₂} = {y | Sum.inr y ∈ Bsh i} := by
        rw [(hf₂_row i).2]; simp only [B₂_sh, hi, ↓reduceIte]
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hy, hne⟩; exact absurd rfl hne; exact hy
        · intro hy; exact ⟨Or.inr hy, fun h => hp₂_not (h ▸ hy)⟩
      rw [h1, h2]
      ext z; cases z <;> simp
    · have hi_ge : k₁ ≤ i.val := Nat.le_of_not_lt hi
      rw [hpack.2.2.2 i hi_ge]
      have h1 : Set.range (f₁ i) \ {p₁} = {x | Sum.inl x ∈ Bsh i} := by
        change Set.range (f₁_rev (rev i)) \ {p₁} = _
        rw [(hf₁_row (rev i)).2]; simp only [B₁_rev, hrev_rev, hi, ↓reduceIte]
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩; exact absurd rfl hne; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hp₁_not (h ▸ hx)⟩
      have h2 : Set.range (f₂ i) = {y | Sum.inr y ∈ Bsh i} := by
        rw [(hf₂_row i).2]; simp [B₂_sh, hi]
      rw [h1, h2]
      ext z; cases z <;> simp
  -- Unshift rows back to original ordering: `g i d = gsh (unsh i) d`
  let g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d => gsh (unsh i) d
  have hgrow : ∀ i, Set.range (g i) = B i := fun i => by
    change Set.range (gsh (unsh i)) = B i
    rw [hgsh_row (unsh i)]
    simp [Bsh, hsh_unsh]
  refine ⟨g, fun i => ⟨hpack.2.1 (unsh i), hgrow i⟩, fun s => ?_⟩
  have hdiag_eq : Set.range (fun d : Fin (r₁ + r₂ - 1) =>
      g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
      Set.range (fun d : Fin (r₁ + r₂ - 1) =>
        gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
    congr 1; funext d
    dsimp only [g]
    congr 1; apply Fin.ext
    dsimp only [unsh]
    have hs := s.isLt
    rw [Nat.mod_add_mod]
    have h1 : ((s.val + d.val) % k + k - o) % k = (s.val + d.val + k - o) % k := by
      have hlt_o : o < k := ho_lt
      have hdiv : (s.val + d.val) = k * ((s.val + d.val) / k) + (s.val + d.val) % k :=
        (Nat.div_add_mod (s.val + d.val) k).symm
      have hsub : s.val + d.val + k - o = k * ((s.val + d.val) / k) + ((s.val + d.val) % k + k - o) := by
        omega
      rw [hsub, Nat.mul_add_mod]
    rw [h1, show s.val + d.val + k - o = s.val + k - o + d.val by omega]
  rw [hdiag_eq, twoSum_isBase_iff]
  refine ⟨?_, hpack.1 (unsh s)⟩
  rintro _ ⟨d, rfl⟩
  have hmem : gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d ∈
      Set.range (gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩) := ⟨d, rfl⟩
  rw [hgsh_row] at hmem
  exact (hB _).1 hmem

/-- **Order-Preserving 2-Sum Cyclic Band from Arbitrary-Subset Pinned Bands:** -/
theorem twoSum_hasCyclicBand_of_arbitrary_pinned
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M₁ r₁ p₁ k P)
    (hpin₂ : ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M₂ r₂ p₂ k P) :
    HasCyclicBand (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k := by
  classical
  intro B hB
  have hk_pos : 0 < k := by omega
  let P : Fin k → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})
  have hnotP : ∀ i, ¬ P i →
      M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B i}) ∧ M₂.IsBase {y | Sum.inr y ∈ B i} :=
    fun i hnot => (hB i).2.resolve_left hnot
  let rev : Fin k → Fin k := fun t => ⟨k - 1 - t.val, by omega⟩
  have hrev_rev : ∀ t : Fin k, rev (rev t) = t := fun t => Fin.ext (by dsimp [rev]; omega)
  let B₁_rev : Fin k → Set α₁ := fun t =>
    if P (rev t) then {x | Sum.inl x ∈ B (rev t)} else insert p₁ {x | Sum.inl x ∈ B (rev t)}
  have hB₁_base : ∀ t, M₁.IsBase (B₁_rev t) := fun t => by
    dsimp only [B₁_rev]; split_ifs with hP
    · exact hP.1
    · exact (hnotP (rev t) hP).1
  obtain ⟨f₁_rev, hf₁_row, hf₁_pin, hf₁_diag⟩ :=
    hpin₁ (fun t => ¬ P (rev t)) B₁_rev hB₁_base (fun t ht => by simp [B₁_rev, ht])
  let f₁ : Fin k → Fin r₁ → α₁ := fun i u => f₁_rev (rev i) u
  have hf₁_bwd : ∀ j : Fin k, M₁.IsBase (Set.range (fun u : Fin r₁ =>
      f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u)) := by
    intro j
    have heq : Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u) =
        Set.range (fun u : Fin r₁ =>
          f₁_rev ⟨((rev j).val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) := by
      congr 1; funext u; dsimp only [f₁]; congr 1; apply Fin.ext
      dsimp only [rev]; exact rev_mod_sub_eq j u.val (by omega)
    rw [heq]; exact hf₁_diag (rev j)
  let B₂ : Fin k → Set α₂ := fun i =>
    if P i then insert p₂ {y | Sum.inr y ∈ B i} else {y | Sum.inr y ∈ B i}
  have hB₂_base : ∀ i, M₂.IsBase (B₂ i) := fun i => by
    dsimp only [B₂]; split_ifs with hP
    · exact hP.2
    · exact (hnotP i hP).2
  obtain ⟨f₂, hf₂_row, hf₂_pin, hf₂_diag⟩ :=
    hpin₂ P B₂ hB₂_base (fun i hi => by simp [B₂, hi])
  have hpack := two_sum_arbitrary_pinned_packing
    M₁.IsBase p₁ M₂.IsBase p₂ P hr₁ hr₂ hk f₁ f₂
    (fun i => (hf₁_row (rev i)).1) (fun i => (hf₂_row i).1)
    (fun i hi => hf₁_pin hr₁ (rev i) (by dsimp only; rwa [hrev_rev]))
    (fun i hi => hf₂_pin hr₂ i hi) hf₁_bwd hf₂_diag
  let g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d =>
    if hlt : d.val < r₁ - 1 then
      Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
    else if heq : d.val = r₁ - 1 then
      if P i then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
    else
      Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
  have hgrow : ∀ i, Set.range (g i) = B i := by
    intro i
    have hp₁_not := notMem_left_of_subset_twoSumGround (hB i).1
    have hp₂_not := notMem_right_of_subset_twoSumGround (hB i).1
    by_cases hi : P i
    · rw [hpack.2.2.1 i hi]
      have h1 : Set.range (f₁ i) = {x | Sum.inl x ∈ B i} := by
        change Set.range (f₁_rev (rev i)) = _; rw [(hf₁_row (rev i)).2]
        simp [B₁_rev, hrev_rev, hi]
      have h2 : Set.range (f₂ i) \ {p₂} = {y | Sum.inr y ∈ B i} := by
        rw [(hf₂_row i).2]; simp only [B₂, hi, ↓reduceIte]
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hy, hne⟩; exact absurd rfl hne; exact hy
        · intro hy; exact ⟨Or.inr hy, fun h => hp₂_not (h ▸ hy)⟩
      rw [h1, h2]; ext z; cases z <;> simp
    · rw [hpack.2.2.2 i hi]
      have h1 : Set.range (f₁ i) \ {p₁} = {x | Sum.inl x ∈ B i} := by
        change Set.range (f₁_rev (rev i)) \ {p₁} = _; rw [(hf₁_row (rev i)).2]
        simp only [B₁_rev, hrev_rev, hi, ↓reduceIte]
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩; exact absurd rfl hne; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hp₁_not (h ▸ hx)⟩
      have h2 : Set.range (f₂ i) = {y | Sum.inr y ∈ B i} := by
        rw [(hf₂_row i).2]; simp [B₂, hi]
      rw [h1, h2]; ext z; cases z <;> simp
  refine ⟨g, fun i => ⟨hpack.2.1 i, hgrow i⟩, fun s => ?_⟩
  refine ⟨?_, hpack.1 s⟩
  rintro _ ⟨d, rfl⟩
  have hmem : g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d ∈
      Set.range (g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩) := ⟨d, rfl⟩
  rw [hgrow] at hmem
  exact (hB _).1 hmem

/-- Sorting helper: for any predicate `P : Fin k → Prop`, there is a permutation `σ` of `Fin k`
and `k₁ ≤ k` such that `P (σ i) ↔ i.val < k₁`. -/
lemma exists_perm_contiguous_one {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    ∃ (σ : Equiv.Perm (Fin k)) (k₁ : ℕ), k₁ ≤ k ∧ ∀ i : Fin k, P (σ i) ↔ i.val < k₁ := by
  let key : Fin k → ℕ := fun i => if P i then 0 else 1
  let σ : Equiv.Perm (Fin k) := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  let S : Finset (Fin k) := Finset.univ.filter (fun i => P (σ i))
  refine ⟨σ, S.card, S.card_le_univ.trans (by simp), fun i => ?_⟩
  have hdown : ∀ a b : Fin k, P (σ b) → a ≤ b → P (σ a) := by
    intro a b hb hab
    have hle : key (σ a) ≤ key (σ b) := hmono hab
    have hkb : key (σ b) = 0 := by simp [key, hb]
    rw [hkb] at hle
    by_contra ha
    have hka : key (σ a) = 1 := by simp [key, ha]
    omega
  have hS_eq : S = Finset.univ.filter (fun j : Fin k => j.val < S.card) := by
    by_cases hE : S = ∅
    · rw [hE]; ext j; simp
    · have hS_down : ∀ a b : Fin k, b ∈ S → a ≤ b → a ∈ S := fun a b hb hab =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown a b (Finset.mem_filter.mp hb).2 hab⟩
      have hcard_lt : ∀ j : Fin k, j ∈ S → j.val < S.card := by
        intro j hj
        have hsub : Finset.univ.filter (fun a : Fin k => a.val ≤ j.val) ⊆ S := fun a ha =>
          hS_down a j hj (Finset.mem_filter.mp ha).2
        have hc : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).card = j.val + 1 := by
          have hinj : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).image Fin.val =
              Finset.range (j.val + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; omega
            · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        have := Finset.card_le_card hsub
        omega
      apply Finset.eq_of_subset_of_card_le
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_lt j hj⟩
      · have hc2 : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).card = S.card := by
          have hS_le : S.card ≤ k := S.card_le_univ.trans (by simp)
          have hinj : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).image Fin.val =
              Finset.range S.card := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        rw [hc2]
  have hmem : i ∈ S ↔ i.val < S.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa [S] using hmem

/-- **Venn-4 Simultaneous Contiguity Lemma:**
For ANY two predicates `P₁, P₂ : Fin k → Prop`, there is a single permutation `σ` of `Fin k`
making BOTH `P₁ ∘ σ` AND `P₂ ∘ σ` contiguous intervals:
- `P₁ (σ i) ↔ i.val < c₁` (arc starting at `0`, length `c₁`),
- `P₂ (σ i) ↔ off₂ ≤ i.val ∧ i.val < off₂ + c₂` (arc starting at `off₂`, length `c₂`)! -/
lemma exists_perm_contiguous_two {k : ℕ} (P₁ P₂ : Fin k → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    ∃ (σ : Equiv.Perm (Fin k)) (c₁ off₂ c₂ : ℕ),
      c₁ ≤ k ∧ off₂ + c₂ ≤ k ∧
      (∀ i : Fin k, P₁ (σ i) ↔ i.val < c₁) ∧
      (∀ i : Fin k, P₂ (σ i) ↔ (i.val + k - off₂ % k) % k < c₂) := by
  -- 4-bucket Venn order: (T,F) -> 0, (T,T) -> 1, (F,T) -> 2, (F,F) -> 3
  let bkt : Fin k → ℕ := fun i =>
    if P₁ i then (if P₂ i then 1 else 0) else (if P₂ i then 2 else 3)
  let σ : Equiv.Perm (Fin k) := Tuple.sort bkt
  have hmono : Monotone (bkt ∘ σ) := Tuple.monotone_sort bkt
  -- Helper: any down-closed prefix `bkt (σ i) < t` equals `{i | i.val < card}`
  have hprefix : ∀ t : ℕ,
      let S := Finset.univ.filter (fun i : Fin k => bkt (σ i) < t)
      S.card ≤ k ∧ ∀ i : Fin k, bkt (σ i) < t ↔ i.val < S.card := by
    intro t S
    have hdown : ∀ a b : Fin k, bkt (σ b) < t → a ≤ b → bkt (σ a) < t :=
      fun a b hb hab => lt_of_le_of_lt (hmono hab) hb
    have hle_k : S.card ≤ k := S.card_le_univ.trans (by simp)
    have hS_eq : S = Finset.univ.filter (fun j : Fin k => j.val < S.card) := by
      have hcard_lt : ∀ j : Fin k, j ∈ S → j.val < S.card := by
        intro j hj
        have hsub : Finset.univ.filter (fun a : Fin k => a.val ≤ j.val) ⊆ S := fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown a j (Finset.mem_filter.mp hj).2
            (Finset.mem_filter.mp ha).2⟩
        have hc : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).card = j.val + 1 := by
          have hinj : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).image Fin.val =
              Finset.range (j.val + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; omega
            · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        have := Finset.card_le_card hsub
        omega
      apply Finset.eq_of_subset_of_card_le
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_lt j hj⟩
      · have hc2 : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).card = S.card := by
          have hinj : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).image Fin.val =
              Finset.range S.card := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        rw [hc2]
    refine ⟨hle_k, fun i => ?_⟩
    have hmem : i ∈ S ↔ i.val < S.card := by
      conv_lhs => rw [hS_eq]
      simp
    simpa [S] using hmem
  obtain ⟨hn0_le, hn0_iff⟩ := hprefix 1
  obtain ⟨hn1_le, hn1_iff⟩ := hprefix 2
  obtain ⟨hn2_le, hn2_iff⟩ := hprefix 3
  set n0 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 1)).card
  set n1 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 2)).card
  set n2 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 3)).card
  have hn0_le_n2 : n0 ≤ n2 :=
    Finset.card_le_card (fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  refine ⟨σ, n1, n0, n2 - n0, hn1_le, by omega, fun i => ?_, fun i => ?_⟩
  · -- P₁ (σ i) ↔ bkt (σ i) < 2 ↔ i.val < n1
    rw [← hn1_iff i]
    dsimp only [bkt]
    by_cases h1 : P₁ (σ i) <;> by_cases h2 : P₂ (σ i) <;> simp [h1, h2]
  · -- P₂ (σ i) ↔ n0 ≤ i.val ∧ i.val < n2 ↔ (i.val + k - n0 % k) % k < n2 - n0
    have hP2 : P₂ (σ i) ↔ n0 ≤ i.val ∧ i.val < n2 := by
      have hiff : P₂ (σ i) ↔ ¬ (bkt (σ i) < 1) ∧ bkt (σ i) < 3 := by
        dsimp only [bkt]
        by_cases h1 : P₁ (σ i) <;> by_cases h2 : P₂ (σ i) <;> simp [h1, h2]
      rw [hiff, hn0_iff i, hn2_iff i, not_lt]
    rw [hP2]
    have hi := i.isLt
    by_cases hk0 : k = 0
    · omega
    by_cases hn0_eq : n0 = k
    · have : n2 = k := by omega
      have hmod0 : n0 % k = 0 := by rw [hn0_eq, Nat.mod_self]
      rw [hmod0]; simp [hn0_eq, ‹n2 = k›]
    · have hn0_lt : n0 < k := by omega
      rw [Nat.mod_eq_of_lt hn0_lt]
      by_cases hge : n0 ≤ i.val
      · have hmod : (i.val + k - n0) % k = i.val - n0 := by
          rw [show i.val + k - n0 = (i.val - n0) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : (i.val + k - n0) % k = i.val + k - n0 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega

/-- **Unordered Cyclic-Band Packing for Any 2-Sum `twoSum M₁ p₁ M₂ p₂`:** -/
theorem twoSum_hasCyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₁ r₁ p₁ k m)
    (hpin₂ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₂ r₂ p₂ k m) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k := by
  classical
  intro B hB
  let P : Fin k → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})
  obtain ⟨σ, k₁, hk₁, hσ⟩ := exists_perm_contiguous_one P
  have harc : ∀ i : Fin k,
      ((i.val + k - 0 % k) % k < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ B (σ i)} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B (σ i)})) ∧
      (k₁ ≤ (i.val + k - 0 % k) % k →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B (σ i)}) ∧ M₂.IsBase {y | Sum.inr y ∈ B (σ i)}) := by
    intro i
    have hm : (i.val + k - 0 % k) % k = i.val := by
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    refine ⟨fun hlt => (hσ i).mpr hlt, fun hge => ?_⟩
    have hnot : ¬ P (σ i) := fun hp => Nat.not_lt.mpr hge ((hσ i).mp hp)
    exact (hB (σ i)).2.resolve_left hnot
  obtain ⟨g, hgrow, hgcol⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
      hpin₁ hpin₂ (fun i => B (σ i)) (fun i => hB (σ i)) 0 k₁ hk₁ harc
  exact ⟨σ, g, hgrow, hgcol⟩

/-- **Rota's Basis Conjecture for Any 2-Sum of Contiguous-Pinned-Cyclic-Band Matroids:** -/
theorem twoSum_satisfiesRota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hpin₁ : ∀ m ≤ r₁ + r₂ - 1, HasContiguousPinnedCyclicBand M₁ r₁ p₁ (r₁ + r₂ - 1) m)
    (hpin₂ : ∀ m ≤ r₁ + r₂ - 1, HasContiguousPinnedCyclicBand M₂ r₂ p₂ (r₁ + r₂ - 1) m) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ le_rfl hpin₁ hpin₂)

end TheoremB1

/-! ### Section 4: Direct-Sum Lifting Theorems (Arbitrary `Matroid.sigma`, `disjointSum`, `sum`, & Venn-4 Two-Sum Direct Sums) -/

section DirectSumLifting

/-- Rank additivity for disjoint sums of two matroids. -/
theorem eRank_disjointSum {α : Type*} (M₁ M₂ : Matroid α) (hdisj : Disjoint M₁.E M₂.E) :
    (M₁.disjointSum M₂ hdisj).eRank = M₁.eRank + M₂.eRank := by
  obtain ⟨B, hB⟩ := (M₁.disjointSum M₂ hdisj).exists_isBase
  obtain ⟨B₁, B₂, hB₁, hB₂, hd, rfl⟩ := hB.eq_union_image_of_disjointSum
  rw [← hB.encard_eq_eRank, ← hB₁.encard_eq_eRank, ← hB₂.encard_eq_eRank,
    Set.encard_union_eq hd]

/-- Rank additivity for `Matroid.sum`. -/
theorem eRank_sum {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).eRank = M₁.eRank + M₂.eRank := by
  obtain ⟨B₁, hB₁⟩ := M₁.exists_isBase
  obtain ⟨B₂, hB₂⟩ := M₂.exists_isBase
  let B : Set (α ⊕ β) := (Sum.inl '' B₁) ∪ (Sum.inr '' B₂)
  have hB : (M₁.sum M₂).IsBase B := by
    rw [Matroid.sum_isBase_iff]
    constructor
    · have : Sum.inl ⁻¹' B = B₁ := by ext x; simp [B]
      rwa [this]
    · have : Sum.inr ⁻¹' B = B₂ := by ext y; simp [B]
      rwa [this]
  have hd : Disjoint (Sum.inl '' B₁) (Sum.inr '' B₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [← hB.encard_eq_eRank, Set.encard_union_eq hd,
    Sum.inl_injective.encard_image, Sum.inr_injective.encard_image,
    hB₁.encard_eq_eRank, hB₂.encard_eq_eRank]

/-- Rank additivity for finite indexed direct sums (`Matroid.sigma`). -/
theorem eRank_sigma {t : ℕ} {α : Fin t → Type*} (M : (s : Fin t) → Matroid (α s)) :
    (Matroid.sigma M).eRank = ∑ s : Fin t, (M s).eRank := by
  obtain ⟨B, hB⟩ := (Matroid.sigma M).exists_isBase
  have hBs : ∀ s, (M s).IsBase (Sigma.mk s ⁻¹' B) := (Matroid.sigma_isBase_iff).mp hB
  have hB_eq : B = ⋃ s : Fin t, Sigma.mk s '' (Sigma.mk s ⁻¹' B) := by
    ext ⟨s, a⟩
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · intro h; exact ⟨s, a, h, rfl⟩
    · rintro ⟨s', a', h, heq⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, ha⟩
      simpa [eq_of_heq ha] using h
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin t))
      (fun s => Sigma.mk s '' (Sigma.mk s ⁻¹' B)) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨s, a⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩
    have e1 := (Sigma.mk.inj_iff.mp h1).1
    have e2 := (Sigma.mk.inj_iff.mp h2).1
    exact hne (e1.trans e2.symm)
  have hsum : ∀ (S : Finset (Fin t)),
      (⋃ s ∈ S, Sigma.mk s '' (Sigma.mk s ⁻¹' B)).encard = ∑ s ∈ S, (M s).eRank := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq, ih,
        Function.Injective.encard_image (fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp h).2),
        (hBs a).encard_eq_eRank]
      rw [Set.disjoint_iUnion₂_right]
      intro s hs
      exact hdisj (Set.mem_univ a) (Set.mem_univ s) (fun h => ha (h ▸ hs))
  have hB_bi : B = ⋃ s ∈ (Finset.univ : Finset (Fin t)), Sigma.mk s '' (Sigma.mk s ⁻¹' B) := by
    simpa using hB_eq
  rw [← hB.encard_eq_eRank, hB_bi]
  exact hsum Finset.univ

-- Prefix-sum block decoder on `Fin (∑ s, r s)`
private def prefixSum : ∀ {t : ℕ}, (Fin t → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, r => r 0 + prefixSum (fun s => r s.succ)

private def prefixOff : ∀ {t : ℕ}, (Fin t → ℕ) → Fin t → ℕ
  | 0, _, s => Fin.elim0 s
  | _ + 1, r, s => Fin.cases 0 (fun s' => r 0 + prefixOff (fun u => r u.succ) s') s

private lemma prefixOff_add_lt : ∀ {t : ℕ} (r : Fin t → ℕ) (s : Fin t) (d : Fin (r s)),
    prefixOff r s + d.val < prefixSum r
  | 0, _, s, _ => Fin.elim0 s
  | _ + 1, r, s, d => by
    refine Fin.cases ?_ ?_ s d
    · intro d; simp only [prefixOff, prefixSum, Fin.cases_zero, Nat.zero_add]
      exact Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right _ _)
    · intro s' d; simp only [prefixOff, prefixSum, Fin.cases_succ, Nat.add_assoc]
      exact Nat.add_lt_add_left (prefixOff_add_lt (fun u => r u.succ) s' d) _

private lemma prefixSum_eq_finset_sum : ∀ {t : ℕ} (r : Fin t → ℕ), prefixSum r = ∑ s, r s
  | 0, _ => by simp [prefixSum]
  | _ + 1, r => by
    simp only [prefixSum, Fin.sum_univ_succ]
    rw [prefixSum_eq_finset_sum (fun u => r u.succ)]

private def decodeBlock : ∀ {t : ℕ} (r : Fin t → ℕ), Fin (prefixSum r) →
    (s : Fin t) × Fin (r s)
  | 0, _, k => Fin.elim0 k
  | _ + 1, r, k =>
    if h : k.val < r 0 then ⟨0, ⟨k.val, h⟩⟩
    else
      let res := decodeBlock (fun u => r u.succ) ⟨k.val - r 0, by
        have hk := k.isLt; simp only [prefixSum] at hk; omega⟩
      ⟨res.1.succ, res.2⟩

private lemma encode_decode : ∀ {t : ℕ} (r : Fin t → ℕ) (k : Fin (prefixSum r)),
    prefixOff r (decodeBlock r k).1 + (decodeBlock r k).2.val = k.val
  | 0, _, k => Fin.elim0 k
  | _ + 1, r, k => by
    by_cases h : k.val < r 0
    · have hd : decodeBlock r k = ⟨0, ⟨k.val, h⟩⟩ := by simp only [decodeBlock, dite_eq_left h]
      rw [hd]; simp [prefixOff]
    · set k' : Fin (prefixSum (fun u => r u.succ)) :=
        ⟨k.val - r 0, by have hk := k.isLt; simp only [prefixSum] at hk; omega⟩
      have hd : decodeBlock r k =
          ⟨(decodeBlock (fun u => r u.succ) k').1.succ,
           (decodeBlock (fun u => r u.succ) k').2⟩ := by
        simp only [decodeBlock, dite_eq_right h]; rfl
      rw [hd]; simp only [prefixOff, Fin.cases_succ, Nat.add_assoc]
      have ih := encode_decode (fun u => r u.succ) k'
      rw [ih]; dsimp only [k']; omega

private lemma decode_encode : ∀ {t : ℕ} (r : Fin t → ℕ) (s : Fin t) (d : Fin (r s)),
    decodeBlock r ⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩ = ⟨s, d⟩
  | 0, _, s, _ => Fin.elim0 s
  | _ + 1, r, s, d => by
    refine Fin.cases ?_ ?_ s d
    · intro d
      have hlt : prefixOff r 0 + d.val < r 0 := by simp [prefixOff, d.isLt]
      dsimp only [decodeBlock]; rw [dite_eq_left hlt]
      simp [prefixOff]
    · intro s' d
      have hnot : ¬ (prefixOff r s'.succ + d.val < r 0) := by
        simp only [prefixOff, Fin.cases_succ]; omega
      dsimp only [decodeBlock]; rw [dite_eq_right hnot]
      have hsub : prefixOff r s'.succ + d.val - r 0 = prefixOff (fun u => r u.succ) s' + d.val := by
        simp only [prefixOff, Fin.cases_succ]; omega
      have ih := decode_encode (fun u => r u.succ) s' d
      have hfin : (⟨prefixOff r s'.succ + d.val - r 0, by
          have hk := prefixOff_add_lt r s'.succ d; simp only [prefixSum] at hk; omega⟩ :
          Fin (prefixSum (fun u => r u.succ))) =
          ⟨prefixOff (fun u => r u.succ) s' + d.val,
            prefixOff_add_lt (fun u => r u.succ) s' d⟩ := Fin.ext hsub
      rw [hfin, ih]

/-- **Direct-Sum Cyclic-Band Lifting Theorem (`Matroid.sigma`):**
If every component `M s` has an order-preserving cyclic `(r s)`-band of length `k ≥ ∑ s, r s`,
then `Matroid.sigma M` has an order-preserving cyclic `(∑ s, r s)`-band of length `k`! -/
theorem sigma_hasCyclicBand_of_components {t : ℕ} {α : Fin t → Type*}
    (M : (s : Fin t) → Matroid (α s)) (r : Fin t → ℕ) {k : ℕ}
    (hMr : ∀ s, (M s).eRank = r s)
    (hcomp : ∀ s, HasCyclicBand (M s) (r s) k) :
    HasCyclicBand (Matroid.sigma M) (∑ s, r s) k := by
  rw [← prefixSum_eq_finset_sum r]
  have hMr_tot : (Matroid.sigma M).eRank = (prefixSum r : ℕ) := by
    rw [eRank_sigma, prefixSum_eq_finset_sum]; simp_rw [hMr]; rw [Nat.cast_sum]
  apply hasCyclicBand_of_range hMr_tot
  intro B hB
  have hex : ∀ s : Fin t, ∃ f : Fin k → Fin (r s) → α s,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = Sigma.mk s ⁻¹' B i) ∧
      (∀ j : Fin k, (M s).IsBase (Set.range fun d : Fin (r s) =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) :=
    fun s => hcomp s (fun i => Sigma.mk s ⁻¹' B i) (fun i => hB i s)
  choose f hf_row hf_col using hex
  let F : Fin k → Fin (prefixSum r) → (s : Fin t) × α s := fun i D =>
    let sd := decodeBlock r D
    ⟨sd.1, f sd.1 i sd.2⟩
  refine ⟨F, fun i => ?_, fun j s => ?_⟩
  · ext ⟨s, a⟩
    simp only [mem_range]
    constructor
    · rintro ⟨D, hD⟩
      dsimp only [F] at hD
      rcases Sigma.mk.inj_iff.mp hD with ⟨hs, ha⟩
      subst hs
      have hmem : a ∈ Set.range (f (decodeBlock r D).1 i) := ⟨_, eq_of_heq ha⟩
      rw [(hf_row _ i).2] at hmem; exact hmem
    · intro hmem
      have hmem' : a ∈ Set.range (f s i) := by rw [(hf_row s i).2]; exact hmem
      obtain ⟨d, hd⟩ := hmem'
      refine ⟨⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩, ?_⟩
      dsimp only [F]
      rw [decode_encode r s d, hd]
  · have hk_pos : 0 < k := Nat.zero_lt_of_lt j.isLt
    let js : Fin k := ⟨(j.val + prefixOff r s) % k, Nat.mod_lt _ hk_pos⟩
    have heq : Sigma.mk s ⁻¹' Set.range (fun D : Fin (prefixSum r) =>
        F ⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ D) =
        Set.range (fun d : Fin (r s) =>
          f s ⟨(js.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
      ext a; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨D, hD⟩
        dsimp only [F] at hD
        obtain ⟨hs, ha⟩ := Sigma.mk.inj_iff.mp hD
        set sd := decodeBlock r D with hsd_def
        have henc : prefixOff r sd.1 + sd.2.val = D.val := encode_decode r D
        rcases sd with ⟨s', d'⟩
        dsimp only at hs ha henc
        subst hs
        refine ⟨d', ?_⟩
        have hival : (js.val + d'.val) % k = (j.val + D.val) % k := by
          dsimp only [js]
          rw [Nat.mod_add_mod, Nat.add_assoc, henc]
        have hfin : (⟨(js.val + d'.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]; exact eq_of_heq ha
      · rintro ⟨d, rfl⟩
        let D : Fin (prefixSum r) := ⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩
        refine ⟨D, ?_⟩
        dsimp only [F]
        rw [decode_encode r s d]
        have hival : (j.val + D.val) % k = (js.val + d.val) % k := by
          dsimp only [js, D]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(js.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]
    rw [heq]; exact hf_col s js

/-- **Direct-Sum Rota Lifting Theorem (`Matroid.sigma`):** -/
theorem sigma_satisfiesRota_of_components {t : ℕ} {α : Fin t → Type*}
    (M : (s : Fin t) → Matroid (α s)) (r : Fin t → ℕ)
    (hMr : ∀ s, (M s).eRank = r s)
    (hcomp : ∀ s, HasCyclicBand (M s) (r s) (∑ u, r u)) :
    SatisfiesRota (Matroid.sigma M) (∑ s, r s) :=
  satisfiesRota_of_hasCyclicBand (sigma_hasCyclicBand_of_components M r hMr hcomp)

/-- Binary `Matroid.sum` cyclic-band lifting. -/
theorem sum_hasCyclicBand_of_components {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β)
    {r₁ r₂ k : ℕ} (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hc₁ : HasCyclicBand M₁ r₁ k) (hc₂ : HasCyclicBand M₂ r₂ k) :
    HasCyclicBand (M₁.sum M₂) (r₁ + r₂) k := by
  have hMr : (M₁.sum M₂).eRank = (r₁ + r₂ : ℕ) := by
    rw [eRank_sum, h1, h2]; norm_cast
  apply hasCyclicBand_of_range hMr
  intro B hB
  obtain ⟨f₁, hrow₁, hcol₁⟩ := hc₁ (fun i => Sum.inl ⁻¹' B i) (fun i => (Matroid.sum_isBase_iff.mp (hB i)).1)
  obtain ⟨f₂, hrow₂, hcol₂⟩ := hc₂ (fun i => Sum.inr ⁻¹' B i) (fun i => (Matroid.sum_isBase_iff.mp (hB i)).2)
  let F : Fin k → Fin (r₁ + r₂) → α ⊕ β := fun i d =>
    if hlt : d.val < r₁ then Sum.inl (f₁ i ⟨d.val, hlt⟩)
    else Sum.inr (f₂ i ⟨d.val - r₁, by omega⟩)
  refine ⟨F, fun i => ?_, fun j => ?_⟩
  · ext z; cases z with
    | inl x =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < r₁
        · rw [dite_eq_left hlt] at hd; cases hd
          have : f₁ i ⟨d.val, hlt⟩ ∈ Set.range (f₁ i) := ⟨_, rfl⟩
          rw [(hrow₁ i).2] at this; exact this
        · rw [dite_eq_right hlt] at hd; cases hd
      · intro hx
        have hmem : x ∈ Set.range (f₁ i) := by rw [(hrow₁ i).2]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
    | inr y =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < r₁
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          have : f₂ i ⟨d.val - r₁, by omega⟩ ∈ Set.range (f₂ i) := ⟨_, rfl⟩
          rw [(hrow₂ i).2] at this; exact this
      · intro hy
        have hmem : y ∈ Set.range (f₂ i) := by rw [(hrow₂ i).2]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (r₁ + d.val < r₁) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]
        congr 2; exact Fin.ext (by dsimp; omega)
  · have hk_pos : 0 < k := Nat.zero_lt_of_lt j.isLt
    rw [Matroid.sum_isBase_iff]
    constructor
    · have heq : Sum.inl ⁻¹' Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
          Set.range (fun d : Fin r₁ =>
            f₁ ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
        ext x; simp only [mem_preimage, mem_range]
        constructor
        · rintro ⟨d, hd⟩; dsimp only [F] at hd
          by_cases hlt : d.val < r₁
          · rw [dite_eq_left hlt] at hd; cases hd; exact ⟨⟨d.val, hlt⟩, rfl⟩
          · rw [dite_eq_right hlt] at hd; cases hd
        · rintro ⟨d, rfl⟩; exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
      rw [heq]; exact hcol₁ j
    · let jr : Fin k := ⟨(j.val + r₁) % k, Nat.mod_lt _ hk_pos⟩
      have heq : Sum.inr ⁻¹' Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
          Set.range (fun d : Fin r₂ =>
            f₂ ⟨(jr.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
        ext y; simp only [mem_preimage, mem_range]
        constructor
        · rintro ⟨d, hd⟩; dsimp only [F] at hd
          by_cases hlt : d.val < r₁
          · rw [dite_eq_left hlt] at hd; cases hd
          · rw [dite_eq_right hlt] at hd; cases hd
            refine ⟨⟨d.val - r₁, by omega⟩, ?_⟩
            have hival : (jr.val + (d.val - r₁)) % k = (j.val + d.val) % k := by
              dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(jr.val + (d.val - r₁)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
            rw [hfin]
        · rintro ⟨d, rfl⟩
          refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
          have hnot : ¬ (r₁ + d.val < r₁) := by omega
          dsimp only [F]; rw [dite_eq_right hnot]
          have hival : (j.val + (r₁ + d.val)) % k = (jr.val + d.val) % k := by
            dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hfin : (⟨(j.val + (r₁ + d.val)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
              ⟨(jr.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
          rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hcol₂ jr

/-- Binary `Matroid.disjointSum` Rota lifting from cyclic bands. -/
theorem disjointSum_satisfiesRota_of_components {α : Type*} (M₁ M₂ : Matroid α)
    (hdisj : Disjoint M₁.E M₂.E) {r₁ r₂ : ℕ}
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hc₁ : HasCyclicBand M₁ r₁ (r₁ + r₂)) (hc₂ : HasCyclicBand M₂ r₂ (r₁ + r₂)) :
    SatisfiesRota (M₁.disjointSum M₂ hdisj) (r₁ + r₂) := by
  apply satisfiesRota_of_hasCyclicBand
  have hMr : (M₁.disjointSum M₂ hdisj).eRank = (r₁ + r₂ : ℕ) := by
    rw [eRank_disjointSum, h1, h2]; norm_cast
  apply hasCyclicBand_of_range hMr
  intro B hB
  have hB1 : ∀ i, M₁.IsBase (B i ∩ M₁.E) := fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).1
  have hB2 : ∀ i, M₂.IsBase (B i ∩ M₂.E) := fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).2.1
  have hBsub : ∀ i, B i ⊆ M₁.E ∪ M₂.E := fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).2.2
  obtain ⟨f₁, hrow₁, hcol₁⟩ := hc₁ _ hB1
  obtain ⟨f₂, hrow₂, hcol₂⟩ := hc₂ _ hB2
  have hf₁E : ∀ i d, f₁ i d ∈ M₁.E := fun i d => by
    have : f₁ i d ∈ Set.range (f₁ i) := ⟨d, rfl⟩
    rw [(hrow₁ i).2] at this; exact this.2
  have hf₂E : ∀ i d, f₂ i d ∈ M₂.E := fun i d => by
    have : f₂ i d ∈ Set.range (f₂ i) := ⟨d, rfl⟩
    rw [(hrow₂ i).2] at this; exact this.2
  let F : Fin (r₁ + r₂) → Fin (r₁ + r₂) → α := fun i d =>
    if hlt : d.val < r₁ then f₁ i ⟨d.val, hlt⟩
    else f₂ i ⟨d.val - r₁, by omega⟩
  refine ⟨F, fun i => ?_, fun j => ?_⟩
  · have hBi : B i = (B i ∩ M₁.E) ∪ (B i ∩ M₂.E) := by
      ext a; constructor
      · intro ha; rcases hBsub i ha with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    rw [hBi, ← (hrow₁ i).2, ← (hrow₂ i).2]
    ext a; simp only [mem_range, mem_union]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [F]; split_ifs with hlt
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
      · exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
      · refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (r₁ + d.val < r₁) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]; congr 1; exact Fin.ext (by dsimp; omega)
  · have hn_pos : 0 < r₁ + r₂ := Nat.zero_lt_of_lt j.isLt
    rw [Matroid.disjointSum_isBase_iff]
    refine ⟨?_, ?_, ?_⟩
    · have heq : Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) ∩ M₁.E =
          Set.range (fun d : Fin r₁ =>
            f₁ ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) := by
        ext a; simp only [mem_inter_iff, mem_range]
        constructor
        · rintro ⟨⟨d, rfl⟩, ha⟩; dsimp only [F] at ha ⊢; split_ifs at ha ⊢ with hlt
          · exact ⟨⟨d.val, hlt⟩, rfl⟩
          · exact absurd ha (Disjoint.notMem_of_mem_right hdisj (hf₂E _ _))
        · rintro ⟨d, rfl⟩
          exact ⟨⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩, hf₁E _ _⟩
      rw [heq]; exact hcol₁ j
    · let jr : Fin (r₁ + r₂) := ⟨(j.val + r₁) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩
      have heq : Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) ∩ M₂.E =
          Set.range (fun d : Fin r₂ =>
            f₂ ⟨(jr.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) := by
        ext a; simp only [mem_inter_iff, mem_range]
        constructor
        · rintro ⟨⟨d, rfl⟩, ha⟩; dsimp only [F] at ha ⊢; split_ifs at ha ⊢ with hlt
          · exact absurd ha (Disjoint.notMem_of_mem_left hdisj (hf₁E _ _))
          · refine ⟨⟨d.val - r₁, by omega⟩, ?_⟩
            have hival : (jr.val + (d.val - r₁)) % (r₁ + r₂) = (j.val + d.val) % (r₁ + r₂) := by
              dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(jr.val + (d.val - r₁)) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ : Fin (r₁ + r₂)) =
                ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
        · rintro ⟨d, rfl⟩
          refine ⟨⟨⟨r₁ + d.val, by omega⟩, ?_⟩, hf₂E _ _⟩
          have hnot : ¬ (r₁ + d.val < r₁) := by omega
          dsimp only [F]; rw [dite_eq_right hnot]
          have hival : (j.val + (r₁ + d.val)) % (r₁ + r₂) = (jr.val + d.val) % (r₁ + r₂) := by
            dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hfin : (⟨(j.val + (r₁ + d.val)) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ : Fin (r₁ + r₂)) =
              ⟨(jr.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
          rw [hfin]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hcol₂ jr
    · rintro _ ⟨d, rfl⟩; dsimp only [F]; split_ifs with hlt
      · exact Or.inl (hf₁E _ _)
      · exact Or.inr (hf₂E _ _)

/-- **Direct Sum with 1 Two-Sum Summand + Arbitrarily Many Cyclic-Band Summands:**
If `T = twoSum M₁ p₁ M₂ p₂` (with contiguous pinned cyclic bands on `M₁, M₂`) and
`N : (s : Fin t) → Matroid (γ s)` have order-preserving cyclic bands at total rank
`n = (r₁ + r₂ - 1) + ∑ s, r s`, then `T.sum (Matroid.sigma N)` satisfies Rota's Basis Conjecture! -/
theorem rota_directSum_one_twoSum
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s)
    (hpin₁ : ∀ m ≤ (r₁ + r₂ - 1) + ∑ s, r s,
      HasContiguousPinnedCyclicBand M₁ r₁ p₁ ((r₁ + r₂ - 1) + ∑ s, r s) m)
    (hpin₂ : ∀ m ≤ (r₁ + r₂ - 1) + ∑ s, r s,
      HasContiguousPinnedCyclicBand M₂ r₂ p₂ ((r₁ + r₂ - 1) + ∑ s, r s) m)
    (hNcb : ∀ s, HasCyclicBand (N s) (r s) ((r₁ + r₂ - 1) + ∑ u, r u)) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) := by
  classical
  set rT := r₁ + r₂ - 1
  set rS := ∑ s, r s
  set n := rT + rS
  let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  let S := Matroid.sigma N
  have hT_rk : T.eRank = (rT : ℕ) := eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ h1 h2 hr₂
  have hS_rk : S.eRank = (rS : ℕ) := by
    rw [eRank_sigma]; simp_rw [hNr]; rw [Nat.cast_sum]
  have hS_cb : HasCyclicBand S rS n := sigma_hasCyclicBand_of_components N r hNr hNcb
  apply satisfiesRota_of_hasCyclicBandUpToPerm
  intro B hB
  let BT : Fin n → Set (α₁ ⊕ α₂) := fun i => Sum.inl ⁻¹' B i
  let BS : Fin n → Set ((s : Fin t) × γ s) := fun i => Sum.inr ⁻¹' B i
  have hBT : ∀ i, T.IsBase (BT i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).1
  have hBS : ∀ i, S.IsBase (BS i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).2
  let P : Fin n → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ BT i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT i})
  obtain ⟨σ, k₁, hk₁, hσ⟩ := exists_perm_contiguous_one P
  have harc : ∀ i : Fin n,
      ((i.val + n - 0 % n) % n < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ BT (σ i)} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT (σ i)})) ∧
      (k₁ ≤ (i.val + n - 0 % n) % n →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ BT (σ i)}) ∧ M₂.IsBase {y | Sum.inr y ∈ BT (σ i)}) := by
    intro i
    have hm : (i.val + n - 0 % n) % n = i.val := by
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    refine ⟨fun hlt => (hσ i).mpr hlt, fun hge => ?_⟩
    exact (hBT (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ i).mp hp))
  obtain ⟨fT, hfT_row, hfT_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
      hpin₁ hpin₂ (fun i => BT (σ i)) (fun i => hBT (σ i)) 0 k₁ hk₁ harc
  obtain ⟨fS, hfS_row, hfS_col⟩ := hS_cb (fun i => BS (σ i)) (fun i => hBS (σ i))
  let F : Fin n → Fin n → (α₁ ⊕ α₂) ⊕ ((s : Fin t) × γ s) := fun i d =>
    if hlt : d.val < rT then Sum.inl (fT i ⟨d.val, hlt⟩)
    else Sum.inr (fS i ⟨d.val - rT, by omega⟩)
  have hFrow : ∀ i, Set.range (F i) = B (σ i) := by
    intro i; ext z; cases z with
    | inl x =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
          have : fT i ⟨d.val, hlt⟩ ∈ Set.range (fT i) := ⟨_, rfl⟩
          rw [(hfT_row i).2] at this; exact this
        · rw [dite_eq_right hlt] at hd; cases hd
      · intro hx; have hmem : x ∈ Set.range (fT i) := by rw [(hfT_row i).2]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    | inr y =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          have : fS i ⟨d.val - rT, by omega⟩ ∈ Set.range (fS i) := ⟨_, rfl⟩
          rw [(hfS_row i).2] at this; exact this
      · intro hy; have hmem : y ∈ Set.range (fS i) := by rw [(hfS_row i).2]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (rT + d.val < rT) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]; congr 2; exact Fin.ext (by dsimp; omega)
  have hMr : (T.sum S).eRank = (n : ℕ) := by rw [eRank_sum, hT_rk, hS_rk]; norm_cast
  refine ⟨σ, F, fun i => ⟨injective_of_range_encard (hFrow i) ((hB (σ i)).encard_eq_eRank.trans hMr), hFrow i⟩, fun j => ?_⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [Matroid.sum_isBase_iff]
  constructor
  · have heq : Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rT => fT ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext x; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd; exact ⟨⟨d.val, hlt⟩, rfl⟩
        · rw [dite_eq_right hlt] at hd; cases hd
      · rintro ⟨d, rfl⟩
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    rw [heq]; exact hfT_col j
  · let jr : Fin n := ⟨(j.val + rT) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rS => fS ⟨(jr.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext y; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          refine ⟨⟨d.val - rT, by omega⟩, ?_⟩
          have hival : (jr.val + (d.val - rT)) % n = (j.val + d.val) % n := by
            dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
          have hfin : (⟨(jr.val + (d.val - rT)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
              ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
          rw [hfin]
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (rT + d.val < rT) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]
        have hival : (j.val + (rT + d.val)) % n = (jr.val + d.val) % n := by
          dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨(j.val + (rT + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(jr.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfS_col jr

/-- **Direct Sum with 2 Two-Sum Summands + Arbitrarily Many Cyclic-Band Summands (Venn-4 Lifting):**
Using `exists_perm_contiguous_two`, a single row permutation simultaneously makes the Type-I
bases of BOTH 2-sum summands `T₁` and `T₂` cyclically contiguous arcs, proving Rota's Basis
Conjecture for `(T₁ ⊕ T₂) ⊕ (⨁_s N s)` using ONLY contiguous pinned cyclic bands! -/
theorem rota_directSum_two_twoSums
    {α₁ α₂ β₁ β₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (K₁ : Matroid β₁) (q₁ : β₁) (K₂ : Matroid β₂) (q₂ : β₂)
    [K₁.RankFinite] [K₂.RankFinite]
    (hq₁ : K₁.IsNonloop q₁) (hncq₁ : ¬ K₁.IsColoop q₁)
    (hq₂ : K₂.IsNonloop q₂) (hncq₂ : ¬ K₂.IsColoop q₂)
    {r₁ r₂ s₁ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u)
    (hpinM₁ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand M₁ r₁ p₁ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinM₂ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand M₂ r₂ p₂ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinK₁ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand K₁ s₁ q₁ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinK₂ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand K₂ s₂ q₂ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hNcb : ∀ u, HasCyclicBand (N u) (r u) ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ v, r v)) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) := by
  classical
  set rT₁ := r₁ + r₂ - 1
  set rT₂ := s₁ + s₂ - 1
  set rS := ∑ u, r u
  set n := rT₁ + rT₂ + rS
  let T₁ := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  let T₂ := twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
  let S := Matroid.sigma N
  have hT₁_rk : T₁.eRank = (rT₁ : ℕ) := eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ h1 h2 hr₂
  have hT₂_rk : T₂.eRank = (rT₂ : ℕ) := eRank_twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂ hk1 hk2 hs₂
  have hS_rk : S.eRank = (rS : ℕ) := by rw [eRank_sigma]; simp_rw [hNr]; rw [Nat.cast_sum]
  have hS_cb : HasCyclicBand S rS n := sigma_hasCyclicBand_of_components N r hNr hNcb
  apply satisfiesRota_of_hasCyclicBandUpToPerm
  intro B hB
  let BT₁ : Fin n → Set (α₁ ⊕ α₂) := fun i => Sum.inl ⁻¹' (Sum.inl ⁻¹' B i)
  let BT₂ : Fin n → Set (β₁ ⊕ β₂) := fun i => Sum.inr ⁻¹' (Sum.inl ⁻¹' B i)
  let BS : Fin n → Set ((u : Fin t) × γ u) := fun i => Sum.inr ⁻¹' B i
  have hBT₁ : ∀ i, T₁.IsBase (BT₁ i) := fun i =>
    (Matroid.sum_isBase_iff.mp (Matroid.sum_isBase_iff.mp (hB i)).1).1
  have hBT₂ : ∀ i, T₂.IsBase (BT₂ i) := fun i =>
    (Matroid.sum_isBase_iff.mp (Matroid.sum_isBase_iff.mp (hB i)).1).2
  have hBS : ∀ i, S.IsBase (BS i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).2
  let P₁ : Fin n → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ BT₁ i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT₁ i})
  let P₂ : Fin n → Prop := fun i =>
    K₁.IsBase {x | Sum.inl x ∈ BT₂ i} ∧ K₂.IsBase (insert q₂ {y | Sum.inr y ∈ BT₂ i})
  obtain ⟨σ, c₁, off₂, c₂, hc₁, hoff₂, hσ₁, hσ₂⟩ := exists_perm_contiguous_two P₁ P₂
  have harc₁ : ∀ i : Fin n,
      ((i.val + n - 0 % n) % n < c₁ →
        M₁.IsBase {x | Sum.inl x ∈ BT₁ (σ i)} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT₁ (σ i)})) ∧
      (c₁ ≤ (i.val + n - 0 % n) % n →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ BT₁ (σ i)}) ∧ M₂.IsBase {y | Sum.inr y ∈ BT₁ (σ i)}) := by
    intro i
    have hm : (i.val + n - 0 % n) % n = i.val := by simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    exact ⟨fun hlt => (hσ₁ i).mpr hlt, fun hge =>
      (hBT₁ (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ₁ i).mp hp))⟩
  have harc₂ : ∀ i : Fin n,
      ((i.val + n - off₂ % n) % n < c₂ →
        K₁.IsBase {x | Sum.inl x ∈ BT₂ (σ i)} ∧ K₂.IsBase (insert q₂ {y | Sum.inr y ∈ BT₂ (σ i)})) ∧
      (c₂ ≤ (i.val + n - off₂ % n) % n →
        K₁.IsBase (insert q₁ {x | Sum.inl x ∈ BT₂ (σ i)}) ∧ K₂.IsBase {y | Sum.inr y ∈ BT₂ (σ i)}) := by
    intro i
    exact ⟨fun hlt => (hσ₂ i).mpr hlt, fun hge =>
      (hBT₂ (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ₂ i).mp hp))⟩
  obtain ⟨fT₁, hfT₁_row, hfT₁_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
      hpinM₁ hpinM₂ (fun i => BT₁ (σ i)) (fun i => hBT₁ (σ i)) 0 c₁ hc₁ harc₁
  obtain ⟨fT₂, hfT₂_row, hfT₂_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂ hs₁ hs₂ (by omega)
      hpinK₁ hpinK₂ (fun i => BT₂ (σ i)) (fun i => hBT₂ (σ i)) off₂ c₂ (by omega) harc₂
  obtain ⟨fS, hfS_row, hfS_col⟩ := hS_cb (fun i => BS (σ i)) (fun i => hBS (σ i))
  let F : Fin n → Fin n → ((α₁ ⊕ α₂) ⊕ (β₁ ⊕ β₂)) ⊕ ((u : Fin t) × γ u) := fun i d =>
    if h1d : d.val < rT₁ then Sum.inl (Sum.inl (fT₁ i ⟨d.val, h1d⟩))
    else if h2d : d.val < rT₁ + rT₂ then Sum.inl (Sum.inr (fT₂ i ⟨d.val - rT₁, by omega⟩))
    else Sum.inr (fS i ⟨d.val - (rT₁ + rT₂), by omega⟩)
  have hFrow : ∀ i, Set.range (F i) = B (σ i) := by
    intro i; ext z; rcases z with (x | y) | w
    · simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
          have : fT₁ i ⟨d.val, h1d⟩ ∈ Set.range (fT₁ i) := ⟨_, rfl⟩
          rw [(hfT₁_row i).2] at this; exact this
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · intro hx; have hmem : x ∈ Set.range (fT₁ i) := by rw [(hfT₁_row i).2]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    · simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
            have : fT₂ i ⟨d.val - rT₁, by omega⟩ ∈ Set.range (fT₂ i) := ⟨_, rfl⟩
            rw [(hfT₂_row i).2] at this; exact this
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · intro hy; have hmem : y ∈ Set.range (fT₂ i) := by rw [(hfT₂_row i).2]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT₁ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + d.val < rT₁) := by omega
        have h2t : rT₁ + d.val < rT₁ + rT₂ := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_left h2t]; congr 3; exact Fin.ext (by dsimp; omega)
    · simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
            have : fS i ⟨d.val - (rT₁ + rT₂), by omega⟩ ∈ Set.range (fS i) := ⟨_, rfl⟩
            rw [(hfS_row i).2] at this; exact this
      · intro hw; have hmem : w ∈ Set.range (fS i) := by rw [(hfS_row i).2]; exact hw
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT₁ + rT₂ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + rT₂ + d.val < rT₁) := by omega
        have h2f : ¬ (rT₁ + rT₂ + d.val < rT₁ + rT₂) := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_right h2f]; congr 2; exact Fin.ext (by dsimp; omega)
  have hMr : ((T₁.sum T₂).sum S).eRank = (n : ℕ) := by
    rw [eRank_sum, eRank_sum, hT₁_rk, hT₂_rk, hS_rk]; norm_cast
  refine ⟨σ, F, fun i => ⟨injective_of_range_encard (hFrow i) ((hB (σ i)).encard_eq_eRank.trans hMr), hFrow i⟩, fun j => ?_⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [Matroid.sum_isBase_iff, Matroid.sum_isBase_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have heq : Sum.inl ⁻¹' (Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d)) =
        Set.range (fun d : Fin rT₁ => fT₁ ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext x; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd; exact ⟨⟨d.val, h1d⟩, rfl⟩
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · rintro ⟨d, rfl⟩
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    rw [heq]; exact hfT₁_col j
  · let j₁ : Fin n := ⟨(j.val + rT₁) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' (Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d)) =
        Set.range (fun d : Fin rT₂ => fT₂ ⟨(j₁.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext y; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
            refine ⟨⟨d.val - rT₁, by omega⟩, ?_⟩
            have hival : (j₁.val + (d.val - rT₁)) % n = (j.val + d.val) % n := by
              dsimp only [j₁]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(j₁.val + (d.val - rT₁)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT₁ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + d.val < rT₁) := by omega
        have h2t : rT₁ + d.val < rT₁ + rT₂ := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_left h2t]
        have hival : (j.val + (rT₁ + d.val)) % n = (j₁.val + d.val) % n := by
          dsimp only [j₁]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨(j.val + (rT₁ + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(j₁.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 3; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfT₂_col j₁
  · let j₂ : Fin n := ⟨(j.val + (rT₁ + rT₂)) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rS => fS ⟨(j₂.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext w; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
            refine ⟨⟨d.val - (rT₁ + rT₂), by omega⟩, ?_⟩
            have hival : (j₂.val + (d.val - (rT₁ + rT₂))) % n = (j.val + d.val) % n := by
              dsimp only [j₂]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(j₂.val + (d.val - (rT₁ + rT₂))) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT₁ + rT₂ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + rT₂ + d.val < rT₁) := by omega
        have h2f : ¬ (rT₁ + rT₂ + d.val < rT₁ + rT₂) := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_right h2f]
        have hival : (j.val + (rT₁ + rT₂ + d.val)) % n = (j₂.val + d.val) % n := by
          dsimp only [j₂]; rw [Nat.mod_add_mod]; congr 1; omega
        have hfin : (⟨(j.val + (rT₁ + rT₂ + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(j₂.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfS_col j₂

end DirectSumLifting

end Rota2Sum
