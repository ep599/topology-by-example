/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Cardinals.Basic
public import TopologyByExample.Theorems.CWComplexProperties
public import TopologyByExample.Theorems.GridProperties
public import TopologyByExample.Theorems.HasClosedPoint
public import TopologyByExample.Theorems.PolishSpacesProperties
public import TopologyByExample.Theorems.WeaklyLindelof
public import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import TopologyByExample.Theorems.Disconnectedness
import TopologyByExample.Theorems.ScottChains
import TopologyByExample.Theorems.SpecializationContractions

/-!
# A reverse ordinal chain with one isolated leaf at each level

The nodes recover the order, so a well-order gives rigidity. Uncountable
cofinality forces every sequence to converge but prevents countably many
initial segments from having dense union.

This file was written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter Topology
open Cardinal hiding univ

namespace TopologyByExample

/-- A chain of nodes with one leaf per node, indexed by an ordered set. -/
inductive ReverseOrdinalComb (I : Type)
  /-- A node whose smallest neighbourhood contains both points up to its level. -/
  | node (i : I)
  /-- An isolated leaf. -/
  | leaf (i : I)

namespace ReverseOrdinalComb

variable {I : Type}

/-- The index of a node or its leaf. -/
def level : ReverseOrdinalComb I → I
  | node i | leaf i => i

instance [Nonempty I] : Nontrivial (ReverseOrdinalComb I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨node i, leaf i, by simp⟩

variable [LinearOrder I]

instance : TopologicalSpace (ReverseOrdinalComb I) where
  IsOpen U := ∀ i, node i ∈ U → ∀ x, x.level ≤ i → x ∈ U
  isOpen_univ := by intros; trivial
  isOpen_inter _ _ h k i hi x hx := ⟨h i hi.1 x hx, k i hi.2 x hx⟩
  isOpen_sUnion S hS i hi x hx := by
    obtain ⟨U, hu, hi⟩ := hi
    exact ⟨U, hu, hS U hu i hi x hx⟩

theorem isOpen_iff {U : Set (ReverseOrdinalComb I)} :
    IsOpen U ↔ ∀ i, node i ∈ U → ∀ x, x.level ≤ i → x ∈ U := Iff.rfl

instance : AlexandrovDiscrete (ReverseOrdinalComb I) where
  isOpen_sInter _ h := isOpen_iff.mpr fun i hi x hx ↦
    mem_sInter.mpr fun U hU ↦ isOpen_iff.mp (h U hU) i (mem_sInter.mp hi U hU) x hx

theorem isOpen_leaf (i : I) : IsOpen ({leaf i} : Set (ReverseOrdinalComb I)) :=
  isOpen_iff.mpr fun j hj ↦ by simp at hj

theorem isOpen_segment (i : I) : IsOpen {x : ReverseOrdinalComb I | x.level ≤ i} :=
  isOpen_iff.mpr fun _ hj _ hx ↦ hx.trans hj

theorem specializes_node {x : ReverseOrdinalComb I} {i : I} :
    x ⤳ node i ↔ x.level ≤ i :=
  ⟨fun h ↦ h.mem_open (isOpen_segment i) le_rfl,
    fun h ↦ specializes_iff_forall_open.mpr fun _ ho hi ↦ isOpen_iff.mp ho i hi x h⟩

instance : UltraconnectedSpace (ReverseOrdinalComb I) where
  closure_inter_closure_nonempty x y :=
    ⟨node (max x.level y.level), (specializes_node.mpr (le_max_left _ _)).mem_closure,
      (specializes_node.mpr (le_max_right _ _)).mem_closure⟩

instance : T0Space (ReverseOrdinalComb I) := by
  refine (t0Space_iff_inseparable _).mpr ?_
  intro x y h
  cases x with
  | leaf i => exact Eq.symm (h.specializes'.mem_open (isOpen_leaf i) rfl)
  | node i =>
    cases y with
    | leaf j => exact h.specializes.mem_open (isOpen_leaf j) rfl
    | node j =>
      exact congrArg node (le_antisymm (specializes_node.mp h.specializes)
        (specializes_node.mp h.specializes'))

private def join : ReverseOrdinalComb I → ReverseOrdinalComb I → ReverseOrdinalComb I
  | leaf i, leaf j => leaf (max i j)
  | x, y => node (max x.level y.level)

private theorem join_level (x y : ReverseOrdinalComb I) :
    (join x y).level = max x.level y.level := by
  cases x <;> cases y <;> rfl

private theorem continuous_join :
    Continuous fun p : ReverseOrdinalComb I × ReverseOrdinalComb I ↦ join p.1 p.2 := by
  refine continuous_def.mpr fun U hU ↦ isOpen_prod_iff.mpr fun x y hxy ↦ ?_
  by_cases h : node (max x.level y.level) ∈ U
  · refine ⟨_, _, isOpen_segment x.level, isOpen_segment y.level, le_rfl, le_rfl, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact isOpen_iff.mp hU _ h (join a b) ((join_level a b).trans_le (max_le_max ha hb))
  cases x with
  | node i => exact (h hxy).elim
  | leaf i =>
    cases y with
    | node j => exact (h hxy).elim
    | leaf j =>
      refine ⟨_, _, isOpen_leaf i, isOpen_leaf j, rfl, rfl, ?_⟩
      rintro ⟨a, b⟩ ⟨rfl, rfl⟩
      exact hxy

private theorem map_node (h : ReverseOrdinalComb I ≃ₜ ReverseOrdinalComb I) (i : I) :
    h (node i) = node (h (node i)).level := by
  have hs := (specializes_node.mpr (show (leaf i).level ≤ i from le_rfl)).map h.continuous
  cases he : h (node i) with
  | node j => rfl
  | leaf j =>
    rw [he] at hs
    have he' : h (leaf i) = leaf j := hs.mem_open (isOpen_leaf j) rfl
    cases h.injective (he'.trans he.symm)

private theorem strictMono_node (h : ReverseOrdinalComb I ≃ₜ ReverseOrdinalComb I) :
    StrictMono fun i ↦ (h (node i)).level := by
  intro i j hij
  have hs := (specializes_node.mpr (show (node i).level ≤ j from hij.le)).map h.continuous
  rw [map_node h j] at hs
  refine lt_of_le_of_ne (specializes_node.mp hs) fun he ↦ hij.ne (node.inj (h.injective ?_))
  exact (map_node h i).trans ((congrArg node he).trans (map_node h j).symm)

variable [WellFoundedLT I]

instance : ScatteredSpace (ReverseOrdinalComb I) := by
  refine scatteredSpace_iff_exists_isolated.mpr ?_
  intro s hs
  by_cases h : ∃ i, leaf i ∈ s
  · obtain ⟨i, hi⟩ := h
    exact ⟨leaf i, hi, {leaf i}, (isOpen_leaf i).mem_nhds rfl, inter_subset_left⟩
  have hn : (node ⁻¹' s).Nonempty := by
    obtain ⟨x, hx⟩ := hs
    cases x with
    | node i => exact ⟨i, hx⟩
    | leaf i => exact (h ⟨i, hx⟩).elim
  let i := wellFounded_lt.min _ hn
  refine ⟨node i, wellFounded_lt.min_mem _ hn, _, (isOpen_segment i).mem_nhds le_rfl, ?_⟩
  rintro (j | j) ⟨hj, hjs⟩
  · have hm : j ∈ node ⁻¹' s := hjs
    exact congrArg node (le_antisymm hj (le_of_not_gt (wellFounded_lt.not_lt_min _ hm)))
  · exact (h ⟨j, hjs⟩).elim

/-- The leaf at the least level has no regular open singleton neighbourhood. -/
theorem not_semiregularSpace [Nonempty I] : ¬ SemiregularSpace (ReverseOrdinalComb I) := by
  intro h
  let i := wellFounded_lt.min (univ : Set I) univ_nonempty
  obtain ⟨U, hu, hx, hs⟩ := h.isTopologicalBasis.exists_subset_of_mem_open
    (mem_singleton (leaf i)) (isOpen_leaf i)
  have eq : U = {leaf i} := Subset.antisymm hs (singleton_subset_iff.mpr hx)
  change interior (closure U) = U at hu
  rw [eq] at hu
  have hm : node i ∈ interior (closure {leaf i}) := by
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_segment i).mem_nhds le_rfl) ?_)
    intro x hx
    have he : x.level = i := le_antisymm hx
      (le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_univ _)))
    cases x with
    | node j => exact (specializes_node.mpr (show (leaf i).level ≤ j from he.ge)).mem_closure
    | leaf j => exact subset_closure (congrArg leaf he)
  rw [hu] at hm
  simp at hm

private theorem fix_node (h : ReverseOrdinalComb I ≃ₜ ReverseOrdinalComb I) (i : I) :
    h (node i) = node i := by
  have hu := (strictMono_node h.symm).id_le (h (node i)).level
  change (h (node i)).level ≤ (h.symm (node (h (node i)).level)).level at hu
  rw [← map_node h i, h.symm_apply_apply] at hu
  exact (map_node h i).trans (congrArg node (le_antisymm hu ((strictMono_node h).id_le i)))

private theorem map_level_le (h : ReverseOrdinalComb I ≃ₜ ReverseOrdinalComb I)
    (x : ReverseOrdinalComb I) : (h x).level ≤ x.level := by
  have hs := (specializes_node.mpr (le_refl x.level)).map h.continuous
  rw [fix_node] at hs
  exact specializes_node.mp hs

instance : RigidSpace (ReverseOrdinalComb I) where
  out h := by
    ext x
    cases x with
    | node i => exact fix_node h i
    | leaf i =>
      have hu := map_level_le h.symm (h (leaf i))
      rw [h.symm_apply_apply] at hu
      have he : (h (leaf i)).level = i := le_antisymm (map_level_le h _) hu
      change h (leaf i) = leaf i
      cases hx : h (leaf i) with
      | node j => cases h.injective (hx.trans (fix_node h j).symm)
      | leaf j => rw [hx] at he; exact congrArg leaf he

/-- Multiplication takes the larger level and returns a leaf exactly on two leaves. -/
instance [Nonempty I] : AdmitsHSpaceStructure (ReverseOrdinalComb I) := by
  let i := wellFounded_lt.min (univ : Set I) univ_nonempty
  have hi (j : I) : i ≤ j := le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_univ j))
  let X := ReverseOrdinalComb I
  let M : C(X × X, X) := ⟨fun p ↦ join p.1 p.2, continuous_join⟩
  have l : M.comp ((ContinuousMap.const X (leaf i)).prodMk (ContinuousMap.id X)) =
      ContinuousMap.id X := by
    ext1 x
    change join (leaf i) x = x
    cases x <;> simp [join, level, max_eq_right (hi _)]
  have r : M.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X (leaf i))) =
      ContinuousMap.id X := by
    ext1 x
    change join x (leaf i) = x
    cases x <;> simp [join, level, max_eq_left (hi _)]
  exact ⟨⟨{
    hmul := M
    e := leaf i
    hmul_e_e := DFunLike.congr_fun l (leaf i)
    eHmul := by rw [l]; exact .refl _ _
    hmulE := by rw [r]; exact .refl _ _
  }⟩⟩

instance [Nonempty I] : ContractibleSpace (ReverseOrdinalComb I) := by
  let i := wellFounded_lt.min (univ : Set I) univ_nonempty
  have hi (j : I) : i ≤ j := le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_univ j))
  let r : C(ReverseOrdinalComb I, ReverseOrdinalComb I) :=
    ⟨fun x ↦ node x.level, continuous_def.mpr fun _ hu ↦
      isOpen_iff.mpr fun j hj x hx ↦ isOpen_iff.mp hu j hj (node x.level) hx⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨node i, ?_⟩
  exact (SpecializationContractions.homotopic_of_specializes (g := r)
    (fun x ↦ specializes_node.mpr (le_refl x.level))).trans
      (SpecializationContractions.homotopic_of_specializes
        (f := ContinuousMap.const _ (node i)) (g := r)
        (fun x ↦ specializes_node.mpr (hi x.level))).symm

omit [WellFoundedLT I] in
/-- The whole sequence converges to a node above all its levels. -/
theorem seqCompactSpace_of_cof (h : ℵ₀ < Order.cof I) :
    SeqCompactSpace (ReverseOrdinalComb I) := by
  refine ⟨fun x _ ↦ ?_⟩
  have hs : ¬ IsCofinal (range (level ∘ x)) := fun hs ↦
    h.not_ge ((Order.cof_le hs).trans (mk_range_le.trans mk_le_aleph0))
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hs
  refine ⟨node i, trivial, id, strictMono_id, tendsto_nhds.mpr fun U ho hu ↦ ?_⟩
  exact Eventually.of_forall fun n ↦ isOpen_iff.mp ho i hu (x n)
    (hi _ (mem_range_self n)).le

omit [WellFoundedLT I] in
/-- A dense union of initial segments has cofinal indices because all leaves are isolated. -/
theorem not_weaklyLindelofSpace_of_cof (h : ℵ₀ < Order.cof I) :
    ¬ WeaklyLindelofSpace (ReverseOrdinalComb I) := by
  intro hw
  obtain ⟨s, hs, hd⟩ := WeaklyLindelofSpace.elim
    (fun i ↦ {x : ReverseOrdinalComb I | x.level ≤ i}) isOpen_segment
    (fun x ↦ ⟨x.level, le_rfl⟩)
  apply h.not_ge
  refine (Order.cof_le (s := s) ?_).trans (le_aleph0_iff_set_countable.mpr hs)
  intro i
  obtain ⟨j, hj, hij⟩ := mem_iUnion₂.mp (hd.mem_of_isOpen_singleton (isOpen_leaf i))
  exact ⟨j, hj, hij⟩

omit [WellFoundedLT I] in
/-- Every singleton closure contains nodes of strictly higher level. -/
theorem not_hasClosedPoint_of_cof (h : ℵ₀ < Order.cof I) :
    ¬ HasClosedPoint (ReverseOrdinalComb I) := by
  rintro ⟨x, hx⟩
  have hs : ¬ IsCofinal {x.level} := fun hs ↦ h.not_ge
    ((Order.cof_le hs).trans (le_aleph0_iff_set_countable.mpr (countable_singleton _)))
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hs
  have hlt := hi _ (mem_singleton x.level)
  have he : node i = x := (specializes_node.mpr hlt.le).mem_closed hx rfl
  exact hlt.ne (congrArg level he.symm)

omit [WellFoundedLT I] in
/-- Comparable nodes cannot occur together in any zero-dimensional subspace. -/
theorem not_countableDimensionalSpace_of_cof (h : ℵ₀ < Order.cof I) :
    ¬ CountableDimensionalSpace (ReverseOrdinalComb I) := by
  have : Uncountable Iᵒᵈ :=
    (aleph0_lt_mk_iff.mp (h.trans_le (Order.cof_le_cardinalMk _)) :
      Uncountable I)
  exact not_countableDimensional_of_spec_chain (fun i : Iᵒᵈ ↦ node (OrderDual.ofDual i))
    (fun _ _ he ↦ node.inj he) (fun _ _ hij ↦ specLE_iff_specializes.mpr
      (specializes_node.mpr hij))

/-- Levels of the large comb, indexed by the initial ordinal of the double power set. -/
abbrev Index := ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ 𝔠)).ord.ToType

/-- The comb at a cardinal strictly above the size of the power set of the reals. -/
abbrev Space := ReverseOrdinalComb Index

private theorem large : (2 : Cardinal.{0}) ^ 𝔠 < Order.cof Index := by
  unfold Index
  rw [Ordinal.cof_toType]
  exact lt_cof_ord_power (aleph0_le_continuum.trans (cantor _).le) one_lt_two

private theorem uncountable_cof : ℵ₀ < Order.cof Index :=
  aleph0_le_continuum.trans_lt ((cantor _).trans large)

instance : Nonempty Index := mk_ne_zero_iff.mp
  ((aleph0_pos.trans uncountable_cof).trans_le (Order.cof_le_cardinalMk _)).ne'

theorem seqCompact : SeqCompactSpace Space := seqCompactSpace_of_cof uncountable_cof

theorem not_weaklyLindelofSpace : ¬ WeaklyLindelofSpace Space :=
  not_weaklyLindelofSpace_of_cof uncountable_cof

theorem not_hasClosedPoint : ¬ HasClosedPoint Space :=
  not_hasClosedPoint_of_cof uncountable_cof

theorem not_countableDimensionalSpace : ¬ CountableDimensionalSpace Space :=
  not_countableDimensionalSpace_of_cof uncountable_cof

theorem not_cardinalityAtMostTwoToContinuum : ¬ #Space ≤ (2 : Cardinal.{0}) ^ 𝔠 :=
  (large.trans_le ((Order.cof_le_cardinalMk _).trans
    (mk_le_of_injective (f := node) fun _ _ h ↦ node.inj h))).not_ge

theorem not_smallDensity : ¬ Cardinals.density Space ≤ 𝔠 := by
  intro hd
  obtain ⟨D, hD, hc⟩ := (Cardinals.density_le_iff aleph0_le_continuum).mp hd
  let f : Index → D := fun i ↦ ⟨leaf i, hD.mem_of_isOpen_singleton (isOpen_leaf i)⟩
  have hf : Function.Injective f := fun _ _ he ↦ leaf.inj (congrArg Subtype.val he)
  exact ((cantor _).trans large).not_ge
    (((Order.cof_le_cardinalMk _).trans (mk_le_of_injective hf)).trans hc)

end ReverseOrdinalComb

end TopologyByExample
