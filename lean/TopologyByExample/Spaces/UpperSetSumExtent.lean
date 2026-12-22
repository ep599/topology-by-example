/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Spaces.CuratedPruningPass2Spaces
public import TopologyByExample.Theorems.Refinements

/-!
# Large closed discrete sets in rigid sums of initial segments

One least point per fibre gives a closed discrete subspace. The fibres
themselves refine every open cover. At the initial ordinal of the continuum
this gives a rigid space with both extent and weight equal to the continuum.

This file was written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
-/

public section

open Set Cardinal

namespace TopologyByExample.UpperSetSigma

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-- The least point of the initial segment ending at `i`. -/
noncomputable def root (i : I) : UpperSetSigma I :=
  ⟨i, wellFounded_lt.min univ ⟨i, trivial⟩,
    le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_univ i))⟩

theorem root_le (x : UpperSetSigma I) : (root x.idx).el.val ≤ x.el.val :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_univ x.el.val))

/-- The least points form a closed discrete copy of the index set. -/
theorem closedDiscreteRoots (h : 𝔠 ≤ #I) :
    ∃ s : Set (UpperSetSigma I), IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  refine ⟨range root, isOpen_compl_iff.mp ?_, ?_, h.trans ?_⟩
  · intro i a b ha hab hb
    obtain ⟨j, hj⟩ := hb
    have hij : j = i := congrArg idx hj
    subst j
    exact ha ⟨i, ext rfl (le_antisymm (root_le ⟨i, a⟩)
      ((show a.val ≤ b.val from hab).trans_eq (congrArg (fun x ↦ x.el.val) hj).symm))⟩
  · apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨_, isOpen_fiber i, Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨rfl, mem_range_self i⟩)⟩
    rintro _ ⟨hji, j, rfl⟩
    exact congrArg root (show j = i from hji)
  · exact mk_le_of_injective (f := fun i ↦ (⟨root i, mem_range_self i⟩ : range root))
      (fun _ _ he ↦ congrArg (fun z ↦ z.val.idx) he)

/-- Each open cover is refined by the partition into fibres. -/
theorem ultra : UltraparacompactSpace (UpperSetSigma I) := by
  constructor
  intro U ho hu
  let F (i : I) := {x : UpperSetSigma I | x.idx = i}
  refine ⟨fun _ ↦ range F, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact isOpen_fiber i
  · exact eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨_, mem_range_self x.idx, rfl⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨V, hv, hi⟩ := mem_sUnion.mp (hu.symm ▸ mem_univ (root i) : root i ∈ ⋃₀ U)
    refine ⟨V, hv, fun x hx ↦ ?_⟩
    change x.idx = i at hx
    subst i
    exact (mem_open_iff_le (root x.idx) x).mpr ⟨rfl, root_le x⟩ V (ho V hv) hi
  · rintro x _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩
    exact congrArg F ((show x.idx = i from hi).symm.trans hj)

end TopologyByExample.UpperSetSigma

namespace TopologyByExample.RigidSupercontinuumUpperSetSum

theorem closedDiscreteContinuum :
    ∃ s : Set RigidSupercontinuumUpperSetSum, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s :=
  UpperSetSigma.closedDiscreteRoots ((cantor _).trans SupercontinuumWellOrder.card_gt).le

end TopologyByExample.RigidSupercontinuumUpperSetSum

namespace TopologyByExample.RigidContinuumUpperSetSum

/-- Index every initial segment by an ordinal below the continuum. -/
abbrev Index := (𝔠 : Cardinal.{0}).ord.ToType

/-- The topological sum of those segments in their upper-set topologies. -/
abbrev Space := UpperSetSigma Index

theorem card_index : #Index = 𝔠 := by
  rw [Index, mk_toType, card_ord]

instance : Nonempty Index := mk_ne_zero_iff.mp (card_index.trans_ne continuum_ne_zero)

instance : Nonempty Space := ⟨UpperSetSigma.root (Classical.arbitrary Index)⟩

theorem closedDiscreteContinuum :
    ∃ s : Set Space, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s :=
  UpperSetSigma.closedDiscreteRoots card_index.ge

theorem cardinality : #Space = 𝔠 := by
  refine le_antisymm ?_ (card_index.ge.trans (mk_le_of_injective
    (f := UpperSetSigma.root) fun _ _ he ↦ congrArg UpperSetSigma.idx he))
  have h : #(Index × Index) = 𝔠 := by
    rw [mk_prod, lift_id, card_index, mul_eq_self aleph0_le_continuum]
  exact (mk_le_of_injective (f := fun x : Space ↦ (x.idx, x.el.val))
    fun _ _ he ↦ UpperSetSigma.ext (congrArg Prod.fst he) (congrArg Prod.snd he)).trans_eq h

instance : Infinite Space := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans_eq cardinality.symm)

end TopologyByExample.RigidContinuumUpperSetSum
