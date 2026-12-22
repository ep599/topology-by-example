/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Spaces.FiniteSubsetOrder.Examples
public import Mathlib.Topology.DiscreteSubset

/-!
# A large closed discrete set in the four-level order

The ordered space and its group action are from David R. MacIver’s
FiniteSubsetOrder. We use the common upper bound of a family of minimal
points to detect a closed discrete set in the coarse topology.

Written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov (@ep599).
-/

public section

open Set
open scoped Cardinal symmDiff

namespace TopologyByExample.FiniteSubsetOrder

/-- The left singletons at level zero are minimal and have a common upper bound. -/
theorem Coarse.closed_discrete_left {I : Type} [LinearOrder I] :
    ∃ s : Set (Coarse I), IsClosed s ∧ IsDiscrete s ∧ #s = #I := by
  let f : I → Coarse I := fun i ↦ ⟨⟨{Sum.inl i}, 0⟩⟩
  have hinj : Function.Injective f := fun i j h ↦ by
    simpa [f] using congrArg (fun p : Coarse I ↦ p.point.set) h
  have hc (s : Set (Coarse I)) (hs : s ⊆ range f) : IsClosed s := by
    rw [← isOpen_compl_iff, Coarse.isOpen_iff]
    constructor
    · intro p q hpq hp hq
      obtain ⟨i, rfl⟩ := hs hq
      exact hp ((Coarse.ext (Point.eq_of_le_zero hpq rfl)).symm ▸ hq)
    · intro _
      refine ⟨{⟨∅, 2⟩}, countable_singleton _, ?_⟩
      rw [compl_compl]
      intro p hp
      obtain ⟨i, rfl⟩ := hs hp
      refine ⟨_, rfl, Point.le_def.mpr (.inr ⟨?_, .inr (.inl ⟨rfl, le_rfl, ?_⟩)⟩)⟩
      · exact show (0 : Fin 4) < 2 by decide
      exact ⟨i, by simp [f]⟩
  refine ⟨range f, hc _ (Subset.rfl), ?_, Cardinal.mk_range_eq f hinj⟩
  exact isDiscrete_iff_forall_mem_exists_isClosed.mpr fun s hs ↦
    ⟨s, hc s hs, inter_eq_self_of_subset_left hs⟩

/-- The index cardinal is larger than the continuum. -/
theorem CountablyClosed.closedDiscreteContinuum :
    ∃ s : Set CountablyClosed, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  obtain ⟨s, hs, hd, hcard⟩ := Coarse.closed_discrete_left (I := Index)
  exact ⟨s, hs, hd, hcard.symm ▸ continuum_lt_mk_index.le⟩

end TopologyByExample.FiniteSubsetOrder
