/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.PrivateTransfers
public import TopologyByExample.Theorems.WeaklyLindelof
import Mathlib.Tactic.TypeStar

/-!
# Weak Lindelöfness in private extensions

A dense set must meet every fibre of a map whose fibres have nonempty interior.
This turns a countable selection with dense union upstairs into a countable
subcover downstairs. The isolated leaves of a private extension supply such
interiors for the projection onto the original space.

This file was written by Codex (OpenAI's GPT-6) working under the direction of
Evgenii Pavlov.
-/

public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a weakly Lindelöf space under a continuous map whose fibres
have nonempty interior is Lindelöf. -/
theorem WeaklyLindelofSpace.lindelof_of_fiber_interior [WeaklyLindelofSpace X]
    {f : X → Y} (hf : Continuous f) (hi : ∀ y, (interior (f ⁻¹' {y})).Nonempty) :
    LindelofSpace Y := by
  apply isLindelof_univ_iff.mp
  apply isLindelof_of_countable_subcover
  intro ι U ho hc
  obtain ⟨s, hs, hd⟩ := WeaklyLindelofSpace.elim (fun i ↦ f ⁻¹' U i)
    (fun i ↦ (ho i).preimage hf) fun x ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ (f x)))
      exact ⟨i, hi⟩
  refine ⟨s, hs, fun y _ ↦ ?_⟩
  obtain ⟨x, hx, hxs⟩ := hd.inter_open_nonempty _ isOpen_interior (hi y)
  obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hxs
  have he : f x = y := interior_subset hx
  exact mem_iUnion₂.mpr ⟨i, his, he ▸ (show f x ∈ U i from hxi)⟩

namespace PrivateExtension

/-- A private extension is weakly Lindelöf precisely when its base is Lindelöf. -/
theorem weaklyLindelof_iff :
    WeaklyLindelofSpace (PrivateExtension X) ↔ LindelofSpace X := by
  constructor
  · intro _
    apply WeaklyLindelofSpace.lindelof_of_fiber_interior continuous_proj
    intro x
    refine ⟨leaf x true, interior_maximal ?_ (open_leaf x true) (mem_singleton _)⟩
    exact singleton_subset_iff.mpr rfl
  intro h
  have := lindelof_iff.mpr h
  exact WeaklyLindelofSpace.of_lindelof

end PrivateExtension

end TopologyByExample
