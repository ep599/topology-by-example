/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.PolishSpacesProperties
import all TopologyByExample.Theorems.PolishSpacesSmallStrata
import TopologyByExample.Theorems.SparseTwin042

/-!
# Swapping points of a space with open components

We isolate the component argument from the proof for locally compact countable dense
homogeneous spaces. Within a component we extend a swap by the identity. Between two
components we use a homeomorphism on one and its inverse on the other.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.PolishSpaces

open OpenProblems.Solutions.ClopenTranslationSwap

/-- A homogeneous space with open bihomogeneous components is bihomogeneous. -/
public theorem bihomogeneous_of_open_components {X : Type*} [TopologicalSpace X]
    [HomogeneousSpace X] (ho : ∀ x : X, IsOpen (connectedComponent x))
    (hb : ∀ x : X, BihomogeneousSpace (connectedComponent x)) :
    BihomogeneousSpace X := by
  constructor
  intro x y
  have hc : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, ho x⟩
  by_cases hy : y ∈ connectedComponent x
  · have := hb x
    obtain ⟨f, hfx, hfy⟩ := BihomogeneousSpace.out (⟨x, mem_connectedComponent⟩ :
      connectedComponent x) ⟨y, hy⟩
    refine ⟨extendClopenHomeomorph hc f, ?_, ?_⟩
    · simp only [extendClopenHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
        mem_connectedComponent, ↓reduceDIte, hfx]
    · simp only [extendClopenHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
        hy, ↓reduceDIte, hfy]
  obtain ⟨g, rfl⟩ := HomogeneousSpace.out x y
  have hd (z) (hz : z ∈ connectedComponent x) : g z ∉ connectedComponent x :=
    disjoint_left.mp (connectedComponent_disjoint (mt connectedComponent_eq_iff_mem.mp hy))
      (g.continuous.mapsTo_connectedComponent x hz)
  refine ⟨clopenSwap g _ hc hd, clopenSwap_apply_of_mem _ _ _ _ mem_connectedComponent, ?_⟩
  simp only [clopenSwap, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, hy, ↓reduceIte,
    g.symm_apply_apply, mem_connectedComponent]

end TopologyByExample.PolishSpaces
