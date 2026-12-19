/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CutPoints
public import TopologyByExample.Theorems.HomeomorphismGroupProperties
public import TopologyByExample.Theorems.PolishSpacesProperties
public import TopologyByExample.Theorems.CdhPairsComponents
public import TopologyByExample.Theorems.CdhPairsStabilizers
import TopologyByExample.Theorems.CdhSeparation
import TopologyByExample.Theorems.ExistingCharacterisations
import TopologyByExample.Theorems.HomeomorphismGroupExamples
import TopologyByExample.Theorems.LeafBundle025
import TopologyByExample.Theorems.LeafBundle029
import TopologyByExample.Theorems.SeparableCdhOrbits

/-!
# Ordered pairs in countable dense homogeneous spaces

In a connected separable CDH space with a connected puncture, homogeneity makes every
puncture connected and transitivity of the one-point stabilizer gives strong 2-homogeneity.
This covers compact connected separable CDH spaces. For connected locally connected Polish
CDH spaces, the remaining case of a cut point reduces to the real line.

The last argument extends swaps across clopen components, as in the locally compact case.
See J. van Mill, *On countable dense and n-homogeneity*, Corollary 5.5.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.PolishSpaces

variable {X : Type*} [TopologicalSpace X]

/-- A connected separable CDH space that is not a cut-point space is strongly 2-homogeneous. -/
public theorem connected_separable_cdh_stronglyTwoHomogeneous [PreconnectedSpace X]
    [SeparableSpace X] [CountableDenseHomogeneousSpace X] (h : ¬CutPointSpace X) :
    StronglyTwoHomogeneousSpace X := by
  constructor
  intro a b p q hab hpq
  have : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  have : ConnectedSpace X := { ‹PreconnectedSpace X› with toNonempty := ⟨a⟩ }
  have : T1Space X := OpenProblems.Solutions.CdhSeparation.t1_of_separable_cdh
  have : HomogeneousSpace X := SeparableCdhOrbits.homogeneousSpace
  obtain ⟨g, hga⟩ := HomogeneousSpace.out a p
  have hp : IsPreconnected ({p}ᶜ : Set X) := by
    by_contra hn
    have : HasCutPoint X := { exists_point := ⟨p, hn⟩ }
    exact h HasCutPoint.cutPointSpace
  have hb : g b ∈ ({p}ᶜ : Set X) := fun he ↦ hab (g.injective (hga.trans (Eq.symm he)))
  obtain ⟨k, hkp, hkb⟩ := CdhStabilizer.exists_homeomorph_fixing_of_mem_preconnected {p}
    hp (by rw [Finset.coe_singleton]) hb (show q ∈ ({p}ᶜ : Set X) from hpq.symm)
  exact ⟨g.trans k, by rw [Homeomorph.trans_apply, hga, hkp _ (Finset.mem_singleton_self _)], hkb⟩

/-- A compact connected separable CDH space is strongly 2-homogeneous. -/
public theorem compact_connected_separable_cdh_stronglyTwoHomogeneous
    [CompactSpace X] [PreconnectedSpace X] [SeparableSpace X] [CountableDenseHomogeneousSpace X] :
    StronglyTwoHomogeneousSpace X :=
  connected_separable_cdh_stronglyTwoHomogeneous fun _ ↦
    ForbiddenTriples.not_compact_of_cutPointSpace (X := X) inferInstance

/-- A compact connected metrizable CDH space is strongly 2-homogeneous. -/
public theorem compact_connected_metrizable_cdh_stronglyTwoHomogeneous
    [CompactSpace X] [PreconnectedSpace X] [MetrizableSpace X] [CountableDenseHomogeneousSpace X] :
    StronglyTwoHomogeneousSpace X := by
  have : SeparableSpace X := isSeparable_univ_iff.mp isCompact_univ.isSeparable
  exact compact_connected_separable_cdh_stronglyTwoHomogeneous

/-- Every connected locally connected Polish CDH space is strongly 2-homogeneous. -/
public theorem connected_locallyConnected_polish_cdh_stronglyTwoHomogeneous
    [IsCompletelyMetrizableSpace X] [SeparableSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [CountableDenseHomogeneousSpace X] :
    StronglyTwoHomogeneousSpace X := by
  by_cases h : CutPointSpace X
  · have : HasCutPoint X := CutPointSpace.hasCutPoint
    have : HomogeneousSpace X := SeparableCdhOrbits.homogeneousSpace
    obtain ⟨e⟩ := Characterisations.connected_lc_homogeneous_polish_cutPoint
      (X := X) ⟨inferInstance, inferInstance⟩
    exact (Homeomorph.stronglyTwoHomogeneousSpace_iff e).mpr HomeoGroups.real_stronglyTwoHomogeneous
  exact connected_separable_cdh_stronglyTwoHomogeneous h

/-- In a homogeneous locally connected Polish CDH space any two points can be swapped. -/
public theorem homogeneous_locallyConnected_polish_cdh_bihomogeneous
    [IsCompletelyMetrizableSpace X] [SeparableSpace X] [HomogeneousSpace X]
    [LocallyConnectedSpace X] [CountableDenseHomogeneousSpace X] :
    BihomogeneousSpace X := by
  let _ := upgradeIsCompletelyMetrizable X
  apply bihomogeneous_of_open_components (fun _ ↦ isOpen_connectedComponent)
  intro x
  have hc : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have := cdh_component_of_open (fun _ ↦ isOpen_connectedComponent) x
  have := hc.isOpen.locallyConnectedSpace
  have := hc.isClosed.isCompletelyMetrizableSpace
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  have : StronglyTwoHomogeneousSpace (connectedComponent x) :=
    connected_locallyConnected_polish_cdh_stronglyTwoHomogeneous
  exact HomeoGroups.stronglyTwoHomogeneous_bihomogeneous

end TopologyByExample.PolishSpaces
