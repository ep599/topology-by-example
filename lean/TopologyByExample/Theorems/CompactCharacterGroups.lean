/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactCharacterArc
public import TopologyByExample.Theorems.PolishSpacesProperties
import TopologyByExample.Theorems.CompactCharacterQuotient
import TopologyByExample.Theorems.Consolidated.GeneralLayer013
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Instances.Shrink

/-!
# Arcs in compact Hausdorff groups

A closed subgroup with nontrivial identity component contains an arc starting at the
identity which a finite-dimensional representation of the ambient group distinguishes.
In particular, a compact Hausdorff group with no nonconstant paths is totally disconnected.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Matrix Topology

namespace TopologyByExample.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- Finite-dimensional continuous unitary representations separate the points of a compact
Hausdorff group. The reduction to a small quotient allows groups in any universe. -/
public theorem exists_unitary_detector (x : G) (hx : x ≠ 1) :
    ∃ (n : ℕ) (ρ : G →* unitaryGroup (Fin n) ℂ), Continuous ρ ∧ ρ x ≠ 1 := by
  obtain ⟨N, hn, hc, hs, hxN⟩ := exists_small_quotient x hx
  let e := Shrink.homeomorph.{0} (G ⧸ N)
  let m : Shrink.{0} (G ⧸ N) ≃* G ⧸ N := Shrink.mulEquiv
  have : T2Space (Shrink.{0} (G ⧸ N)) := e.t2Space
  have : CompactSpace (Shrink.{0} (G ⧸ N)) := e.compactSpace
  have : IsTopologicalGroup (Shrink.{0} (G ⧸ N)) :=
    IsInducing.isTopologicalGroup m e.symm.isInducing
  let q := m.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  have hq : Continuous q := e.continuous.comp continuous_quot_mk
  have hne : q x ≠ 1 := by
    intro h
    apply hxN
    apply (QuotientGroup.eq_one_iff x).mp
    exact m.symm.injective (h.trans (map_one m.symm).symm)
  obtain ⟨n, ρ, hρ, hxρ⟩ := OpenProblems.Solutions.ClosedEmbedding.unitary_detector (q x) hne
  exact ⟨n, ρ.comp q, hρ.comp hq, hxρ⟩

omit [CompactSpace G] [T2Space G] in
private theorem exists_ne_one (hnt : ¬ TotallyDisconnectedSpace G) :
    ∃ b ∈ connectedComponent (1 : G), b ≠ 1 := by
  by_contra! h
  exact hnt (totallyDisconnectedSpace_iff_connectedComponent_one.mpr
    (Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, h⟩))

/-- A closed subgroup which is not totally disconnected contains an arc through the identity
distinguished by a finite-dimensional unitary representation of the ambient group. -/
public theorem exists_arc_in_subgroup (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hnt : ¬ TotallyDisconnectedSpace H) :
    ∃ (n : ℕ) (ρ : G →* unitaryGroup (Fin n) ℂ) (γ : C(unitInterval, G)),
      Continuous ρ ∧ (∀ t, γ t ∈ H) ∧ γ 0 = 1 ∧ Function.Injective (ρ ∘ γ) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨b, hb, hne⟩ := exists_ne_one hnt
  obtain ⟨n, ρ, hc, hρ⟩ := exists_unitary_detector
    b.val (fun e ↦ hne (Subtype.ext e))
  obtain ⟨δ, h0, hi⟩ :=
    exists_detected_arc (ρ.comp H.subtype) (hc.comp continuous_subtypeVal) hb hρ
  exact ⟨n, ρ, ⟨fun t ↦ (δ t).val, δ.continuous.subtypeVal⟩, hc,
    fun t ↦ (δ t).property, congrArg Subtype.val h0, hi⟩

/-- A compact Hausdorff group which is not totally disconnected contains an arc. -/
public theorem exists_arc (hnt : ¬ TotallyDisconnectedSpace G) :
    ∃ γ : C(unitInterval, G), γ 0 = 1 ∧ IsClosedEmbedding γ := by
  obtain ⟨b, hb, hne⟩ := exists_ne_one hnt
  obtain ⟨_, ρ, hc, hρ⟩ := exists_unitary_detector b hne
  obtain ⟨γ, h0, hi⟩ := exists_detected_arc ρ hc hb hρ
  exact ⟨γ, h0, γ.continuous.isClosedEmbedding hi.of_comp⟩

/-- In compact Hausdorff spaces admitting a compatible group law, total path
disconnectedness implies total disconnectedness. -/
public theorem totallyDisconnected_of_totallyPathDisconnected
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [AdmitsTopologicalGroupStructure X] [TotallyPathDisconnectedSpace X] :
    TotallyDisconnectedSpace X := by
  obtain ⟨g, hg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  by_contra h
  obtain ⟨γ, _, hi⟩ := exists_arc h
  exact zero_ne_one (hi.injective (TotallyPathDisconnectedSpace.eq_of_joined (γ 0) (γ 1)
    ⟨⟨γ, rfl, rfl⟩⟩))

end TopologyByExample.CompactGroup
