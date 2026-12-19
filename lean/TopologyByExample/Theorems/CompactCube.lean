/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactCubeDimension
public import TopologyByExample.Theorems.CompactCubeProducts
import TopologyByExample.Theorems.CompactCharacterGroups
import TopologyByExample.Theorems.PolishSpacesBrouwerDim

/-!
# Infinite-dimensional compact groups contain the Hilbert cube

Every identity neighbourhood contains the common kernel of finitely many unitary
representations. In infinite covering dimension no such kernel is totally disconnected.
Choose an arc in that kernel and a representation distinguishing its points. At the next
step intersect with this representation's kernel, keeping the resulting subgroup within
the next basic neighbourhood. The resulting arcs give an embedding by ordered products.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]

/-- Every identity neighbourhood contains a closed subgroup whose left cosets are
distinguished by finitely many continuous real coordinates. -/
public theorem exists_finiteCubeFibres {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ H : Subgroup G, FiniteCubeFibres H ∧ (H : Set G) ⊆ U := by
  classical
  obtain ⟨V, hVU, ho, h1⟩ := mem_nhds_iff.mp hU
  let S := {H : Subgroup G // FiniteCubeFibres H}
  let W (H : S) : Set G := (H.val : Set G)ᶜ
  have hcover : Vᶜ ⊆ ⋃ H, W H := by
    intro x hx
    obtain ⟨n, ρ, hc, he⟩ := exists_unitary_detector x fun h ↦ hx (h.symm ▸ h1)
    exact mem_iUnion.mpr ⟨⟨ρ.ker, .ker ρ hc⟩, he⟩
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover W
    (fun H ↦ H.property.isClosed.isOpen_compl) hcover
  refine ⟨s.inf Subtype.val, ?_, Subset.trans ?_ hVU⟩
  · clear hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      exact .top
    | @insert H s _ ih =>
      rw [Finset.inf_insert]
      exact H.property.inf ih
  intro x hx
  by_contra hn
  obtain ⟨H, hH, hout⟩ := mem_iUnion₂.mp (hs hn)
  exact hout ((Finset.inf_le (f := Subtype.val) hH : s.inf Subtype.val ≤ H.val) hx)

variable [FirstCountableTopology G]

/-- An infinite-dimensional first-countable compact Hausdorff group contains a closed
copy of the Hilbert cube. -/
public theorem exists_hilbertCube (hinf : ¬FiniteDimensionalSpace G) :
    ∃ f : C(ℕ → unitInterval, G), IsClosedEmbedding f := by
  obtain ⟨U, hU, _⟩ := (𝓝 (1 : G)).exists_antitone_basis
  let S := {H : Subgroup G // FiniteCubeFibres H}
  have step (n : ℕ) (H : S) : ∃ K : S, K.val ≤ H.val ∧ (K.val : Set G) ⊆ U n ∧
      ∃ γ : C(unitInterval, G), (∀ t, γ t ∈ H.val) ∧
        ∀ s t, (γ s)⁻¹ * γ t ∈ K.val → s = t := by
    have hnt : ¬TotallyDisconnectedSpace H.val := fun _ ↦ hinf H.property.finiteDimensional
    obtain ⟨_, ρ, γ, hc, hγ, _, hi⟩ := exists_arc_in_subgroup H.val H.property.isClosed hnt
    obtain ⟨B, hB, hb⟩ := exists_finiteCubeFibres (hU.mem_of_mem (i := n) trivial)
    let K : S := ⟨H.val ⊓ B ⊓ ρ.ker, (H.property.inf hB).inf (.ker ρ hc)⟩
    refine ⟨K, fun _ h ↦ h.1.1, fun _ h ↦ hb h.1.2, γ, hγ, fun s t h ↦ hi ?_⟩
    have he := MonoidHom.mem_ker.mp h.2
    rwa [map_mul, map_inv, inv_mul_eq_one] at he
  choose nextH hd hs ha using step
  let H : ℕ → S := Nat.rec ⟨⊤, .top⟩ nextH
  refine exists_cube_of_arcs (fun n ↦ (H n).val) (fun n ↦ (H n).property.isClosed)
    (fun n ↦ hd n (H n)) ?_ (fun n ↦ ha n (H n))
  intro g hg
  by_contra h
  obtain ⟨n, _, hn⟩ := hU.mem_iff.mp (compl_singleton_mem_nhds (Ne.symm h))
  exact hn (hs n (H n) (hg (n + 1))) rfl

/-- Weak infinite dimensionality forces finite covering dimension in first-countable
compact Hausdorff spaces admitting a compatible group operation. -/
public theorem finiteDimensional_of_weaklyInfiniteDimensional
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [FirstCountableTopology X]
    [AdmitsTopologicalGroupStructure X] [WeaklyInfiniteDimensionalSpace X] :
    FiniteDimensionalSpace X := by
  obtain ⟨g, hg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  by_contra h
  obtain ⟨_, he⟩ := exists_hilbertCube h
  exact PolishSpaces.not_weaklyInfiniteDimensionalSpace_hilbertCube
    (PolishSpaces.weaklyInfiniteDimensionalSpace_of_isClosedEmbedding he)

end TopologyByExample.CompactGroup
