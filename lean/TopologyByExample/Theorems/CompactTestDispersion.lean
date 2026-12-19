/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactTestLayers
public import TopologyByExample.Theorems.CountableDispersionSet
public import TopologyByExample.Theorems.UniqueSequentialLimits
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all TopologyByExample.Theorems.CompactTestLayers
import Mathlib.Tactic.TypeStar

/-!
# Compact tests off a countable dispersion set

The compact test for a stable set can satisfy countably many constraints
in its minimal closed part. Removing a countable dispersion set therefore
leaves a nonempty irreducible subset, and this must be a singleton.
With the KC condition the simpler test by compact subspaces suffices.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.CompactRadialLayers

variable {X : Type*} [TopologicalSpace X]

/-- A countable dispersion set suffices for the compact Hausdorff test
of closedness of a stable set. -/
theorem closed_of_dispersion [CompactlyGeneratedSpace X] [HasCountableDispersionSet X]
    {A : Set X} (ha : Stable A) : IsClosed A := by
  refine CompactlyGeneratedSpace.isClosed' fun K _ _ _ f hf ↦
    isClosed_of_closure_subset fun t ht ↦ ?_
  by_contra hn
  obtain ⟨D, hd, hm, hmin⟩ := minimal_closed hf ha ht
  have htd := mem_of_meets hf hd hm
  obtain ⟨E, hc, he⟩ := HasCountableDispersionSet.exists_set (X := X)
  let B := (A ∩ D) \ E
  have meet (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (hdu : (D ∩ U).Nonempty)
      (hdv : (D ∩ V).Nonempty) : (B ∩ (U ∩ V)).Nonempty := by
    obtain ⟨M, hm', hmc, hmu⟩ := hmin U hu hdu
    obtain ⟨L, hl, hlc, hlv⟩ := hmin V hv hdv
    have excludePoint (x : X) : ∃ W ∈ 𝓝 t, IsClosed W ∧ ∀ y ∈ A ∩ f '' W ∩ D, y ≠ x := by
      by_cases hx : x ∈ A
      · obtain ⟨O, ho, hto, hxo⟩ := open_omitting ha.seq hn hx
        obtain ⟨W, hw, hwc, hwo⟩ := hmin O ho ⟨_, htd, hto⟩
        exact ⟨W, hw, hwc, fun _ hy h ↦ hxo (h ▸ hwo hy)⟩
      exact ⟨univ, Filter.univ_mem, isClosed_univ, fun _ hy h ↦ hx (h ▸ hy.1.1)⟩
    choose W hw hwc hwo using excludePoint
    obtain ⟨e, he'⟩ := (hc.insert (f t)).exists_eq_range ⟨_, mem_insert _ _⟩
    let N (n : ℕ) := M ∩ L ∩ W (e n)
    obtain ⟨x, hx, hmem⟩ := countable_constraints hf ha hd hm N
      (fun n ↦ Filter.inter_mem (Filter.inter_mem hm' hl) (hw _))
      (fun n ↦ (hmc.inter hlc).inter (hwc _))
    have hml : x ∈ f '' (M ∩ L) := image_mono inter_subset_left (hmem 0)
    refine ⟨x, ⟨hx, ?_⟩, hmu ⟨⟨hx.1, image_mono inter_subset_left hml⟩, hx.2⟩,
      hlv ⟨⟨hx.1, image_mono inter_subset_right hml⟩, hx.2⟩⟩
    intro hxE
    obtain ⟨n, hn⟩ := show x ∈ range e from he' ▸ mem_insert_of_mem _ hxE
    exact hwo (e n) x ⟨⟨hx.1, image_mono inter_subset_right (hmem n)⟩, hx.2⟩ hn.symm
  have hir : IsPreirreducible B := by
    rintro U V hu hv ⟨x, hx, hu'⟩ ⟨y, hy, hv'⟩
    exact meet U V hu hv ⟨x, hx.1.2, hu'⟩ ⟨y, hy.1.2, hv'⟩
  have hs := he B (fun _ h ↦ h.2) hir.isPreconnected
  have hdu : (D ∩ univ).Nonempty := ⟨_, htd, mem_univ _⟩
  obtain ⟨x, hx, -⟩ := meet univ univ isOpen_univ isOpen_univ hdu hdu
  obtain ⟨U, hu, htu, hxu⟩ := open_omitting ha.seq hn hx.1.1
  obtain ⟨y, hy, hyu, -⟩ := meet U univ hu isOpen_univ ⟨_, htd, htu⟩ hdu
  exact hxu (hs hy hx ▸ hyu)

/-- A hereditarily Lindelöf compactly generated space with a countable
dispersion set is sequential. -/
theorem sequential_of_dispersion [CompactlyGeneratedSpace X] [HasCountableDispersionSet X]
    [HereditarilyLindelofSpace X] : SequentialSpace X :=
  ⟨fun _ ha ↦ closed_of_dispersion (stable_seq ha)⟩

/-- A compactly generated space of countable spread with a countable
dispersion set has countable tightness. -/
theorem tight_of_dispersion [CompactlyGeneratedSpace X] [HasCountableDispersionSet X]
    [CountableSpread X] : CountablyTightSpace X :=
  tight_of_closed fun _ ha ↦ closed_of_dispersion (stable_omega ha)

private theorem closed_of_kc [CompactlyCoherentSpace X] [KCSpace X] {A : Set X}
    (ha : Stable A) : IsClosed A := by
  refine (CompactlyCoherentSpace.isClosed_iff _).mpr fun K hk ↦ ?_
  have he : (Subtype.val : K → X) ⁻¹' A = Subtype.val ⁻¹' (A ∩ K) :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨h, x.property⟩, fun h ↦ h.1⟩
  rw [he]
  exact (KCSpace.isClosed_of_isCompact _ (ha.compact hk)).preimage continuous_subtypeVal

/-- A hereditarily Lindelöf compactly coherent KC space is sequential. -/
theorem sequential_of_kc [CompactlyCoherentSpace X] [KCSpace X]
    [HereditarilyLindelofSpace X] : SequentialSpace X :=
  ⟨fun _ ha ↦ closed_of_kc (stable_seq ha)⟩

/-- A compactly coherent KC space of countable spread has countable tightness. -/
theorem tight_of_kc [CompactlyCoherentSpace X] [KCSpace X]
    [CountableSpread X] : CountablyTightSpace X :=
  tight_of_closed fun _ ha ↦ closed_of_kc (stable_omega ha)

end TopologyByExample.CompactRadialLayers
