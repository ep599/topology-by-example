/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.Networks
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Tactic.TypeStar

/-!
# Sequentiality from a σ-locally finite k-network

On each compact Hausdorff test space only countably many network members
are needed. Finite unions of them suffice to control convergence in the
target of the test map.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology

namespace TopologyByExample.SigmaLocallyFiniteKNetwork

variable {X : Type*} [TopologicalSpace X] [SigmaLocallyFiniteKNetwork X]

/-- A point in the closure of a set on a compact regular test domain has
image in the sequential closure of the image of the set. -/
theorem test_sequence {K : Type*} [TopologicalSpace K] [CompactSpace K] [RegularSpace K]
    {f : K → X} (hf : Continuous f) {S : Set K} {t : K} (ht : t ∈ closure S) :
    ∃ u : ℕ → K, (∀ n, u n ∈ S) ∧ Tendsto (f ∘ u) atTop (𝓝 (f t)) := by
  obtain ⟨B, hn, hl⟩ := out (X := X)
  let D : Set (Set X) := {U ∈ ⋃ n, B n | (U ∩ range f).Nonempty}
  have hd : D.Countable := by
    have h (n) := ((hl n).finite_nonempty_inter_compact (isCompact_range hf)).image Subtype.val
    refine (countable_iUnion fun n ↦ (h n).countable).mono ?_
    rintro U ⟨hu, hne⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨n, ⟨U, hn⟩, hne, rfl⟩
  let F := {A : Set (Set X) | (A.Finite ∧ A ⊆ D) ∧ f ⁻¹' (⋃₀ A) ∈ 𝓝 t}
  have hc : F.Countable := (countable_ofPred_finite_subset hd).mono fun _ h ↦ h.1
  have refine_open (U : Set X) (hu : IsOpen U) (htu : f t ∈ U) :
      ∃ A ∈ F, ⋃₀ A ⊆ U := by
    obtain ⟨N, hnt, hcl, hsub⟩ :=
      exists_mem_nhds_isClosed_subset ((hu.preimage hf).mem_nhds htu)
    obtain ⟨A, ha, hfin, hcov, hau⟩ :=
      hn _ (hcl.isCompact.image hf) U hu (image_subset_iff.mpr hsub)
    refine ⟨A ∩ D, ⟨⟨hfin.inter_of_left _, inter_subset_right⟩, ?_⟩,
      (sUnion_mono inter_subset_left).trans hau⟩
    refine mem_of_superset hnt fun x hx ↦ ?_
    obtain ⟨V, hv, hxv⟩ := mem_sUnion.mp (hcov (mem_image_of_mem f hx))
    exact mem_sUnion.mpr ⟨V, ⟨hv, ha hv, f x, hxv, mem_range_self x⟩, hxv⟩
  obtain ⟨A, ha, -⟩ := refine_open univ isOpen_univ (mem_univ _)
  obtain ⟨V, hv⟩ := hc.exists_eq_range ⟨A, ha⟩
  have hV (n) : f ⁻¹' (⋃₀ V n) ∈ 𝓝 t :=
    (show V n ∈ F from hv.symm ▸ mem_range_self n).2
  have step (n : ℕ) : ∃ x ∈ S, ∀ i ≤ n, f x ∈ ⋃₀ V i := by
    have hm : (⋂ i ∈ Finset.range (n + 1), f ⁻¹' (⋃₀ V i)) ∈ 𝓝 t :=
      (biInter_finset_mem _).mpr fun i _ ↦ hV i
    obtain ⟨x, hx, hxs⟩ := mem_closure_iff_nhds.mp ht _ hm
    exact ⟨x, hxs, fun i hi ↦ mem_iInter₂.mp hx i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose u hu he using step
  refine ⟨u, hu, tendsto_nhds.mpr fun U ho ht ↦ ?_⟩
  obtain ⟨A, ha, hsub⟩ := refine_open U ho ht
  obtain ⟨i, rfl⟩ := show A ∈ range V from hv ▸ ha
  exact (eventually_ge_atTop i).mono fun n hn ↦ hsub (he n i hn)

/-- A compactly generated space admitting a σ-locally finite k-network
is sequential. -/
theorem sequential [CompactlyGeneratedSpace X] : SequentialSpace X := by
  refine ⟨fun A ha ↦ CompactlyGeneratedSpace.isClosed' fun K _ _ _ f hf ↦
    isClosed_of_closure_subset fun t ht ↦ ?_⟩
  obtain ⟨u, hu, hlim⟩ := test_sequence hf ht
  exact ha (x := f ∘ u) hu hlim

end TopologyByExample.SigmaLocallyFiniteKNetwork
