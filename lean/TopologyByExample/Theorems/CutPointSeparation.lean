/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CutPointExamples
public import TopologyByExample.Theorems.CollectionwisePairs
public import TopologyByExample.Theorems.SeparationMore
public import TopologyByExample.Theorems.SubparacompactPaths
import TopologyByExample.Theorems.BiconnectedFiniteRemoval
import all TopologyByExample.Theorems.CollectionwisePairs
import Mathlib.Tactic.TypeStar

/-!
# Separation in cut-point spaces

An isolated cut point specialises to a point on each side of a separation
of its complement. When every point is a cut point these specialisations
are closed. This rules out isolated points under several separation and
covering conditions.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology

namespace TopologyByExample.CutPointSpace

variable {X : Type*} [TopologicalSpace X] [CutPointSpace X]

/-- Every singleton in a cut-point space is open or closed. -/
theorem t1_of_no_isolated (h : ¬ HasIsolatedPoint X) : T1Space X :=
  ⟨fun x ↦ (open_or_closed x).resolve_left fun ho ↦ h ⟨x, ho⟩⟩

private theorem side_specialisation {p : X} (hp : IsOpen ({p} : Set X))
    {A B : Set X} (ha : A.Nonempty) (hab : A ∪ B = {p}ᶜ) (hs : SeparatedPair A B) :
    ∃ a ∈ A, IsClosed ({a} : Set X) ∧ p ⤳ a := by
  have hd : Disjoint A B := hs.1.mono_right subset_closure
  have hc : IsClosed (A ∪ B) := hab.symm ▸ hp.isClosed_compl
  have hA : IsClosed A := isClosed_of_closure_subset fun _ hx ↦
    (closure_minimal subset_union_left hc hx).resolve_right fun h ↦ disjoint_left.mp hs.2 h hx
  have hB : IsClosed B := isClosed_of_closure_subset fun _ hx ↦
    (closure_minimal subset_union_right hc hx).resolve_left fun h ↦ disjoint_left.mp hs.1 h hx
  have hne : (A ∩ closure ({p} : Set X)).Nonempty := by
    by_contra hn
    have hd' : Disjoint A (B ∪ closure {p}) :=
      disjoint_union_right.mpr ⟨hd, disjoint_left.mpr fun _ hx hy ↦ hn ⟨_, hx, hy⟩⟩
    have hcov : univ ⊆ A ∪ (B ∪ closure {p}) := by
      rw [← union_assoc, hab]
      exact fun x _ ↦ or_iff_not_imp_left.mpr fun h ↦ subset_closure (not_not.mp h)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ _ _ hA
        (hB.union isClosed_closure) hcov (by rw [hd'.inter_eq, inter_empty]) with h | h
    · exact disjoint_left.mp hd' (h (mem_univ p)) (Or.inr (subset_closure rfl))
    obtain ⟨a, ha⟩ := ha
    exact disjoint_left.mp hd' ha (h (mem_univ a))
  obtain ⟨a, ha, hpa⟩ := hne
  have hspec := specializes_iff_mem_closure.mpr hpa
  refine ⟨a, ha, (open_or_closed a).resolve_left ?_, hspec⟩
  intro ho
  have hn : a ∈ ({p} : Set X)ᶜ := hab ▸ (show a ∈ A ∪ B from Or.inl ha)
  exact hn (show p = a from hspec.mem_open ho rfl).symm

/-- An isolated point in a cut-point space has two distinct closed specialisations. -/
theorem two_closed_specialisations {p : X} (hp : IsOpen ({p} : Set X)) :
    ∃ a b : X, IsClosed ({a} : Set X) ∧ IsClosed ({b} : Set X) ∧ a ≠ b ∧ p ⤳ a ∧ p ⤳ b := by
  obtain ⟨A, B, ha, hb, hab, hs⟩ := exists_separatedPair (cut p)
  obtain ⟨a, ha, hca, hpa⟩ := side_specialisation hp ha hab hs
  obtain ⟨b, hb, hcb, hpb⟩ := side_specialisation hp hb ((union_comm ..).trans hab) hs.symm
  exact ⟨a, b, hca, hcb, fun h ↦ disjoint_left.mp hs.1 (h ▸ ha) (subset_closure hb), hpa, hpb⟩

private theorem t1_of_separate
    (hs : ∀ a b : X, IsClosed ({a} : Set X) → IsClosed ({b} : Set X) → a ≠ b →
      SeparatedNhds ({a} : Set X) {b}) : T1Space X := by
  apply t1_of_no_isolated
  rintro ⟨p, hp⟩
  obtain ⟨a, b, ha, hb, hn, hpa, hpb⟩ := two_closed_specialisations hp
  obtain ⟨U, V, hu, hv, hau, hbv, hd⟩ := hs a b ha hb hn
  exact disjoint_left.mp hd (hpa.mem_open hu (hau rfl)) (hpb.mem_open hv (hbv rfl))

/-- A collectionwise Hausdorff cut-point space is T₁. -/
theorem t1_of_collectionwiseHausdorff [CollectionwiseHausdorffSpace X] : T1Space X := by
  apply t1_of_separate
  intro a b ha hb hn
  obtain ⟨U, V, hu, hv, hau, hbv, hd⟩ := CollectionwiseHausdorffSpace.separate ha hb hn
  exact ⟨U, V, hu, hv, singleton_subset_iff.mpr hau, singleton_subset_iff.mpr hbv, hd⟩

/-- A pseudonormal cut-point space is T₁. -/
theorem t1_of_pseudonormal [PseudonormalSpace X] : T1Space X :=
  t1_of_separate fun a _ ha hb hn ↦
    PseudonormalSpace.out (countable_singleton a) ha hb (disjoint_singleton_left.mpr hn)

/-- A subparacompact cut-point space is T₁. -/
theorem t1_of_subparacompact [SubparacompactSpace X] : T1Space X := by
  apply t1_of_no_isolated
  rintro ⟨p, hp⟩
  obtain ⟨a, b, ha, hb, hn, hpa, hpb⟩ := two_closed_specialisations hp
  obtain ⟨z, hza, hzb⟩ := SubparacompactSpace.common_specialisation hpa hpb
  exact hn ((show z = a from ha.closure_subset hza).symm.trans (hb.closure_subset hzb))

end TopologyByExample.CutPointSpace
