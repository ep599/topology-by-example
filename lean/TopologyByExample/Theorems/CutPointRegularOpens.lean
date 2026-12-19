/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CutPoints
public import TopologyByExample.Theorems.SeparationMore
import Mathlib.Tactic.TypeStar

/-!
# Regular open separators in cut-point spaces

In a T₁ cut-point space the regularisation of either side of a cut must
still omit the cut point, by connectedness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology

namespace TopologyByExample.CutPointSpace

variable {X : Type*} [TopologicalSpace X] [CutPointSpace X] [T1Space X]

/-- A T₁ cut-point space is semi-Hausdorff. -/
theorem semiHausdorff : SemiHausdorffSpace X := by
  constructor
  intro x y hxy
  have h := cut y
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨u, v, hu, hv, hc, hnu, hnv, hd⟩ := h
  have aux (A B : Set X) (ha : IsOpen A) (hb : IsOpen B) (hna : x ∈ A) (hnb : B.Nonempty)
      (hdis : Disjoint A B) (hcov : {y}ᶜ ⊆ A ∪ B) :
      ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ y ∉ U := by
    have hsub := interior_maximal subset_closure ha
    refine ⟨_, isRegularOpen_interior_closure A, hsub hna, ?_⟩
    intro hy
    have hcover : univ ⊆ interior (closure A) ∪ B := by
      intro z _
      by_cases he : z = y
      · exact Or.inl (he.symm ▸ hy)
      exact (hcov he).imp_left fun h ↦ hsub h
    obtain ⟨z, -, hz, hzb⟩ := isPreconnected_univ _ _ isOpen_interior hb hcover
      ⟨x, mem_univ _, hsub hna⟩ (by rwa [univ_inter])
    obtain ⟨w, hwb, hwa⟩ := mem_closure_iff.mp (interior_subset hz) B hb hzb
    exact disjoint_left.mp hdis hwa hwb
  have hdis : Disjoint ({y}ᶜ ∩ u) ({y}ᶜ ∩ v) :=
    disjoint_left.mpr fun z hz hz' ↦ notMem_empty z (hd ▸
      (show z ∈ ({y} : Set X)ᶜ ∩ (u ∩ v) from ⟨hz.1, hz.2, hz'.2⟩))
  have hcov : ({y} : Set X)ᶜ ⊆ ({y}ᶜ ∩ u) ∪ ({y}ᶜ ∩ v) := fun _ hz ↦
    (hc hz).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)
  rcases hcov hxy with hx | hx
  · exact aux _ _ (isOpen_compl_singleton.inter hu) (isOpen_compl_singleton.inter hv)
      hx hnv hdis hcov
  exact aux _ _ (isOpen_compl_singleton.inter hv) (isOpen_compl_singleton.inter hu)
    hx hnu hdis.symm (hcov.trans (union_comm ..).subset)

end TopologyByExample.CutPointSpace
