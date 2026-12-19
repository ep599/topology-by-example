/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Perfect
public import TopologyByExample.Theorems.PolishSpacesProperties
import TopologyByExample.Theorems.Consolidated.TbeOp0381

/-!
# Orbits of finite pointwise stabilizers in countable dense homogeneous spaces

Given a countable set `D` and a countable dense set `E`, a homeomorphism carries `D` into `E`
fixing a prescribed finite set disjoint from `D`. We close a countable set under the images of
`D` by representatives of finite partial homeomorphisms. In a separable perfect T₁ space the
orbits of this stabilizer off the fixed set are open, so each connected set missing the fixed
set lies in a single orbit.

The orbit argument is adapted from the proof of the unordered-pair theorem in `TbeOp2122`,
following J. van Mill, *On countable dense and n-homogeneity*.
That proof was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver.
This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.CdhStabilizer

variable {X : Type*} [TopologicalSpace X]

/-- In a CDH space we can carry a countable set into any countable dense set, fixing
a prescribed finite set disjoint from the first set pointwise. -/
public theorem exists_homeomorph_fixing_finset_subset [CountableDenseHomogeneousSpace X]
    (F : Finset X) {D E : Set X}
    (hDc : D.Countable) (hDF : D ⊆ (F : Set X)ᶜ)
    (hEc : E.Countable) (hEd : Dense E) :
    ∃ f : X ≃ₜ X, (∀ x ∈ F, f x = x) ∧ f '' D ⊆ E := by
  classical
  -- Fix a representative for each possible image of the ordered tuple of points of F.
  have rep (u : F → X) : ∃ f : X ≃ₜ X,
      (∃ g : X ≃ₜ X, ∀ x : F, g x = u x) → ∀ x : F, f x = u x := by
    by_cases h : ∃ g : X ≃ₜ X, ∀ x : F, g x = u x
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨Homeomorph.refl X, fun he ↦ (h he).elim⟩
  choose e he using rep
  -- Enlarge E so all representatives with tuple in M send D into M.
  let op (s : Finset X) : Set X := ⋃ u : F → s, e (fun x ↦ u x) '' D
  have hc (s : Finset X) : (op s).Countable :=
    countable_iUnion fun u : F → s ↦ hDc.image (e (fun x ↦ u x))
  obtain ⟨M, hEM, hMc, hM⟩ := ScreenableDowker.exists_countable_closed
    (fun _ ↦ op) (fun _ ↦ hc) hEc
  obtain ⟨g, hg⟩ := CountableDenseHomogeneousSpace.out ((F : Set X) ∪ E) M
    (F.countable_toSet.union hEc) (hEd.mono subset_union_right) hMc (hEd.mono hEM)
  let u : F → F.image g := fun x ↦ ⟨g x, Finset.mem_image_of_mem _ x.property⟩
  let f := e (fun x ↦ u x)
  have hfg (x : X) (hx : x ∈ F) : f x = g x := he _ ⟨g, fun _ ↦ rfl⟩ ⟨x, hx⟩
  have hs : (↑(F.image g) : Set X) ⊆ M := by
    rw [Finset.coe_image, ← hg]
    exact image_mono subset_union_left
  have hf : f '' D ⊆ M := (subset_iUnion (fun v : F → F.image g ↦ e (fun x ↦ v x) '' D) u).trans
    (hM 0 _ hs)
  refine ⟨f.trans g.symm, fun x hx ↦ ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hfg x hx, g.symm_apply_apply]
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨x, hx, hxe⟩ := (show f d ∈ g '' ((F : Set X) ∪ E) by
    rw [hg]
    exact hf (mem_image_of_mem _ hd))
  rw [Homeomorph.trans_apply, ← hxe, g.symm_apply_apply]
  exact hx.resolve_left fun hxF ↦ hDF hd ((f.injective ((hfg x hxF).trans hxe)) ▸ hxF)

variable [CountableDenseHomogeneousSpace X]

private theorem closure_inter_subset (F : Finset X) {D B : Set X}
    (hDc : D.Countable) (hDd : Dense D) (hDF : D ⊆ (F : Set X)ᶜ)
    (hB : ∀ g : X ≃ₜ X, (∀ z ∈ F, g z = z) → ∀ z, g z ∈ B ↔ z ∈ B) :
    closure (D ∩ B) ∩ (F : Set X)ᶜ ⊆ B := by
  let E := D ∩ B
  let A := E ∪ (D \ closure E)
  have hAD : A ⊆ D := union_subset inter_subset_left sdiff_subset
  have hAd : Dense A := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨d, hdU, hd⟩ := hDd.inter_open_nonempty U hU hne
    by_cases h : d ∈ closure E
    · obtain ⟨e, heU, he⟩ := mem_closure_iff.mp h U hU hdU
      exact ⟨e, heU, Or.inl he⟩
    exact ⟨d, hdU, Or.inr ⟨hd, h⟩⟩
  rintro p ⟨hp, hpF⟩
  obtain ⟨g, hg, hga⟩ := exists_homeomorph_fixing_finset_subset F (hDc.insert p)
    (insert_subset hpF hDF) (hDc.mono hAD) hAd
  have hE : g '' E ⊆ E := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨hAD (hga ⟨d, mem_insert_of_mem _ hd.1, rfl⟩), (hB g hg d).mpr hd.2⟩
  have hgp : g p ∈ closure E := by
    apply closure_mono hE
    rw [← g.image_closure]
    exact mem_image_of_mem _ hp
  apply (hB g hg p).mp
  exact ((hga ⟨p, mem_insert _ _, rfl⟩).resolve_right fun h ↦ h.2 hgp).2

variable [T1Space X] [PerfectSpace X] [SeparableSpace X]

/-- Off a finite set, any set invariant under its pointwise stabilizer is open. -/
public theorem isOpen_of_invariant (F : Finset X) {B : Set X}
    (hB : ∀ g : X ≃ₜ X, (∀ z ∈ F, g z = z) → ∀ z, g z ∈ B ↔ z ∈ B) :
    IsOpen (B ∩ (F : Set X)ᶜ) := by
  obtain ⟨D₀, hc, hd⟩ := exists_countable_dense X
  let D := D₀ \ (F : Set X)
  have hDc : D.Countable := hc.mono sdiff_subset
  have hDd : Dense D := hd.sdiff_finset F
  have hDF : D ⊆ (F : Set X)ᶜ := fun _ hx ↦ hx.2
  have h₁ := closure_inter_subset F hDc hDd hDF hB
  have h₂ := closure_inter_subset F hDc hDd hDF
    (B := Bᶜ) fun g hg z ↦ not_congr (hB g hg z)
  have heq : B ∩ (F : Set X)ᶜ = (closure (D ∩ Bᶜ))ᶜ ∩ (F : Set X)ᶜ := by
    apply Subset.antisymm
    · exact fun _ hx ↦ ⟨fun hc ↦ h₂ ⟨hc, hx.2⟩ hx.1, hx.2⟩
    rintro x ⟨hx, hxF⟩
    have hm : x ∈ closure (D ∩ B) ∪ closure (D ∩ Bᶜ) := by
      rw [← closure_union, ← inter_union_distrib_left, union_compl_self, inter_univ]
      exact hDd x
    exact ⟨h₁ ⟨hm.resolve_right hx, hxF⟩, hxF⟩
  rw [heq]
  exact isClosed_closure.isOpen_compl.inter F.finite_toSet.isClosed.isOpen_compl

/-- Every nontrivial component of the complement of a finite set is open. -/
public theorem isOpen_connectedComponentIn_of_nontrivial (F : Finset X) {x : X}
    (hne : (connectedComponentIn (F : Set X)ᶜ x).Nontrivial) :
    IsOpen (connectedComponentIn (F : Set X)ᶜ x) := by
  classical
  let C := connectedComponentIn (F : Set X)ᶜ x
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  -- Fix another point of this component to make it invariant.
  obtain ⟨y, hy, hyz⟩ := hne.exists_ne z
  have hyF := connectedComponentIn_subset _ _ hy
  have hzF := connectedComponentIn_subset _ _ hz
  have hinv (g : X ≃ₜ X) (hg : ∀ w ∈ insert y F, g w = w) (w : X) :
      g w ∈ C ↔ w ∈ C := by
    have hF : Set.EqOn g id (F : Set X) := fun w hw ↦ hg _ (Finset.mem_insert_of_mem hw)
    have he : g '' C = C := by
      dsimp only [C]
      rw [connectedComponentIn_eq hy, g.image_connectedComponentIn hyF, image_compl_eq g.bijective,
        hF.image_eq_self, hg y (Finset.mem_insert_self _ _)]
    exact (show g w ∈ C ↔ g w ∈ g '' C by rw [he]).trans g.injective.mem_set_image
  refine ⟨_, inter_subset_left, isOpen_of_invariant (insert y F) hinv, hz, ?_⟩
  exact fun h ↦ (Finset.mem_insert.mp h).elim (fun e ↦ hyz e.symm) hzF

/-- The pointwise stabilizer of a finite set can move any point of a connected subset of
its complement to any other point of that subset. -/
public theorem exists_homeomorph_fixing_of_mem_preconnected
    (F : Finset X) {S : Set X} (hS : IsPreconnected S) (hSF : S ⊆ (F : Set X)ᶜ)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ g : X ≃ₜ X, (∀ z ∈ F, g z = z) ∧ g x = y := by
  let B : Set X := {w | ∃ g : X ≃ₜ X, (∀ z ∈ F, g z = z) ∧ g x = w}
  have hB (g : X ≃ₜ X) (hg : ∀ z ∈ F, g z = z) (w : X) : g w ∈ B ↔ w ∈ B := by
    constructor
    · rintro ⟨k, hk, he⟩
      refine ⟨k.trans g.symm, fun z hz ↦ ?_, ?_⟩
      · rw [Homeomorph.trans_apply, hk z hz, g.symm_apply_eq, hg z hz]
      rw [Homeomorph.trans_apply, he, g.symm_apply_apply]
    rintro ⟨k, hk, rfl⟩
    exact ⟨k.trans g, fun z hz ↦ by rw [Homeomorph.trans_apply, hk z hz, hg z hz], rfl⟩
  have hopen := isOpen_of_invariant F hB
  have hclosed := isOpen_of_invariant F (B := Bᶜ) fun g hg w ↦ not_congr (hB g hg w)
  have hcover : S ⊆ B ∩ (F : Set X)ᶜ ∪ Bᶜ ∩ (F : Set X)ᶜ := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    exact hSF
  by_contra h
  obtain ⟨_, _, ⟨hz, _⟩, hn, _⟩ := hS _ _ hopen hclosed hcover
    ⟨x, hx, ⟨Homeomorph.refl X, fun _ _ ↦ rfl, rfl⟩, hSF hx⟩ ⟨y, hy, h, hSF hy⟩
  exact hn hz

end TopologyByExample.CdhStabilizer
