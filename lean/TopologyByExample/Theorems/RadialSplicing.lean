/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.ChoquetSplicing
public import TopologyByExample.Theorems.SubparacompactPaths
import Mathlib.Tactic.TypeStar

/-!
# Pseudoradial tests for splicing injective paths

If a transfinite sequence in a common-specialisation class escapes that class,
the stages of a subparacompact refinement witnessing unique membership must
tend to infinity. This gives an ordinary sequence escaping the class. Thus a
compact test controls the common-specialisation classes in pseudoradial spaces.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology
open scoped OnePoint

namespace TopologyByExample.SubparacompactSpace

variable {X : Type*} [TopologicalSpace X] [hsp : SubparacompactSpace X]

/-- Each singleton closure has a least point in the specialisation preorder. -/
theorem exists_least (x : X) : ∃ p ∈ closure ({x} : Set X), ∀ y ∈ closure ({x} : Set X), y ⤳ p := by
  by_contra! hn
  let A := closure ({x} : Set X)
  let U : Set (Set X) := {u | IsOpen u ∧ ¬ A ⊆ u}
  have hc : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun p ↦ mem_sUnion.mpr ?_
    by_cases hp : p ∈ A
    · obtain ⟨y, hy, hyp⟩ := hn p hp
      exact ⟨(closure {y})ᶜ, ⟨isClosed_closure.isOpen_compl,
        fun h ↦ h hy (subset_closure rfl)⟩, mt specializes_iff_mem_closure.mpr hyp⟩
    exact ⟨Aᶜ, ⟨isClosed_closure.isOpen_compl, fun h ↦ h (show x ∈ A from subset_closure rfl)
      (subset_closure rfl)⟩, hp⟩
  obtain ⟨V, hv, hs⟩ := hsp.refineCover U (fun _ h ↦ h.1) hc
  obtain ⟨n, hn⟩ := hs x
  obtain ⟨v, hnv, hxv⟩ := Refinements.member (hv n).cover x
  obtain ⟨u, hu, hvu⟩ := (hv n).refines v hnv
  refine hu.2 fun y hy ↦ hvu ?_
  obtain ⟨w, hnw, hyw⟩ := Refinements.member (hv n).cover y
  rwa [hn ⟨hnv, hxv⟩ ⟨hnw, (specializes_iff_mem_closure.mpr hy).mem_open
    ((hv n).isOpen _ hnw) hyw⟩]

/-- A net indexed by a linear order that leaves a common-specialisation class
in the limit has a countable cofinal sequence of indices. -/
theorem countable_cofinal_of_exit {I : Type*} [Nonempty I] [LinearOrder I]
    {x z : X} {f : I → X} (ht : Tendsto f atTop (𝓝 z))
    (hf : ∀ i, (closure {x} ∩ closure {f i}).Nonempty)
    (hz : ¬ (closure {x} ∩ closure {z}).Nonempty) :
    ∃ b : ℕ → I, Tendsto b atTop atTop := by
  let U : Set (Set X) := {(closure {x})ᶜ, (closure {z})ᶜ}
  have ho : ∀ u ∈ U, IsOpen u := by
    rintro u (rfl | rfl) <;> exact isClosed_closure.isOpen_compl
  have hc : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun t ↦ mem_sUnion.mpr ?_
    by_cases hx : t ∈ closure ({x} : Set X)
    · exact ⟨_, Or.inr rfl, fun h ↦ hz ⟨t, hx, h⟩⟩
    exact ⟨_, Or.inl rfl, hx⟩
  obtain ⟨V, hv, hs⟩ := hsp.refineCover U ho hc
  have hbad (n : ℕ) : ∀ᶠ i in atTop, ¬ {v ∈ V n | f i ∈ v}.Subsingleton := by
    obtain ⟨v, hnv, hzv⟩ := Refinements.member (hv n).cover z
    filter_upwards [ht ((hv n).isOpen _ hnv |>.mem_nhds hzv)] with i hi
    intro h
    obtain ⟨p, hp, hip⟩ := hf i
    obtain ⟨w, hnw, hpw⟩ := Refinements.member (hv n).cover p
    have hw := (hv n).isOpen _ hnw
    have he := h ⟨hnv, hi⟩ ⟨hnw, (specializes_iff_mem_closure.mpr hip).mem_open hw hpw⟩
    have hxv : x ∈ v := he.symm ▸ (specializes_iff_mem_closure.mpr hp).mem_open hw hpw
    obtain ⟨u, (rfl | rfl), hsub⟩ := (hv n).refines v hnv
    · exact hsub hxv (subset_closure rfl)
    · exact hsub hzv (subset_closure rfl)
  choose b hb using fun m ↦ eventually_atTop.1
    ((eventually_all_finite (finite_Iic m)).mpr (fun n _ ↦ hbad n))
  refine ⟨b, tendsto_atTop.2 fun i ↦ ?_⟩
  obtain ⟨n, hn⟩ := hs (f i)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact le_of_not_gt fun hi ↦ hb m i hi.le n hm hn

variable [RadialMore.Pseudo X]

private theorem closed_sections
    (h : ∀ {p z : X} {f : ℕ → X}, Tendsto f atTop (𝓝 z) → (∀ i, f i ⤳ p) →
      (closure {p} ∩ closure {z}).Nonempty) (x : X) :
    IsClosed {y | (closure {x} ∩ closure {y}).Nonempty} := by
  obtain ⟨p, hp, hleast⟩ := exists_least x
  apply RadialMore.Pseudo.out
  intro S _ _ _ hs z ht
  by_contra hz
  obtain ⟨b, hb⟩ := countable_cofinal_of_exit ht (fun i ↦ hs i.property) hz
  obtain ⟨y, hyp, hyz⟩ := h (p := p) (ht.comp hb) (fun n ↦ by
    obtain ⟨w, hwx, hw⟩ := hs (b n).property
    exact (specializes_iff_mem_closure.mpr hw).trans (hleast w hwx))
  exact hz ⟨y, closure_minimal (singleton_subset_iff.mpr hp) isClosed_closure hyp, hyz⟩

private theorem paths_of_contact
    (h : ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [RegularSpace K] {f g : K → X},
      Continuous f → Continuous g → ∀ {t : K}, t ∈ closure {s | ∃ z, z ⤳ f s ∧ z ⤳ g s} →
      (closure {f t} ∩ closure {g t}).Nonempty)
    [PreconnectedSpace X] [LocallyInjectivelyPathConnectedSpace X] :
    InjectivelyPathConnectedSpace X := by
  have hc (x : X) : IsClosed {y | (closure {x} ∩ closure {y}).Nonempty} := by
    apply closed_sections _ x
    intro p z f ht hp
    let g (w : OnePoint ℕ) := OnePoint.elim w z f
    have hg : Continuous g := (OnePoint.continuous_iff_from_nat _).mpr ht
    refine h (continuous_const (y := p)) hg (t := ∞)
      (closure_mono ?_ (OnePoint.denseRange_coe ∞))
    rintro _ ⟨n, rfl⟩
    exact ⟨f n, hp n, specializes_rfl⟩
  refine IsSplicingContact.injectivelyPathConnected
    (Contact := fun x y ↦ (closure {x} ∩ closure {y}).Nonempty)
    ⟨fun {x y} h ↦ ⟨x, subset_closure rfl, subset_closure h⟩, fun h ↦ h, hc, ?_, ?_⟩
  · intro y
    simpa only [inter_comm] using hc y
  intro f g hf hg t ht
  refine h (hf.comp continuous_fst) (hg.comp continuous_snd) (closure_mono ?_ ht)
  rintro p (h | h)
  · exact ⟨g p.2, specializes_iff_mem_closure.mpr h, specializes_rfl⟩
  · exact ⟨f p.1, specializes_rfl, specializes_iff_mem_closure.mpr h⟩

variable [CoherentSpace X] [PreconnectedSpace X] [LocallyInjectivelyPathConnectedSpace X]

/-- In a pseudoradial subparacompact space, coherence and strong Choquet
suffice to splice injective paths. -/
theorem paths_of_choquet [StronglyChoquetSpace X] : InjectivelyPathConnectedSpace X := by
  apply paths_of_contact
  intro K _ _ _ f g hf hg t ht
  exact StronglyChoquetSpace.common_specialisation_of_contact hf hg ht

/-- In a pseudoradial subparacompact space, coherence and well-filteredness
suffice to splice injective paths. -/
theorem paths_of_wellFiltered [WellFilteredSpace X] : InjectivelyPathConnectedSpace X := by
  apply paths_of_contact
  intro K _ _ _ f g hf hg t ht
  obtain ⟨_, hx, hy⟩ := (isClosed_common_generalisation hf hg).closure_subset_iff.mpr
    Subset.rfl ht
  exact common_specialisation hx hy

end TopologyByExample.SubparacompactSpace
