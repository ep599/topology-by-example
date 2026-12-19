/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CutPointSeparation
public import TopologyByExample.Theorems.IsolatedInjectivePaths
import TopologyByExample.Spaces.UnitInterval
import all TopologyByExample.Theorems.BiconnectedFiniteRemoval
import Mathlib.Tactic.TypeStar

/-!
# Injective paths in cut-point spaces

If the endpoints of an injective path cannot be separated, each interior point
admits a side of its cut missing the whole path. These sides are pairwise disjoint,
contradicting the countable chain condition when the space is T₁.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology

namespace TopologyByExample.CutPointSpace

variable {X : Type*} [TopologicalSpace X]

private theorem open_side [T1Space X] {p : X} {A B : Set X} (hc : A ∪ B = {p}ᶜ)
    (hs : SeparatedPair A B) : IsOpen A := by
  have he : A = ({p} : Set X)ᶜ ∩ (closure B)ᶜ := by
    ext z
    rw [← hc]
    exact ⟨fun h ↦ ⟨Or.inl h, disjoint_left.mp hs.1 h⟩,
      fun h ↦ h.1.resolve_right fun hb ↦ h.2 (subset_closure hb)⟩
  rw [he]
  exact isClosed_singleton.isOpen_compl.inter isClosed_closure.isOpen_compl

private theorem on_second_side {p z : X} {A B S : Set X} (hc : A ∪ B = {p}ᶜ)
    (hs : SeparatedPair A B) (hconn : IsPreconnected S) (hmiss : p ∉ S)
    (hz : z ∈ S) (hb : z ∈ B) : S ⊆ B := by
  have hsub : S ⊆ A ∪ B := by
    rw [hc]
    exact fun x hx he ↦ hmiss ((show x = p from he) ▸ hx)
  exact (subset_left_or_right_of_separatedPair hconn hsub hs).resolve_left fun h ↦
    disjoint_left.mp hs.1 (h hz) (subset_closure hb)

variable [CutPointSpace X]

/-- In a T₁ cut-point space satisfying ccc, the endpoints of an injective path have
disjoint open neighbourhoods. -/
theorem separate_of_injective [T1Space X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) {x y : X} (f : Path x y) (hf : Function.Injective f) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  classical
  by_contra hn
  let J := Ioo (0 : unitInterval) 1
  have hside (t : J) : ∃ A B : Set X, IsOpen A ∧ A.Nonempty ∧ A ∪ B = {f t}ᶜ ∧
      SeparatedPair A B ∧ Disjoint A (range f) := by
    obtain ⟨a, b, ha, hb, hc, hs⟩ := exists_separatedPair (cut (f t))
    have hx : x ≠ f t := fun he ↦ t.property.1.ne (hf (f.source.trans he))
    have hy : y ≠ f t := fun he ↦ t.property.2.ne' (hf (f.target.trans he))
    have h : ∃ A B : Set X, A.Nonempty ∧ A ∪ B = {f t}ᶜ ∧ SeparatedPair A B ∧ x ∈ B := by
      rcases (show x ∈ a ∪ b by rw [hc]; exact hx) with h | h
      · exact ⟨b, a, hb, (union_comm ..).trans hc, hs.symm, h⟩
      · exact ⟨a, b, ha, hc, hs, h⟩
    obtain ⟨A, B, hA, hcov, hsep, hxB⟩ := h
    have hd : Disjoint A B := hsep.1.mono_right subset_closure
    have hyB : y ∈ B := (show y ∈ A ∪ B by rw [hcov]; exact hy).resolve_left fun h ↦
      hn ⟨B, A, open_side ((union_comm ..).trans hcov) hsep.symm, open_side hcov hsep,
        hxB, h, hd.symm⟩
    refine ⟨A, B, open_side hcov hsep, hA, hcov, hsep, disjoint_left.mpr ?_⟩
    rintro _ hz ⟨u, rfl⟩
    apply disjoint_left.mp hd hz
    rcases lt_trichotomy u t.val with hut | hut | htu
    · exact on_second_side hcov hsep
        ((isPreconnected_Iio (a := t.val)).image f f.continuous.continuousOn)
        (by rintro ⟨w, hw, he⟩; exact (show w < t.val from hw).ne (hf he))
        ⟨0, t.property.1, f.source⟩ hxB ⟨u, hut, rfl⟩
    · subst u
      have hm : f t ∈ ({f t} : Set X)ᶜ := by rw [← hcov]; exact Or.inl hz
      exact (hm rfl).elim
    · exact on_second_side hcov hsep
        ((isPreconnected_Ioi (a := t.val)).image f f.continuous.continuousOn)
        (by rintro ⟨w, hw, he⟩; exact (show t.val < w from hw).ne' (hf he))
        ⟨1, t.property.2, f.target⟩ hyB ⟨u, htu, rfl⟩
  choose A B ho ha hc hs hm using hside
  have hdis : Pairwise (fun i j : J ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    have hi : f i ∈ B j := by
      have h : f i ∈ A j ∪ B j := by
        rw [hc j]
        exact fun he ↦ hij (Subtype.ext (hf he))
      exact h.resolve_left fun h ↦ disjoint_left.mp (hm j) h (mem_range_self _)
    have hmiss : f j ∉ insert (f i) (A i) := by
      rintro (h | h)
      · exact hij (Subtype.ext (hf h.symm))
      exact disjoint_left.mp (hm i) h (mem_range_self _)
    have hpc := isPreconnected_insert_of_separatedPair ((union_comm ..).trans (hc i)) (hs i).symm
    have hsub := on_second_side (hc j) (hs j) hpc hmiss (mem_insert _ _) hi
    exact ((hs j).1.mono_right subset_closure).symm.mono_left ((subset_insert _ _).trans hsub)
  have hcount : (range A).Countable := by
    apply hccc
    · rintro _ ⟨i, rfl⟩
      exact ⟨ho i, ha i⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hdis (fun he ↦ hij (congrArg A he))
  have hinj : Function.Injective A := by
    intro i j he
    by_contra hij
    obtain ⟨z, hz⟩ := ha i
    exact disjoint_left.mp (hdis hij) hz (he ▸ hz)
  have hJ : Countable J := countable_univ_iff.mp
    ((hcount.preimage hinj).mono fun j _ ↦ show A j ∈ range A from mem_range_self j)
  exact UnitInterval.not_countable_Ioo zero_lt_one (Set.countable_coe_iff.mp hJ)

/-- An injectively path connected cut-point space satisfying ccc is Hausdorff. -/
theorem t2_of_injectivelyPathConnected [InjectivelyPathConnectedSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : T2Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have : T1Space X := t1_of_no_isolated (by
    intro hi
    have : Subsingleton X := subsingleton_of_injectivelyPathConnected_isolated
    exact hxy (Subsingleton.elim x y))
  obtain ⟨f, hf⟩ := InjectivelyPathConnectedSpace.exists_injective_path x y hxy
  exact separate_of_injective hccc f hf

/-- A locally injectively path connected cut-point space satisfying ccc is
locally Hausdorff. -/
theorem locallyHausdorff_of_locallyInjectivelyPathConnected
    [LocallyInjectivelyPathConnectedSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : LocallyHausdorffSpace X := by
  have : T1Space X := ⟨fun x ↦ (open_or_closed x).elim
    isClosed_singleton_of_locallyInjectivelyPathConnected id⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, hv, hxv, -, hi⟩ := LocallyInjectivelyPathConnectedSpace.exists_open x univ
    isOpen_univ (mem_univ x)
  refine ⟨V, hv.mem_nhds hxv, ⟨fun a b hab ↦ ?_⟩⟩
  obtain ⟨f, hf⟩ := InjectivelyPathConnectedSpace.exists_injective_path a b hab
  obtain ⟨U, W, hu, hw, ha, hb, hd⟩ :=
    separate_of_injective hccc (f.map continuous_subtypeVal) (Subtype.val_injective.comp hf)
  exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' W, hu.preimage continuous_subtypeVal,
    hw.preimage continuous_subtypeVal, ha, hb, hd.preimage _⟩

end TopologyByExample.CutPointSpace
