/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CoverGames
public import TopologyByExample.Theorems.PointGames
import all TopologyByExample.Theorems.PointGames
import all TopologyByExample.Theorems.LeafBundle027
import TopologyByExample.Theorems.SparseTwin081
import Mathlib.Tactic.TypeStar

/-!
# Compact neighbourhoods in k-Menger W-spaces

If a point has no compact neighbourhood, construct a countable set on
which no neighbourhood trace has a compact bound. The neighbourhood
strategy gives a countable base for these traces, contradicting k-Menger
selection by the compactness of converging finite blocks.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology Filter TopologicalSpace

namespace TopologyByExample.CoverGames

variable {X : Type*} [TopologicalSpace X]

private def Escapes (A : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ¬ A ⊆ K

private theorem legal_of_escapes {A : Set X} (h : Escapes A) :
    Legal .compact ((fun y ↦ (closure ({y} : Set X))ᶜ) '' A) := by
  have hne : A.Nonempty := by
    obtain ⟨y, hy, -⟩ := not_subset.mp (h _ isCompact_empty)
    exact ⟨y, hy⟩
  refine ⟨hne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact isClosed_closure.isOpen_compl
  · rintro _ ⟨y, -, he⟩
    change (closure ({y} : Set X))ᶜ = univ at he
    exact (show y ∈ (closure ({y} : Set X))ᶜ by rw [he]; trivial) (subset_closure rfl)
  intro K hk
  obtain ⟨y, hy, hn⟩ := not_subset.mp (h _ (IsCompact.saturation hk))
  exact ⟨_, mem_image_of_mem _ hy, fun z hz he ↦ hn (mem_saturation_iff.mpr ⟨z, hz, he⟩)⟩

private theorem countable_escapes (h : CountableSubcover .compact X)
    {A : Set X} (ha : Escapes A) :
    ∃ E ⊆ A, E.Countable ∧ Escapes E := by
  obtain ⟨V, hv, hc, hk⟩ := h.out _ (legal_of_escapes ha)
  choose y hy he using fun w : V ↦
    show ∃ y ∈ A, (closure ({y} : Set X))ᶜ = w.val from hv w.property
  have := hc.to_subtype
  refine ⟨range y, range_subset_iff.mpr hy, countable_range _, ?_⟩
  intro K hK hs
  obtain ⟨w, hw, hkw⟩ := hk K hK
  have hm : y ⟨w, hw⟩ ∈ w := hkw (hs (mem_range_self _))
  exact (show y ⟨w, hw⟩ ∈ (closure ({y ⟨w, hw⟩} : Set X))ᶜ from
    (he ⟨w, hw⟩).symm ▸ hm) (subset_closure rfl)

private theorem trace_escapes [hW : WSpace X] (h : CountableSubcover .compact X)
    {x : X} (hx : ∀ U ∈ 𝓝 x, Escapes U) :
    ∃ D : Set X, D.Countable ∧ ∀ V ∈ 𝓝[D] x, Escapes V := by
  obtain ⟨U, hu, hw⟩ := hW.out x
  choose E he hc hb using fun n t ↦ countable_escapes h (hx _ (hu n t))
  let step (A : Set X) := A ∪ ⋃ n, ⋃ t : Fin n → A, E n (Subtype.val ∘ t)
  let L : ℕ → Set X := Nat.rec ∅ (fun _ ↦ step)
  have hL (m : ℕ) : (L m).Countable := by
    induction m with
    | zero => exact countable_empty
    | succ m ih =>
      have := ih.to_subtype
      exact ih.union (countable_iUnion fun n ↦ countable_iUnion fun t ↦ hc n _)
  have hmono : Monotone L := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  let D := ⋃ m, L m
  have hkeep (n) (t : Fin n → D) : E n (Subtype.val ∘ t) ⊆ D := by
    choose a ha using fun i ↦ mem_iUnion.mp (show (t i).val ∈ ⋃ m, L m from (t i).property)
    obtain ⟨m, hm⟩ := (finite_range a).bddAbove
    let t' (i : Fin n) : L m := ⟨(t i).val, hmono (hm (mem_range_self i)) (ha i)⟩
    intro y hy
    have hnext : y ∈ L (m + 1) := .inr (mem_iUnion₂.mpr ⟨n, t', hy⟩)
    exact mem_iUnion.mpr ⟨m + 1, hnext⟩
  refine ⟨D, countable_iUnion hL, ?_⟩
  intro V hv K hk hs
  have hstep (n) (t : Fin n → D) :
      {y : D | y.val ∈ U n (Subtype.val ∘ t) ∧ y.val ∉ K}.Nonempty := by
    obtain ⟨y, hy, hn⟩ := not_subset.mp (hb n (Subtype.val ∘ t) K hk)
    exact ⟨⟨y, hkeep n t hy⟩, he _ _ hy, hn⟩
  obtain ⟨s, hplay⟩ := WSpace.play _ hstep
  have ht := hw (Subtype.val ∘ s) fun n ↦ (hplay n).1
  obtain ⟨W, hw', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_mem_set.mpr hw')).exists
  exact (hplay n).2 (hs (hsub ⟨hn, (s n).property⟩))

private theorem compact_trace_blocks {x : X} {S : Set X} {U D : ℕ → Set X}
    (hu : (𝓝[S] x).HasAntitoneBasis U) (hd : ∀ n, D n ⊆ U n) (hf : ∀ n, (D n).Finite) :
    IsCompact (insert x (⋃ n, D n)) := by
  classical
  refine isCompact_of_finite_subcover fun {ι} W hw hc ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_insert _ _))
  obtain ⟨N, hN⟩ := hu.mem_iff.mp (mem_nhdsWithin_of_mem_nhds ((hw i).mem_nhds hi))
  have he : (⋃ n ∈ Iio N, D n).Finite := (finite_Iio N).biUnion fun n _ ↦ hf n
  obtain ⟨s, hs⟩ := he.isCompact.elim_finite_subcover W hw
    (fun y hy ↦ hc (.inr (iUnion₂_subset (fun n _ ↦ subset_iUnion D n) hy)))
  refine ⟨insert i s, fun y hy ↦ mem_iUnion₂.mpr ?_⟩
  rcases hy with rfl | hy
  · exact ⟨i, Finset.mem_insert_self _ _, hi⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  rcases lt_or_ge n N with h | h
  · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp (hs (mem_iUnion₂.mpr ⟨n, h, hn⟩))
    exact ⟨j, Finset.mem_insert_of_mem hj, hy⟩
  · exact ⟨i, Finset.mem_insert_self _ _, hN (hu.antitone h (hd n hn))⟩

/-- Every point of a k-Menger W-space has a compact neighbourhood. -/
theorem weaklyLocallyCompact_of_wSpace_kMenger [WSpace X]
    (h : Wins .compact .fin .sequence X) : WeaklyLocallyCompactSpace X := by
  constructor
  intro x
  by_contra! hn
  have hx (U) (hu : U ∈ 𝓝 x) : Escapes U :=
    fun K hk hs ↦ hn K hk (mem_of_superset hu hs)
  obtain ⟨D, hc, hb⟩ := trace_escapes h.countable hx
  have := WSpace.countably_generated x D hc
  obtain ⟨U, hu⟩ := (𝓝[D] x).exists_antitone_basis
  let V (n : ℕ) := (fun y ↦ (closure ({y} : Set X))ᶜ) '' U n
  have hv (n : ℕ) : Legal .compact (V n) := legal_of_escapes (hb _ (hu.mem n))
  obtain ⟨F, -, hw⟩ := h.out
  obtain ⟨hf, hcov⟩ := hw V hv
  have : Nonempty X := ⟨x⟩
  choose! y hy he using fun n w (hw : w ∈ F V n) ↦
    show ∃ y ∈ U n, (closure ({y} : Set X))ᶜ = w from (hf n).1 hw
  have hk := compact_trace_blocks (D := fun n ↦ y n '' F V n) hu
    (fun n ↦ image_subset_iff.mpr fun w hw ↦ hy n w hw)
    (fun n ↦ (show (F V n).Finite from (hf n).2).image _)
  obtain ⟨w, hw, hsub⟩ := hcov _ hk
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  have hyw := hsub (.inr (mem_iUnion.mpr ⟨n, mem_image_of_mem (y n) hn⟩))
  have hmiss : y n w ∈ (closure ({y n w} : Set X))ᶜ := (he n w hn).symm ▸ hyw
  exact hmiss (subset_closure rfl)

end TopologyByExample.CoverGames
