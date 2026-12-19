/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UrysohnsLemma

/-!
# Interpolation on a cover of multiplicity at most two

Choose points in the members of a path-connected target cover. On regions where two
source sets meet, interpolate along a path in the union of the two corresponding target
sets. The pieces agree where just one source set is present.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology unitInterval

namespace TopologyByExample.GraphApprox

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {m : ℕ}
  {W : Fin m → Set Y} {U : Fin m → Set Z}

private def cell (W : Fin m → Set Y) (i j : Fin m) : Set Y :=
  {y | ∀ k, y ∈ W k → k = i ∨ k = j}

private theorem closed_cell (hw : ∀ i, IsOpen (W i)) (i j : Fin m) :
    IsClosed (cell W i j) := by
  have he : cell W i j = ⋂ k : Fin m, ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j), (W k)ᶜ := by
    ext y
    simp only [cell, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    grind
  rw [he]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ (hw k).isClosed_compl

private abbrev Pair (W : Fin m → Set Y) :=
  {p : Fin m × Fin m // p.1 ≤ p.2 ∧ (W p.1 ∩ W p.2).Nonempty}

omit [TopologicalSpace Y] in
private theorem pair_cover (hc : ∀ y, ∃ i, y ∈ W i)
    (hr : ∀ y, {i | y ∈ W i}.ncard ≤ 2) (y : Y) :
    ∃ p : Pair W, y ∈ cell W p.val.1 p.val.2 := by
  rcases (hr y).eq_or_lt with h | h
  · obtain ⟨i, j, _, he⟩ := ncard_eq_two.mp h
    have hh (k : Fin m) : y ∈ W k ↔ k = i ∨ k = j := Set.ext_iff.mp he k
    have hi := (hh i).mpr (Or.inl rfl)
    have hj := (hh j).mpr (Or.inr rfl)
    rcases le_total i j with hij | hji
    · exact ⟨⟨(i, j), hij, y, hi, hj⟩, fun k ↦ (hh k).mp⟩
    · exact ⟨⟨(j, i), hji, y, hj, hi⟩, fun k h ↦ ((hh k).mp h).symm⟩
  obtain ⟨i, hi⟩ := hc y
  have hs : {k | y ∈ W k}.Subsingleton := ncard_le_one_iff_subsingleton.mp (by omega)
  exact ⟨⟨(i, i), le_rfl, y, hi, hi⟩, fun k hk ↦ Or.inl (hs hk hi)⟩

omit [TopologicalSpace Y] in
private theorem singleton_or_both {y : Y} {i j : Fin m} (h : y ∈ cell W i j) :
    y ∈ cell W i i ∨ y ∈ cell W j j ∨ (y ∈ W i ∧ y ∈ W j) := by
  by_cases hi : y ∈ W i
  · by_cases hj : y ∈ W j
    · exact Or.inr (Or.inr ⟨hi, hj⟩)
    exact Or.inl fun k hk ↦ Or.inl ((h k hk).resolve_right (fun he ↦ hj (he ▸ hk)))
  exact Or.inr (Or.inl fun k hk ↦ Or.inl ((h k hk).resolve_left (fun he ↦ hi (he ▸ hk))))

private theorem interpolation_piece [NormalSpace Y]
    (hw : ∀ i, IsOpen (W i)) (hc : ∀ y, ∃ i, y ∈ W i)
    (hu : ∀ i, IsPathConnected (U i)) (c : Fin m → Z) (hcU : ∀ i, c i ∈ U i)
    (i j : Fin m) (hij : (U i ∩ U j).Nonempty) :
    ∃ g : C(Y, Z), (∀ y, g y ∈ U i ∪ U j) ∧
      (∀ y ∈ cell W i i, g y = c i) ∧ (∀ y ∈ cell W j j, g y = c j) := by
  by_cases he : i = j
  · subst j
    exact ⟨ContinuousMap.const _ (c i), fun _ ↦ Or.inl (hcU i),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hd : Disjoint (cell W i i) (cell W j j) := by
    apply disjoint_left.mpr
    intro y hi hj
    obtain ⟨k, hk⟩ := hc y
    exact he (((hi k hk).elim id id).symm.trans ((hj k hk).elim id id))
  obtain ⟨t, ht, ht', hv⟩ := exists_continuous_zero_one_of_isClosed
    (closed_cell hw i i) (closed_cell hw j j) hd
  let s : C(Y, I) := ⟨fun y ↦ ⟨t y, hv y⟩, t.continuous.subtype_mk _⟩
  obtain ⟨p, hp⟩ := ((hu i).union (hu j) hij).joinedIn (c i) (Or.inl (hcU i))
    (c j) (Or.inr (hcU j))
  refine ⟨p.toContinuousMap.comp s, fun y ↦ hp (s y), ?_, ?_⟩
  · intro y hy
    exact (congrArg p (show s y = 0 from Subtype.ext (ht hy))).trans p.source
  · intro y hy
    exact (congrArg p (show s y = 1 from Subtype.ext (ht' hy))).trans p.target

/-- Interpolate into path-connected sets on a finite open cover of multiplicity at most
two. An intersection of two source sets must correspond to intersecting target sets. -/
public theorem interpolate [NormalSpace Y]
    (hw : ∀ i, IsOpen (W i)) (hc : ∀ y, ∃ i, y ∈ W i)
    (hr : ∀ y, {i | y ∈ W i}.ncard ≤ 2)
    (hu : ∀ i, IsPathConnected (U i))
    (h : ∀ i j, (W i ∩ W j).Nonempty → (U i ∩ U j).Nonempty) :
    ∃ g : C(Y, Z), ∀ y, ∃ i, y ∈ W i ∧ g y ∈ U i := by
  classical
  choose c hcU using fun i ↦ (hu i).nonempty
  choose g hg hl ht using fun p : Pair W ↦
    interpolation_piece hw hc hu c hcU _ _ (h _ _ p.property.2)
  let D (p : Pair W) := cell W p.val.1 p.val.2
  have single (p : Pair W) (y : Y) (hy : y ∈ D p) (k : Fin m)
      (hk : y ∈ cell W k k) : g p y = c k := by
    obtain ⟨l, hly⟩ := hc y
    have hkl := (hk l hly).elim id id
    subst l
    rcases hy k hly with he | he
    · subst k
      exact hl p y hk
    · subst k
      exact ht p y hk
  have agree (p q : Pair W) (y : Y) (hp : y ∈ D p) (hq : y ∈ D q) : g p y = g q y := by
    have hs (k : Fin m) (hk : y ∈ cell W k k) := (single p y hp k hk).trans
      (single q y hq k hk).symm
    rcases singleton_or_both hp with hi | hj | ⟨hi, hj⟩
    · exact hs _ hi
    · exact hs _ hj
    rcases singleton_or_both hq with hk | hl | ⟨hk, hl⟩
    · exact hs _ hk
    · exact hs _ hl
    have hp' := p.property.1
    have hq' := q.property.1
    have h₁ := hp _ hk
    have h₂ := hp _ hl
    have h₃ := hq _ hi
    have h₄ := hq _ hj
    have he : p = q := Subtype.ext (Prod.ext (by omega) (by omega))
    rw [he]
  choose p hp using pair_cover hc hr
  let f := fun y ↦ g (p y) y
  have hf : Continuous f := (locallyFinite_of_finite D).continuous
    (eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨p y, hp y⟩)
    (fun _ ↦ closed_cell hw _ _)
    (fun q ↦ (g q).continuous.continuousOn.congr fun y hy ↦ agree (p y) q y (hp y) hy)
  refine ⟨⟨f, hf⟩, fun y ↦ ?_⟩
  have aux (k : Fin m) (hk : y ∈ cell W k k) : y ∈ W k ∧ f y ∈ U k := by
    obtain ⟨l, hl⟩ := hc y
    refine ⟨((hk l hl).elim id id) ▸ hl, ?_⟩
    rw [show f y = c k from single (p y) y (hp y) k hk]
    exact hcU k
  rcases singleton_or_both (hp y) with hi | hj | ⟨hi, hj⟩
  · exact ⟨_, aux _ hi⟩
  · exact ⟨_, aux _ hj⟩
  exact (hg (p y) y).elim (fun h ↦ ⟨_, hi, h⟩) (fun h ↦ ⟨_, hj, h⟩)

end TopologyByExample.GraphApprox
