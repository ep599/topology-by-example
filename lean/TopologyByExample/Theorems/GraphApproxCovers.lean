/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.PolishSpacesProperties
public import Mathlib.Topology.Connected.LocallyPathConnected
import TopologyByExample.Theorems.GraphApproxInterpolation

/-!
# Approximation through nested projections

A compact domain with a sequence of nested, point-separating projections admits
approximation through every sufficiently late projection for maps to compact locally
path-connected spaces of covering dimension at most one.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.GraphApprox

variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    (p : ∀ n, C(X, Y n))
    (hn : ∀ {i j}, i ≤ j → ∀ {x y}, p j x = p j y → p i x = p i y)
    (hs : ∀ {x y}, (∀ n, p n x = p n y) → x = y)

/-- The open set of points whose entire fibre lies inside a given set. -/
private def whole (A : Set X) (n : ℕ) : Set (Y n) := (p n '' Aᶜ)ᶜ

private theorem open_whole {A : Set X} (ha : IsOpen A) (n : ℕ) :
    IsOpen (whole p A n) :=
  ((p n).continuous.isClosedMap _ ha.isClosed_compl).isOpen_compl

omit [CompactSpace X] [∀ n, T2Space (Y n)] in
private theorem mem_whole {x : X} {A : Set X} {n : ℕ} :
    p n x ∈ whole p A n ↔ ∀ y, p n y = p n x → y ∈ A := by
  simp only [whole, mem_compl_iff, mem_image, not_exists, not_and_or, not_not]
  grind

include hn hs in
/-- Every open cover of the domain contains every fibre of each sufficiently late
projection in some one member. -/
public theorem eventually_fibres {ι : Type*} (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ N, ∀ n ≥ N, ∀ x : X, ∃ i, ∀ y : X, p n y = p n x → y ∈ U i := by
  let A (n : ℕ) := ⋃ i, p n ⁻¹' whole p (U i) n
  have ho (n : ℕ) : IsOpen (A n) :=
    isOpen_iUnion fun i ↦ (open_whole p (hu i) n).preimage (p n).continuous
  have hA (n : ℕ) (x : X) : x ∈ A n ↔ ∃ i, ∀ y, p n y = p n x → y ∈ U i := by
    simp only [A, mem_iUnion, mem_preimage, mem_whole]
  have hm : Monotone A := by
    intro i j hij x hx
    obtain ⟨k, hk⟩ := (hA i x).mp hx
    exact (hA j x).mpr ⟨k, fun y he ↦ hk y (hn hij he)⟩
  have h : univ ⊆ ⋃ n, A n := by
    intro x _
    obtain ⟨k, hk⟩ := hcov x
    let B (n : ℕ) := {y : X | p n y ≠ p n x}
    have hB (n : ℕ) : IsOpen (B n) :=
      (isClosed_eq (p n).continuous continuous_const).isOpen_compl
    have hmB : Monotone B := fun _ _ hij _ hne he ↦ hne (hn hij he)
    have hsub : (U k)ᶜ ⊆ ⋃ n, B n := by
      intro y hy
      apply mem_iUnion.mpr
      by_contra! h
      have he : y = x := hs fun n ↦ not_ne_iff.mp (h n)
      exact hy (he.symm ▸ hk)
    obtain ⟨n, hK⟩ := (hu k).isClosed_compl.isCompact.elim_directed_cover
      B hB hsub hmB.directed_le
    exact mem_iUnion.mpr ⟨n, (hA n x).mpr ⟨k, fun y he ↦ Classical.byContradiction fun h ↦ hK h he⟩⟩
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover A ho h hm.directed_le
  exact ⟨N, fun n h x ↦ (hA n x).mp (hm h (hN (mem_univ x)))⟩

variable [TopologicalSpace Z] [CompactSpace Z] [LocallyPathConnectedSpace Z]

private theorem path_cover {ι : Type*} (U : ι → Set Z) (hu : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (m : ℕ) (V : Fin m → Set Z), (∀ i, IsOpen (V i)) ∧ (∀ i, IsPathConnected (V i)) ∧
      (∀ i, ∃ j, V i ⊆ U j) ∧ ⋃ i, V i = univ := by
  classical
  choose j hj using hcov
  let W (z : Z) := pathComponentIn (U (j z)) z
  have hw (z : Z) : IsOpen (W z) := (hu _).pathComponentIn _
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hw
    (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_pathComponentIn_self (hj z)⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i ↦ W (e i).val, fun _ ↦ hw _, fun _ ↦ isPathConnected_pathComponentIn
    (hj _), fun i ↦ ⟨j (e i).val, pathComponentIn_subset⟩, eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
  exact mem_iUnion.mpr ⟨i, by rw [hi]; exact hz⟩

include hn hs in
/-- Approximation with respect to an arbitrary open cover of the target, through every
sufficiently late projection in a nested, point-separating family of surjections. -/
public theorem approximate_cover [DimAtMostOneSpace Z] (hp : ∀ n, Function.Surjective (p n))
    (f : C(X, Z)) {ι : Type*} (U : ι → Set Z) (hu : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ N, ∀ n ≥ N, ∃ g : C(Y n, Z), ∀ x, ∃ i, f x ∈ U i ∧ g (p n x) ∈ U i := by
  obtain ⟨m, V, hv, hvp, hsub, hvc⟩ := path_cover U hu hcov
  obtain ⟨B, hb, hbv, hbc, hord⟩ := DimAtMostOneSpace.out m V hv hvc
  obtain ⟨N, hN⟩ := eventually_fibres p hn hs (fun i ↦ f ⁻¹' B i)
    (fun i ↦ (hb i).preimage f.continuous)
    (fun x ↦ by
      change ∃ i, f x ∈ B i
      exact mem_iUnion.mp (eq_univ_iff_forall.mp hbc (f x)))
  refine ⟨N, fun n h ↦ ?_⟩
  have : CompactSpace (Y n) :=
    ⟨by rw [← (hp n).range_eq]; exact isCompact_range (p n).continuous⟩
  let W (i : Fin m) := whole p (f ⁻¹' B i) n
  have hw (i : Fin m) : IsOpen (W i) := open_whole p ((hb i).preimage f.continuous) n
  have hwc (y : Y n) : ∃ i, y ∈ W i := by
    obtain ⟨x, rfl⟩ := hp n y
    obtain ⟨i, hi⟩ := hN n h x
    exact ⟨i, (mem_whole p).mpr hi⟩
  have hwB (x : X) {i : Fin m} (hx : p n x ∈ W i) : f x ∈ B i :=
    (mem_whole p).mp hx x rfl
  have hr (y : Y n) : {i | y ∈ W i}.ncard ≤ 2 := by
    obtain ⟨x, rfl⟩ := hp n y
    exact le_trans (ncard_le_ncard (fun _ ↦ hwB x)) (hord (f x))
  have hint (i j : Fin m) (hh : (W i ∩ W j).Nonempty) : (V i ∩ V j).Nonempty := by
    obtain ⟨y, hi, hj⟩ := hh
    obtain ⟨x, rfl⟩ := hp n y
    exact ⟨f x, hbv i (hwB x hi), hbv j (hwB x hj)⟩
  obtain ⟨g, hg⟩ := interpolate hw hwc hr hvp hint
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨i, hi, hgi⟩ := hg (p n x)
  obtain ⟨j, hj⟩ := hsub i
  exact ⟨j, hj (hbv i (hwB x hi)), hj hgi⟩

end TopologyByExample.GraphApprox
