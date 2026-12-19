/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Hilbert cubes from nested subgroups

In a descending chain choose an arc in each subgroup whose points are distinct modulo
the next subgroup. For a sequence of parameters take the successive products of points
on these arcs. Their left cosets form a nested family. Compactness and triviality of the
intersection give a unique common point, depending continuously on the parameters by the
closed graph theorem. Cancelling common prefixes recovers the parameters one by one.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology

namespace TopologyByExample.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def partialProduct (γ : ℕ → C(unitInterval, G)) : ℕ → C(ℕ → unitInterval, G)
  | 0 => ContinuousMap.const _ 1
  | n + 1 =>
    ⟨fun x ↦ partialProduct γ n x * γ n (x n),
      (partialProduct γ n).continuous.mul ((γ n).continuous.comp (continuous_apply n))⟩

private theorem part_succ (γ : ℕ → C(unitInterval, G)) (n : ℕ) (x : ℕ → unitInterval) :
    partialProduct γ (n + 1) x = partialProduct γ n x * γ n (x n) := rfl

variable [CompactSpace G]

private theorem exists_product (H : ℕ → Subgroup G) (hc : ∀ n, IsClosed (H n : Set G))
    (hd : ∀ n, H (n + 1) ≤ H n) (γ : ℕ → C(unitInterval, G)) (hγ : ∀ n t, γ n t ∈ H n)
    (x : ℕ → unitInterval) : ∃ y, ∀ n, (partialProduct γ n x)⁻¹ * y ∈ H n := by
  let S (n : ℕ) := {y | (partialProduct γ n x)⁻¹ * y ∈ H n}
  have hS (n) : IsClosed (S n) := (hc n).preimage (continuous_const.mul continuous_id)
  have hn (n) : (S n).Nonempty := by
    refine ⟨partialProduct γ n x, ?_⟩
    change (partialProduct γ n x)⁻¹ * partialProduct γ n x ∈ H n
    rw [inv_mul_cancel]
    exact (H n).one_mem
  have hsub (n) : S (n + 1) ⊆ S n := by
    intro y hy
    have h := (H n).mul_mem (hγ n (x n)) (hd n hy)
    rwa [part_succ, mul_inv_rev, mul_assoc _ _ y, mul_inv_cancel_left] at h
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hsub hn (hS 0).isCompact hS
  exact ⟨y, mem_iInter.mp hy⟩

/-- A descending chain of closed subgroups with trivial intersection yields an embedded
Hilbert cube if each subgroup has an arc whose points lie in distinct left cosets of
the next subgroup. -/
public theorem exists_cube_of_arcs [T2Space G] (H : ℕ → Subgroup G)
    (hc : ∀ n, IsClosed (H n : Set G)) (hd : ∀ n, H (n + 1) ≤ H n)
    (ht : ∀ g, (∀ n, g ∈ H n) → g = 1)
    (ha : ∀ n, ∃ γ : C(unitInterval, G), (∀ t, γ t ∈ H n) ∧
      ∀ s t, (γ s)⁻¹ * γ t ∈ H (n + 1) → s = t) :
    ∃ f : C(ℕ → unitInterval, G), IsClosedEmbedding f := by
  choose γ hγ hsep using ha
  choose f hf using exists_product H hc hd γ hγ
  have hcont : Continuous f := by
    apply continuous_of_isClosed_graph
    have he : Function.graph f =
        ⋂ n, {p : (ℕ → unitInterval) × G | (partialProduct γ n p.1)⁻¹ * p.2 ∈ H n} := by
      ext ⟨x, y⟩
      rw [mem_iInter]
      change f x = y ↔ ∀ n, (partialProduct γ n x)⁻¹ * y ∈ H n
      constructor
      · rintro rfl
        exact hf x
      · intro hy
        apply inv_mul_eq_one.mp
        apply ht
        intro n
        have h := (H n).mul_mem ((H n).inv_mem (hf x n)) (hy n)
        rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
    rw [he]
    exact isClosed_iInter fun n ↦ (hc n).preimage
      (((partialProduct γ n).continuous.comp continuous_fst).inv.mul continuous_snd)
  refine ⟨⟨f, hcont⟩, hcont.isClosedEmbedding ?_⟩
  intro x y hxy
  have step (n) (h : partialProduct γ n x = partialProduct γ n y) : x n = y n := by
    have hmem := (H (n + 1)).mul_mem (hf x (n + 1)) ((H (n + 1)).inv_mem (hf y (n + 1)))
    rw [hxy, mul_inv_rev (partialProduct γ (n + 1) y)⁻¹, inv_inv, mul_assoc, mul_inv_cancel_left,
      part_succ, part_succ, h, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hmem
    exact hsep n _ _ hmem
  have hp (n) : partialProduct γ n x = partialProduct γ n y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [part_succ, part_succ, ih, step n ih]
  exact funext fun n ↦ step n (hp n)

end TopologyByExample.CompactGroup
