/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Operators.PointwiseFunctionSpace
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Piecewise

/-!
# Finite interpolation on Tychonoff spaces

One can prescribe arbitrary values in a path connected space at finitely many
points of a Tychonoff space while keeping the map constant off an open set.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology

namespace TopologyByExample.PointwiseFunctionSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompletelyRegularSpace X] [T1Space X] [PathConnectedSpace Y]

/-- Interpolate on a finite set while remaining constant outside a given open set. -/
theorem exists_interpolant_on {s : Set X} (hs : s.Finite) (f : X → Y) (b : Y)
    {U : Set X} (ho : IsOpen U) (hu : s ⊆ U) :
    ∃ g : PointwiseFunctionSpace X Y, (∀ x ∈ s, g.toFun x = f x) ∧
      ∀ x ∉ U, g.toFun x = b := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨⟨ContinuousMap.const X b⟩, by simp, fun _ _ ↦ rfl⟩
  | @insert x s hxs hs ih =>
    obtain ⟨hx, hsub⟩ := insert_subset_iff.mp hu
    obtain ⟨A, ha, hc, hA⟩ := exists_mem_nhds_isClosed_subset
      ((ho.sdiff hs.isClosed).mem_nhds (show x ∈ U \ s from ⟨hx, hxs⟩))
    obtain ⟨g, hg, he⟩ := ih (ho.sdiff hc) fun y hy ↦
      ⟨hsub hy, fun h ↦ (hA h).2 hy⟩
    obtain ⟨t, ht, ht0, ht1⟩ := CompletelyRegularSpace.completely_regular_isOpen
      x (interior A) isOpen_interior (mem_interior_iff_mem_nhds.mpr ha)
    obtain ⟨p⟩ := PathConnectedSpace.joined (f x) b
    have hfg : ∀ y ∈ frontier A, p (t y) = g.toFun y := by
      intro y hy
      rw [frontier, hc.closure_eq] at hy
      rw [show t y = 1 from ht1 hy.2, p.target, he y (fun h ↦ h.2 hy.1)]
    let k := A.piecewise (fun y ↦ p (t y)) g.toFun
    have hk : Continuous k := (p.continuous.comp ht).piecewise hfg g.toContinuousMap.continuous
    refine ⟨⟨⟨k, hk⟩⟩, ?_, ?_⟩
    · intro y hy
      change k y = f y
      rcases hy with rfl | hy
      · exact (piecewise_eq_of_mem _ _ _ (mem_of_mem_nhds ha)).trans
          ((congrArg p ht0).trans p.source)
      · exact (piecewise_eq_of_notMem _ _ _ (fun h ↦ (hA h).2 hy)).trans (hg y hy)
    · intro y hy
      change k y = b
      exact (piecewise_eq_of_notMem _ _ _ (fun h ↦ hy (hA h).1)).trans
        (he y fun h ↦ hy h.1)

/-- Arbitrary finitely many values can be prescribed. -/
theorem exists_interpolant {s : Set X} (hs : s.Finite) (f : X → Y) :
    ∃ g : PointwiseFunctionSpace X Y, ∀ x ∈ s, g.toFun x = f x := by
  obtain ⟨b⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g, hg, -⟩ := exists_interpolant_on hs f b isOpen_univ (subset_univ s)
  exact ⟨g, hg⟩

end TopologyByExample.PointwiseFunctionSpace
