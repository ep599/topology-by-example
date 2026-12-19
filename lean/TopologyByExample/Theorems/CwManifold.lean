/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.EuclideanCharts
public import TopologyByExample.Theorems.TinyBundle066
import all TopologyByExample.Theorems.EuclideanCharts
import TopologyByExample.Theorems.PiCharts

/-!
# Homogeneous compact CW complexes

A cell of maximal dimension supplies a Euclidean chart. Transitivity transports this chart
to every point with its dimension unchanged.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Metric Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- A nontrivial connected space with a fixed Euclidean model has positive dimension. -/
theorem LocalModels.Fixed.exists_positive_dimension (h : LocalModels.Fixed false X)
    [PreconnectedSpace X] (hs : ¬Subsingleton X) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : X, LocalModels.At x (Fin n → ℝ) := by
  obtain ⟨n, hn⟩ := h.out
  cases n with
  | zero =>
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
      obtain ⟨e, he⟩ := (show LocalModels.At x (Fin 0 → ℝ) from hn x)
      have heq : e.source = {x} := Subset.antisymm
        (fun _ hy ↦ e.injOn hy he (Subsingleton.elim _ _)) (singleton_subset_iff.mpr he)
      exact heq ▸ e.open_source
    exact (hs subsingleton_of_preconnected_totallyDisconnected).elim
  | succ n => exact ⟨n + 1, Nat.succ_pos n, hn⟩

namespace CWComplexes

variable [h : CWComplexSpace X] [CompactSpace X] [HomogeneousSpace X]

/-- A compact homogeneous CW complex is a topological manifold without boundary. -/
theorem cw_compact_homogeneous_manifold : LocalModels.Manifold false X := by
  have hcharts : LocalModels.Fixed false X := by
    rcases isEmpty_or_nonempty X with _ | hne
    · exact ⟨0, fun y ↦ isEmptyElim y⟩
    obtain ⟨x⟩ := hne
    obtain ⟨n, U, ho, e, _, _⟩ := cw_centre_chart x
    let z : ball (0 : Fin n → ℝ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    have hz : LocalModels.At z (Fin n → ℝ) :=
      LocalModels.At.pull isOpen_ball.isOpenEmbedding_subtypeVal (LocalModels.self z.val)
    have hp := (hz.map e).push ho.isOpenEmbedding_subtypeVal
    refine ⟨n, fun y ↦ ?_⟩
    obtain ⟨g, rfl⟩ := HomogeneousSpace.out (e z).val y
    exact hp.map g
  exact ⟨hcharts, h.t2, hcharts.withBoundary.variable.second_countable⟩

end CWComplexes

end TopologyByExample
