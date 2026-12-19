/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CwManifoldAcyclic
public import TopologyByExample.Theorems.CwManifoldOrientation
import all TopologyByExample.Theorems.EuclideanCharts

/-!
# Rational acyclicity and first integral homology of compact manifolds

A rationally acyclic compact manifold without boundary with at least two points
has nonzero first integral homology.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open TopologicalSpace

namespace TopologyByExample.LocalModels

/-- A compact manifold without boundary with at least two points and vanishing first
integral homology cannot be rationally acyclic. -/
public theorem Manifold.not_rationallyAcyclic_of_trivialFirstHomology
    {X : Type*} [TopologicalSpace X] (h : Manifold false X)
    [CompactSpace X] (hs : ¬Subsingleton X) [TrivialFirstHomologySpace X] :
    ¬RationallyAcyclicSpace X := by
  intro ha
  have : PathConnectedSpace X := ha.pathConnected
  have : T2Space X := h.2.1
  have : SecondCountableTopology X := h.2.2
  obtain ⟨n, hn, hm⟩ := h.1.exists_positive_dimension hs
  match n with
  | 0 => omega
  | 1 =>
    exact (not_nontrivial_iff_subsingleton.mpr (ha.vanish 1 le_rfl))
      (Fundamental.curve_top ℚ hm)
  | m+2 =>
    exact (not_nontrivial_iff_subsingleton.mpr (ha.vanish (m + 2) (by omega)))
      (Fundamental.top_of_trivialFirstHomology ℚ (by omega) hm)

end TopologyByExample.LocalModels
