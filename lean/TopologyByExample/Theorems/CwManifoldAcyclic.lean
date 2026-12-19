/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CwManifold
public import TopologyByExample.Theorems.CwManifoldClasses
public import TopologyByExample.Theorems.CWComplexProperties
import TopologyByExample.Theorems.CwManifoldCoefficients
import TopologyByExample.Theorems.CWComplexExclusionsBase
import TopologyByExample.Theorems.OneManifoldClassification
import all TopologyByExample.Theorems.EuclideanCharts

/-!
# Integral homology of compact manifolds

A nontrivial compact manifold without boundary cannot be acyclic. In positive
dimension use the mod-two top class, with the classification of one-manifolds
for the lowest dimension.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open TopologicalSpace

namespace TopologyByExample.LocalModels

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A connected closed curve has nonzero first homology over any nonzero ring. -/
theorem Fundamental.curve_top (R : Type) [CommRing R] [Nontrivial R]
    [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (h : ∀ x : X, At x (Fin 1 → ℝ)) : Nontrivial (SingularHomology R X 1) := by
  have hch : Charts X ℝ :=
    ⟨fun x ↦ (h x).change (_root_.Homeomorph.funUnique (Fin 1) ℝ)⟩
  obtain ⟨e⟩ := Characterisations.compact_connected_oneManifold hch (not_isEmpty_of_nonempty X)
  exact ((Homeomorph.singularHomologyEquiv R e 1).trans
    (singularHomologyCircleEquiv R).2.1).toEquiv.nontrivial

/-- A nontrivial compact topological manifold without boundary is not acyclic. -/
theorem Manifold.not_acyclic (h : Manifold false X) (hs : ¬Subsingleton X) : ¬AcyclicSpace X := by
  intro ha
  have : PathConnectedSpace X := ha.pathConnected
  have : T2Space X := h.2.1
  have : SecondCountableTopology X := h.2.2
  obtain ⟨n, hn, hm⟩ := h.1.exists_positive_dimension hs
  match n with
  | 0 => omega
  | 1 =>
    exact (not_nontrivial_iff_subsingleton.mpr (ha.vanish 1 le_rfl))
      (Fundamental.curve_top ℤ hm)
  | m+2 =>
    have := ha.vanish (m + 1) (by omega)
    have := ha.vanish (m + 2) (by omega)
    exact (not_nontrivial_iff_subsingleton.mpr
      (CWComplexes.mod_vanish_of_integral_vanish 2 m (by decide)))
      (Fundamental.modTwo_top (by omega) hm)

omit [CompactSpace X] in
/-- A nontrivial compact manifold without boundary is not contractible. -/
theorem Manifold.not_contractible (h : Manifold false X) [CompactSpace X]
    (hs : ¬Subsingleton X) : ¬ContractibleSpace X :=
  fun _ ↦ h.not_acyclic hs CWComplexes.contractible_acyclic

end TopologyByExample.LocalModels

namespace TopologyByExample.CWComplexes

/-- A compact homogeneous CW complex with at least two points is not contractible. -/
theorem cw_compact_homogeneous_not_contractible {X : Type*} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [HomogeneousSpace X] (hs : ¬Subsingleton X) :
    ¬ContractibleSpace X :=
  cw_compact_homogeneous_manifold.not_contractible hs

end TopologyByExample.CWComplexes
