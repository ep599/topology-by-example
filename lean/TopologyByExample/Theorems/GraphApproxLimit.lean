/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxCovers
public import TopologyByExample.Theorems.SequentialInverseLimit
public import TopologyByExample.Theorems.TinyBundle050
import TopologyByExample.Theorems.TinyBundle037

/-!
# Approximation of maps from inverse limits to finite graphs

A map into a finite graph can be approximated uniformly through any sufficiently late
projection. More generally, it is enough that the target is compact, locally path
connected and of covering dimension at most one.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Topology TopologicalSpace Metric

namespace TopologyByExample.SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)] [∀ n, Nonempty (X n)]
    (p : ∀ n, C(X (n + 1), X n)) (hp : ∀ n, Function.Surjective (p n))

include hp

/-- Uniform approximation of maps into a compact locally path-connected metric space of
covering dimension at most one, through every sufficiently late stage. -/
public theorem approximate {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [LocallyPathConnectedSpace Z] [DimAtMostOneSpace Z] (f : C(Limit p, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∃ g : C(X n, Z), ∀ x, dist (f x) (g (projection p n x)) < ε := by
  obtain ⟨N, hN⟩ := GraphApprox.approximate_cover (projection p)
    (fun hij ↦ projection_eq_of_le p hij) (fun h ↦ Subtype.ext (funext h))
    (surjective_projection p hp) f (fun z ↦ ball z (ε / 2)) (fun _ ↦ isOpen_ball)
    (fun z ↦ ⟨z, mem_ball_self (half_pos hε)⟩)
  refine ⟨N, fun n h ↦ ?_⟩
  obtain ⟨g, hg⟩ := hN n h
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := hg x
  exact lt_of_le_of_lt (dist_triangle_right _ _ z)
    ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hz')).trans_eq (add_halves ε))

/-- Uniform approximation for a metric realisation of any finite multigraph.
Loops, parallel edges and isolated vertices are allowed. -/
public theorem approximate_finGraph {Z : Type*} [MetricSpace Z] (G : CWComplexes.FinGraph)
    (e : G.Space ≃ₜ Z) (f : C(Limit p, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∃ g : C(X n, Z), ∀ x, dist (f x) (g (projection p n x)) < ε := by
  have : CompactSpace Z := e.compactSpace
  have : CWComplexSpace G.Space := G.cwComplexSpace
  have : LocallyPathConnectedSpace G.Space := CWComplexes.cw_locallyPathConnected
  have : LocallyPathConnectedSpace Z := e.locallyPathConnectedSpace
  have : DimAtMostOneSpace Z := (Homeomorph.dimAtMostOneSpace_iff e).mp G.dimAtMostOneSpace
  exact approximate p hp f hε

end TopologyByExample.SequentialInverseLimit
