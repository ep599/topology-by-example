/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxLimit
import TopologyByExample.Theorems.GraphApproxCompact

/-!
# Passing lower bounds for fibre sizes through an inverse limit

An obstruction to small fibres can be verified at arbitrarily late stages.
The lower bound measures separation in a fixed continuous observable on the
limit, for instance a projection to an early stage.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Topology TopologicalSpace

namespace TopologyByExample.SequentialInverseLimit

/-- If every map from arbitrarily late stages identifies some pair separated in
a continuous observable, the same holds for every map on the limit. -/
public theorem collision_of_stages {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)] [∀ n, Nonempty (X n)]
    (p : ∀ n, C(X (n + 1), X n)) (hp : ∀ n, Function.Surjective (p n))
    {Y Z : Type*} [MetricSpace Y] [CompactSpace Y] [LocallyPathConnectedSpace Y]
    [DimAtMostOneSpace Y] [PseudoMetricSpace Z] (r : C(Limit p, Z)) {δ : ℝ}
    (h : ∀ N, ∃ n ≥ N, ∀ g : C(X n, Y), ∃ x y,
      g (projection p n x) = g (projection p n y) ∧ δ ≤ dist (r x) (r y)) (q : C(Limit p, Y)) :
    ∃ x y, q x = q y ∧ δ ≤ dist (r x) (r y) := by
  refine GraphApprox.collision_of_arbitrarily_close q r fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := approximate p hp q (half_pos hε)
  obtain ⟨n, hn, hstage⟩ := h N
  obtain ⟨g, hg⟩ := hN n hn
  obtain ⟨x, y, he, hd⟩ := hstage g
  refine ⟨x, y, hd, ?_⟩
  have hx := hg x
  rw [he] at hx
  exact lt_of_le_of_lt (dist_triangle_right _ _ _) ((add_lt_add hx (hg y)).trans_eq (add_halves ε))

end TopologyByExample.SequentialInverseLimit
