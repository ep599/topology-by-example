/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Equal values on separated pairs

On a compact space, a map taking arbitrarily close values on pairs separated by
a fixed amount in some continuous observable must take equal values on one such pair.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

namespace TopologyByExample.GraphApprox

/-- Minimise image distance on the closed set of pairs separated in the observable. -/
public theorem collision_of_arbitrarily_close {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    (q : C(X, Y)) (r : C(X, Z)) {δ : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ x y, δ ≤ dist (r x) (r y) ∧ dist (q x) (q y) < ε) :
    ∃ x y, q x = q y ∧ δ ≤ dist (r x) (r y) := by
  let K := {p : X × X | δ ≤ dist (r p.1) (r p.2)}
  have hK : IsCompact K := (isClosed_le continuous_const
    ((r.continuous.comp continuous_fst).dist (r.continuous.comp continuous_snd))).isCompact
  obtain ⟨x, y, hxy, -⟩ := h 1 zero_lt_one
  obtain ⟨p, hp, _, hm⟩ := hK.exists_sInf_image_eq_and_le (show K.Nonempty from ⟨(x, y), hxy⟩)
    ((q.continuous.comp continuous_fst).dist (q.continuous.comp continuous_snd)).continuousOn
  refine ⟨p.1, p.2, ?_, hp⟩
  by_contra hne
  obtain ⟨a, b, hab, hl⟩ := h _ (dist_pos.mpr hne)
  exact not_lt_of_ge (hm (a, b) hab) hl

end TopologyByExample.GraphApprox
