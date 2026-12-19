/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxIngram
import TopologyByExample.Theorems.GraphApproxMesh
import TopologyByExample.Theorems.GraphApproxCompact

/-!
# Large fibres of maps from the marked four-od into a triod

A continuous map into a triod must identify points whose positions under the
wrapping map differ by at least one third in the supremum metric. We give the
result for both coordinate rays in three dimensions and the planar triod.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

namespace TopologyByExample.GraphApprox.Ingram

/-- A map into three nonnegative coordinate rays identifies a pair whose
model positions are separated by at least one third. -/
public theorem collision (q : C(Graph.Space, Fin 3 → ℝ)) (hn : ∀ x i, 0 ≤ q x i)
    (hr : ∀ x i j, 0 < q x i → 0 < q x j → i = j) :
    ∃ x y, q x = q y ∧ 1 / 3 ≤ dist (coordinates x) (coordinates y) := by
  refine collision_of_arbitrarily_close q coordinates fun ε hε ↦ ?_
  obtain ⟨U, hU, hu⟩ := star_mesh q hn hr hε
  obtain ⟨u, x, hx, y, hy, hxy⟩ := obstruction hU
  exact ⟨x, y, hxy, hu u x hx y hy⟩

/-- The same obstruction for maps into the planar triod consisting of the
horizontal axis and the upward vertical ray. -/
public theorem collision_triod (q : C(Graph.Space, ℝ × ℝ))
    (h : ∀ x, (q x).2 = 0 ∨ ((q x).1 = 0 ∧ 0 ≤ (q x).2)) :
    ∃ x y, q x = q y ∧ 1 / 3 ≤ dist (coordinates x) (coordinates y) := by
  let a (x : Graph.Space) (i : Fin 3) :=
    if i = 0 then max (q x).1 0 else if i = 1 then max (-(q x).1) 0 else (q x).2
  have hc : Continuous a := continuous_pi fun i ↦ by dsimp only [a]; split_ifs <;> fun_prop
  let r : C(Graph.Space, Fin 3 → ℝ) := ⟨a, hc⟩
  have hn (x : Graph.Space) (i : Fin 3) : 0 ≤ r x i := by
    change 0 ≤ a x i
    unfold a
    split_ifs
    · exact le_max_right _ _
    · exact le_max_right _ _
    exact (h x).elim (fun he ↦ he.ge) And.right
  have hr (x : Graph.Space) (i j : Fin 3) : 0 < r x i → 0 < r x j → i = j := by
    intro hi hj
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      rcases h x with he | ⟨he, _⟩ <;> simp [r, a, lt_max_iff] at hi hj <;> linarith
  obtain ⟨x, y, he, hd⟩ := collision r hn hr
  have h₀ : max (q x).1 0 = max (q y).1 0 := congrFun he 0
  have h₁ : max (-(q x).1) 0 = max (-(q y).1) 0 := congrFun he 1
  have h₂ : (q x).2 = (q y).2 := congrFun he 2
  have diff (z : ℝ) : max z 0 - max (-z) 0 = z := by
    simp only [max_def]
    split_ifs <;> linarith
  exact ⟨x, y, Prod.ext (by rw [← diff (q x).1, h₀, h₁, diff]) h₂, hd⟩

end TopologyByExample.GraphApprox.Ingram
