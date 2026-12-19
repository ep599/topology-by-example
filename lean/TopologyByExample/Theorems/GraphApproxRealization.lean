/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxProfile
public import TopologyByExample.Theorems.CWCompact1D
import all TopologyByExample.Theorems.CWCompact1D

/-!
# Realisation of a finite marked graph

Orient every edge from its origin to its branch vertex. On the geometric
realisation, extend the model coordinates linearly over each edge.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

open Set Topology unitInterval
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree

namespace TopologyByExample.GraphApprox

open CWComplexes

/-- Admissible vertex marks alternate between the origin and some branch. -/
structure Alternating {X : Type*} (edge : X → X → Prop) (mark : X → Mark) : Prop where
  /-- The radial coordinate is in the unit interval. -/
  valid : ∀ x b t, mark x = some (b, t) → 0 ≤ t ∧ t ≤ 1
  /-- Every edge joins an origin to a branch. -/
  incidence : ∀ x y, edge x y →
    (mark x = none ∧ mark y ≠ none) ∨ (mark y = none ∧ mark x ≠ none)

namespace Alternating

variable {X : Type} [Fintype X] [DecidableEq X] {edge : X → X → Prop} {mark : X → Mark}

/-- The finite graph with one edge per incident pair, oriented from origin to branch. -/
def graph (edge : X → X → Prop) (mark : X → Mark) : FinGraph := by
  classical
  exact
    { V := X
      E := {p : X × X // (edge p.1 p.2 ∨ edge p.2 p.1) ∧ mark p.1 = none ∧ mark p.2 ≠ none}
      src := fun e ↦ e.val.1
      tgt := fun e ↦ e.val.2 }

/-- Vertex coordinates of an origin or branch mark. -/
def radial : Mark → ℕ → ℝ
  | none => fun _ ↦ 0
  | some (b, t) => spoke b (1 + t)

/-- Linear interpolation on the interiors of edges. -/
def model : (graph edge mark).Space → ℕ → ℝ
  | .vtx v => radial (mark v)
  | .edgePt e r => fun b ↦ r.val * radial (mark e.val.2) b

/-- The endpoint convention makes the model linear on the entire closed edge. -/
theorem on_edge (e : (graph edge mark).E) (t : I) (b : ℕ) :
    model ((graph edge mark).edge e t) b = t.val * radial (mark e.val.2) b := by
  rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h, h'⟩
  · rw [FinGraph.edge_zero]
    change radial (mark e.val.1) b = _
    rw [e.property.2.1]
    simp [radial]
  · rw [FinGraph.edge_one]
    change radial (mark e.val.2) b = _
    simp
  rw [FinGraph.edge_of_mem_Ioo e h h']
  rfl

/-- Canonical geometric placement on a finite marked graph. -/
def placement (h : Alternating edge mark) : Placement (graph edge mark).Space edge mark where
  point v := .vtx v
  height := model
  valid := h.valid
  origin x hx i := by change radial (mark x) i = 0; rw [hx]; rfl
  branch x b t hx := by change radial (mark x) = _; rw [hx]; rfl
  incidence := h.incidence
  along x y b r he hx hy := by
    let e : (graph edge mark).E := ⟨(x, y), he, hx, by simp [hy]⟩
    let γ : Path (FinGraph.Space.vtx (G := graph edge mark) x) (.vtx y) :=
      { toFun := (graph edge mark).edge e
        continuous_toFun := FinGraph.continuous_edge _
        source' := FinGraph.edge_zero _
        target' := FinGraph.edge_one _ }
    refine ⟨γ, fun s ↦ funext fun k ↦ ?_⟩
    change model ((graph edge mark).edge e s) k = _
    rw [on_edge]
    change s.val * radial (mark y) k = _
    rw [hy, radial, spoke, spoke]
    split <;> simp

/-- Each coordinate of the canonical placement is continuous. -/
theorem continuous_height (h : Alternating edge mark) (b : ℕ) :
    Continuous fun x ↦ h.placement.height x b := by
  apply (FinGraph.continuous_iff _).mpr
  intro e
  have he : (fun x ↦ h.placement.height x b) ∘ (graph edge mark).edge e =
      fun t : I ↦ t.val * radial (mark e.val.2) b := funext fun t ↦ on_edge e t b
  rw [he]
  exact continuous_subtypeVal.mul continuous_const

end Alternating

end TopologyByExample.GraphApprox
