/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxEdges

/-!
# From geometric to combinatorial star covers

A straight passage away from the hub forces every index identified with its
middle to occur on one of its two edge walks. Comparing model heights there
gives the radial inequality of a combinatorial cover. This is the coordinate
version of the argument of Hoehn and Maldonado-Garcia, *Combinatorial n-od
covers of graphs*, Proposition 4.2.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology unitInterval
open TopologyByExample.OpenProblems.Solutions.IngramStar
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree
open TopologyByExample.GraphApprox.Star

namespace TopologyByExample.GraphApprox

variable {n : ℕ} {Y X : Type*} [TopologicalSpace Y] {edge : X → X → Prop}
  {mark : X → Mark} {U : Vertex n → Set Y} {δ : ℝ}

private theorem between {C : Type*} [DecidableEq C] (d : Colouring n C)
    {x y z v : Vertex n}
    (hx : Adj (d.compress x) (d.compress y)) (hz : Adj (d.compress y) (d.compress z))
    (hne : d.compress x ≠ d.compress z) (he : d.compress v = d.compress y)
    (hy : d.compress y ≠ none) :
    ∃ i, 0 < level i v ∧ (level i v ∈ uIcc (level i x) (level i y) ∨
      level i v ∈ uIcc (level i z) (level i y)) := by
  obtain ⟨i, _, hor⟩ := straight hy (adj_symm hx) hz hne
  rw [← he] at hor
  rcases hor with ⟨h, k⟩ | ⟨h, k⟩
  · have hl := d.level_lt h
    have hr := d.level_lt k
    refine ⟨i, by omega, ?_⟩
    rw [mem_uIcc, mem_uIcc]
    omega
  have hl := d.level_lt h
  have hr := d.level_lt k
  refine ⟨i, by omega, ?_⟩
  rw [mem_uIcc, mem_uIcc]
  omega

namespace Placement

variable {P : Placement Y edge mark}

private theorem estimate (hU : StarCover U) (hs : P.Small U δ)
    {x y v : X} {u w a : Vertex n} {i : Fin n} {b : ℕ} {s t : ℝ}
    (hx : P.point x ∈ U u) (hy : P.point y ∈ U w) (hv : P.point v ∈ U a)
    (he : edge x y ∨ edge y x) (hm : mark y = some (b, s)) (hn : mark v = some (b, t))
    (ha : 0 < level i a) (hk : level i a ∈ uIcc (level i u) (level i w)) :
    t - s < δ := by
  have hg : mark x = none := by
    rcases he with he | he
    · exact ((P.incidence _ _ he).resolve_right (by simp [hm])).1
    exact ((P.incidence _ _ he).resolve_left (by simp [hm])).1
  obtain ⟨γ, hγ⟩ := P.along x y b s he hg hm
  obtain ⟨r, hr⟩ := hU.hits γ.toContinuousMap (by simpa using hx) (by simpa using hy) ha hk
  have hh := hs a _ hv (γ r) hr b
  rw [P.branch _ _ _ hn, hγ, spoke, spoke, ite_eq_left rfl, ite_eq_left rfl] at hh
  have hle := mul_le_of_le_one_left (add_nonneg zero_le_one (P.valid _ _ _ hm).1) r.property.2
  linarith

/-- A geometric star cover with coordinate oscillation below δ gives a combinatorial
cover, including the strict radial condition at every noncentral straight passage. -/
public theorem combinatorial_cover (P : Placement Y edge mark) (hU : StarCover U)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 3) (hs : P.Small U δ) :
    Nonempty (CombinatorialCover n edge mark δ) := by
  obtain ⟨L⟩ := P.labels hδ hd hs
  choose w hw using fun x ↦ hU.covers (P.point x)
  have ha (x y : X) (h : edge x y) :=
    L.adjacent hU hδ hd (hw x) (hw y) h
  refine ⟨⟨fun x ↦ L.compress (w x), fun x y ↦
    L.colour_eq (L.occupied x _ (hw x)) (L.occupied y _ (hw y)), ha, ?_⟩⟩
  intro x y z v hx hz _ _ _ _ hne he hy b s t _ _ _ hm hn
  obtain ⟨i, hi, hl | hr⟩ := between L.toColouring (ha _ _ hx) (ha _ _ hz) hne he hy
  · exact estimate hU hs (hw x) (hw y) (hw v) (Or.inl hx) hm hn hi hl
  exact estimate hU hs (hw z) (hw y) (hw v) (Or.inr hz) hm hn hi hr

/-- A geometric triod cover of Ingram's marked four-od must have a member on which
some coordinate varies by at least one third. -/
public theorem ingram_obstruction (P : Placement Y sourceAdj ingramMark)
    {U : Vertex 3 → Set Y} (hU : StarCover U) :
    ∃ u, ∃ x ∈ U u, ∃ y ∈ U u, ∃ b, 1 / 3 ≤ P.height x b - P.height y b := by
  by_contra! hs
  exact no_triod_cover le_rfl (P.combinatorial_cover hU (by norm_num) le_rfl hs)

end Placement

end TopologyByExample.GraphApprox
