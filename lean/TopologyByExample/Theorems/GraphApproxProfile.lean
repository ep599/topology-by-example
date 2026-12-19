/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxCompression
public import TopologyByExample.Theorems.Consolidated.GeneralLayer020
public import Mathlib.Topology.Path

/-!
# Geometric data for a marked star cover

A branch mark of radius t has height 1 + t on its branch and zero on the others.
The model heights along an edge increase linearly from the origin. If an open
cover has small oscillation in each coordinate, its members meeting vertices
have well-defined colours. A separate threshold assigns the hub a colour too.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public section

open Set Topology unitInterval
open TopologyByExample.OpenProblems.Solutions.IngramStar
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree

namespace TopologyByExample.GraphApprox

variable {n : ℕ} {Y X : Type*} [TopologicalSpace Y] {edge : X → X → Prop}
  {mark : X → Mark} {U : Vertex n → Set Y} {δ : ℝ}

/-- A single nonzero coordinate at a chosen branch. -/
def spoke (b : ℕ) (s : ℝ) (i : ℕ) : ℝ := if i = b then s else 0

/-- A geometric placement of a graph whose edges join origins to branch marks.
The ambient space can be the graph itself. -/
structure Placement (Y : Type*) [TopologicalSpace Y] (edge : X → X → Prop) (mark : X → Mark) where
  /-- Position of a vertex. -/
  point : X → Y
  /-- The model coordinates. -/
  height : Y → ℕ → ℝ
  /-- Each branch mark has radius between zero and one. -/
  valid : ∀ x b t, mark x = some (b, t) → 0 ≤ t ∧ t ≤ 1
  /-- Origin marks are at zero. -/
  origin : ∀ x, mark x = none → ∀ i, height (point x) i = 0
  /-- Branch marks have height one plus their radius. -/
  branch : ∀ x b t, mark x = some (b, t) → height (point x) = spoke b (1 + t)
  /-- An edge has exactly one endpoint marked as an origin. -/
  incidence : ∀ x y, edge x y →
    (mark x = none ∧ mark y ≠ none) ∨ (mark y = none ∧ mark x ≠ none)
  /-- Edges are parametrised from their origin outwards. -/
  along : ∀ x y b t, (edge x y ∨ edge y x) → mark x = none → mark y = some (b, t) →
    ∃ γ : Path (point x) (point y), ∀ s : I, height (γ s) = spoke b (s.val * (1 + t))

namespace Placement

variable (P : Placement Y edge mark)

/-- The variation of each model coordinate within a member is strictly less than δ. -/
def Small (U : Vertex n → Set Y) (δ : ℝ) : Prop :=
  ∀ u, ∀ x ∈ U u, ∀ y ∈ U u, ∀ b, P.height x b - P.height y b < δ

/-- Allow errors in the position data and in the mesh of the cover. -/
theorem small_of_approximation (f : Y → ℕ → ℝ) {ε η : ℝ} (h : 2 * ε + η ≤ δ)
    (hf : ∀ x b, |P.height x b - f x b| ≤ ε)
    (hm : ∀ u, ∀ x ∈ U u, ∀ y ∈ U u, ∀ b, |f x b - f y b| < η) :
    P.Small U δ := by
  intro u x hx y hy b
  linarith [(abs_le.mp (hf x b)).2, (abs_le.mp (hf y b)).1, (abs_lt.mp (hm u x hx y hy b)).2]

/-- Quantitative conditions for a colouring of the indices of a small cover. -/
structure Labels (U : Vertex n → Set Y) (δ : ℝ) extends Star.Colouring n (Option ℕ) where
  /-- Every member containing a vertex receives its colour. -/
  occupied : ∀ x u, P.point x ∈ U u → tag u = some ((mark x).map Prod.fst)
  /-- A member coloured as an origin lies low on every branch. -/
  low : ∀ u, tag u = some none → ∀ z ∈ U u, ∀ i,
    P.height z i ≤ if u = none then 2 * δ else δ
  /-- A member coloured on branch b lies high on that branch. -/
  high : ∀ u b, tag u = some (some b) → ∀ z ∈ U u,
    (if u = none then δ else 1 - δ) < P.height z b

/-- A small cover admits a partial colouring with the hub and every occupied
index coloured. -/
theorem labels (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hs : P.Small U δ) :
    Nonempty (P.Labels U δ) := by
  classical
  let high (i : ℕ) := ∃ z ∈ U none, 2 * δ < P.height z i
  let root : Option ℕ := if h : ∃ i, high i then some h.choose else none
  let occ (u : Vertex n) := ∃ x, P.point x ∈ U u
  let tag (u : Vertex n) : Option (Option ℕ) :=
    if u = none then some root else
    if h : occ u then some ((mark h.choose).map Prod.fst) else none
  have low (u : Vertex n) (hu : tag u = some none) (z : Y) (hz : z ∈ U u) (i : ℕ) :
      P.height z i ≤ if u = none then 2 * δ else δ := by
    by_cases he : u = none
    · subst u
      simp only [tag, ↓reduceIte, Option.some.injEq] at hu ⊢
      exact le_of_not_gt fun h ↦ by
        have hh : ∃ i, high i := ⟨i, z, hz, h⟩
        simp [root, hh] at hu
    rw [ite_eq_right he]
    by_cases ho : occ u
    · have hm : mark ho.choose = none := by simpa [tag, he, ho] using hu
      have := hs u z hz _ ho.choose_spec i
      rw [P.origin _ hm, sub_zero] at this
      exact this.le
    simp [tag, he, ho] at hu
  have upper (u : Vertex n) (b : ℕ) (hu : tag u = some (some b)) (z : Y) (hz : z ∈ U u) :
      (if u = none then δ else 1 - δ) < P.height z b := by
    by_cases he : u = none
    · subst u
      simp only [tag, ↓reduceIte, Option.some.injEq] at hu ⊢
      by_cases hh : ∃ i, high i
      · have hb : hh.choose = b := by simpa [root, hh] using hu
        obtain ⟨w, hw, hw'⟩ := (show high b from hb ▸ hh.choose_spec)
        linarith [hs none w hw z hz b]
      simp [root, hh] at hu
    rw [ite_eq_right he]
    by_cases ho : occ u
    · obtain ⟨t, ht⟩ : ∃ t, mark ho.choose = some (b, t) := by
        simpa [tag, he, ho, Option.map_eq_some_iff] using hu
      have h := hs u _ ho.choose_spec z hz b
      rw [P.branch _ _ _ ht, spoke, ite_eq_left rfl] at h
      linarith [(P.valid _ _ _ ht).1]
    simp [tag, he, ho] at hu
  refine ⟨⟨⟨tag, root, by simp [tag]⟩, ?_, low, upper⟩⟩
  intro x u hx
  have ho : occ u := ⟨x, hx⟩
  obtain ⟨c, hc⟩ : ∃ c, tag u = some c := by
    by_cases he : u = none <;> simp [tag, he, ho]
  change tag u = some ((mark x).map Prod.fst)
  rw [hc]
  apply congrArg some
  cases c with
  | none =>
    rcases h : mark x with _ | ⟨b, t⟩
    · rfl
    have hh := low u hc _ hx b
    rw [P.branch _ _ _ h, spoke, ite_eq_left rfl] at hh
    split at hh <;> linarith [(P.valid _ _ _ h).1]
  | some b =>
    have hpos : 0 < P.height (P.point x) b := by
      have := upper u b hc _ hx
      split at this <;> linarith
    rcases h : mark x with _ | ⟨i, t⟩
    · rw [P.origin _ h] at hpos
      exact (lt_irrefl _ hpos).elim
    rw [P.branch _ _ _ h, spoke] at hpos
    split at hpos
    · subst i
      rfl
    exact (lt_irrefl _ hpos).elim

end Placement

end TopologyByExample.GraphApprox
