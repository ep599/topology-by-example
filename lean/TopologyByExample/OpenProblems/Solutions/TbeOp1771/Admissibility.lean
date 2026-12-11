/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Adjoining points to a countable system of pair constraints

A countable history imposes conull restrictions on individual points, independent pairs,
and prescribed correlated pairs. Fubini gives conull sections at almost every new point.
Testing both directions also controls pairs of points chosen at different stages.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Topology
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

variable {Y T F : Type*} [MeasurableSpace Y] [MeasurableSpace F]

/-- The forward and reverse ordered pairs both belong to a constraint. -/
def Both (R : Set (Y × Y)) (a b : Y) : Prop := (a, b) ∈ R ∧ (b, a) ∈ R

/-- An individual's sections are conull in both directions. -/
def FullAt (μ : Measure Y) (R : Set (Y × Y)) (a : Y) : Prop :=
  ∀ᵐ b ∂μ, Both R a b

/-- The tests that are independent of the previously selected points. -/
structure FullPairs (μ : Measure Y) (ν : Measure F) (edge : T → F → Y × Y)
    (R : Set (Y × Y)) : Prop where
  /-- Both orders of an independent pair are allowed almost surely. -/
  independent : ∀ᵐ p ∂μ.prod μ, Both R p.1 p.2
  /-- A repeated point is allowed almost surely. -/
  diagonal : ∀ᵐ a ∂μ, Both R a a
  /-- Each prescribed correlated pair is allowed almost surely in both orders. -/
  graph : ∀ t, ∀ᵐ z ∂ν, Both R (edge t z).1 (edge t z).2

/-- All previously chosen points have conull sections and satisfy old constraints pairwise. -/
structure Compatible (μ : Measure Y) (P : Set Y) (R : Set (Y × Y)) : Prop where
  /-- Each ordered pair of old points is allowed. -/
  pair_mem : ∀ a ∈ P, ∀ b ∈ P, Both R a b
  /-- Every old point has conull sections in both directions. -/
  full : ∀ a ∈ P, FullAt μ R a

/-- The new points lie in the current reservoir and preserve compatibility. -/
def Admissible (μ : Measure Y) (P W Q : Set Y) (rels : Set (Set (Y × Y))) : Prop :=
  Q ⊆ W ∧ ∀ R ∈ rels, Compatible μ (P ∪ Q) R

variable {μ : Measure Y} {ν : Measure F} {edge : T → F → Y × Y}
  {P W Q : Set Y} {rels : Set (Set (Y × Y))}

/-- Compatibility passes to subsets of the points already chosen. -/
theorem compatible_mono {A B : Set Y} {R : Set (Y × Y)} (h : Compatible μ B R)
    (hAB : A ⊆ B) : Compatible μ A R :=
  ⟨fun a ha b hb ↦ h.pair_mem a (hAB ha) b (hAB hb), fun a ha ↦ h.full a (hAB ha)⟩

omit [MeasurableSpace Y] in
private theorem both_comm {R : Set (Y × Y)} {a b : Y} (h : Both R a b) : Both R b a :=
  ⟨h.2, h.1⟩

/-- A fair marginal draw can be adjoined to countable compatible history almost surely. -/
theorem ae_admissible_singleton [SFinite μ] (hP : P.Countable) (hW : W ∈ ae μ)
    (hR : rels.Countable)
    (hl : ∀ R ∈ rels, FullPairs μ ν edge R) (hc : ∀ R ∈ rels, Compatible μ P R) :
    ∀ᵐ x ∂μ, Admissible μ P W {x} rels := by
  have all (R) (hr : R ∈ rels) : ∀ᵐ x ∂μ, Compatible μ (P ∪ {x}) R := by
    have hsec := Measure.ae_ae_of_ae_prod (hl R hr).independent
    have hold : ∀ᵐ x ∂μ, ∀ p ∈ P, Both R p x :=
      (ae_ball_iff hP).2 ((hc R hr).full)
    filter_upwards [hsec, hold, (hl R hr).diagonal] with x hx hpx hd
    constructor
    · intro a ha b hb
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact (hc R hr).pair_mem a ha b hb
      · rcases mem_singleton_iff.mp hb with rfl
        exact hpx a ha
      · rcases mem_singleton_iff.mp ha with rfl
        exact both_comm (hpx b hb)
      · rcases mem_singleton_iff.mp ha with rfl
        rcases mem_singleton_iff.mp hb with rfl
        exact hd
    · intro a ha
      rcases ha with ha|ha
      · exact (hc R hr).full a ha
      · rcases mem_singleton_iff.mp ha with rfl
        exact hx
  filter_upwards [hW, (ae_ball_iff hR).2 all] with x hx hall
  exact ⟨singleton_subset_iff.mpr hx, hall⟩

/-- Two individually admissible points can be added together once their cross-pair is allowed. -/
theorem admissible_pair_of {a b : Y} (ha : Admissible μ P W {a} rels)
    (hb : Admissible μ P W {b} rels) (hab : ∀ R ∈ rels, Both R a b) :
    Admissible μ P W {a, b} rels := by
  constructor
  · exact insert_subset (ha.1 (mem_singleton a)) hb.1
  intro R hr
  have h₁ := ha.2 R hr
  have h₂ := hb.2 R hr
  constructor
  · intro p hp q hq
    rcases hp with hp|hp
    · rcases hq with hq|hq
      · exact h₁.pair_mem p (Or.inl hp) q (Or.inl hq)
      · rcases hq with he|he
        · subst q
          exact h₁.pair_mem p (Or.inl hp) a (Or.inr (mem_singleton a))
        · exact h₂.pair_mem p (Or.inl hp) q (Or.inr he)
    · rcases hp with he|he
      · subst p
        rcases hq with hq|hq
        · exact h₁.pair_mem a (Or.inr (mem_singleton a)) q (Or.inl hq)
        · rcases hq with hq|hq
          · subst q
            exact h₁.pair_mem a (Or.inr (mem_singleton a)) a (Or.inr (mem_singleton a))
          · rcases mem_singleton_iff.mp hq with rfl
            exact hab R hr
      · rcases mem_singleton_iff.mp he with rfl
        rcases hq with hq|hq
        · exact h₂.pair_mem _ (Or.inr (mem_singleton _)) q (Or.inl hq)
        · rcases hq with hq|hq
          · subst q
            exact both_comm (hab R hr)
          · exact h₂.pair_mem _ (Or.inr (mem_singleton _)) q (Or.inr hq)
  · intro p hp
    rcases hp with hp|hp
    · exact h₁.full p (Or.inl hp)
    · rcases hp with hp|hp
      · subst p
        exact h₁.full a (Or.inr (mem_singleton a))
      · exact h₂.full p (Or.inr hp)

/-- Adjoining a jointly sampled pair only uses conullity of the two marginals and the cross-pair. -/
theorem ae_admissible_pair {L : Type*} {l : Filter L} {a b : L → Y}
    (hs : ∀ᵐ x ∂μ, Admissible μ P W {x} rels)
    (ha : Tendsto a l (ae μ)) (hb : Tendsto b l (ae μ)) (hR : rels.Countable)
    (hc : ∀ R ∈ rels, ∀ᶠ z in l, Both R (a z) (b z)) [CountableInterFilter l] :
    ∀ᶠ z in l, Admissible μ P W {a z, b z} rels := by
  filter_upwards [ha.eventually hs, hb.eventually hs, (eventually_countable_ball hR).2 hc]
    with z h1 h2 h3
  exact admissible_pair_of h1 h2 h3

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
