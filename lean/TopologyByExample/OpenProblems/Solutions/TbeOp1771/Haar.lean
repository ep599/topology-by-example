/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Admissibility
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Targets
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Correlated pairs in the Cantor group

Haar measure is invariant under translations and vanishes on countable sets.
Two tagged copies give the marginal measure. Translation by a prescribed infinite-
support sequence realizes an allowed opposite-tag pair almost surely.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology Function
open TopologyByExample.ScaleSets
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

/-- The space of binary sequences with the product topology. -/
abbrev BinarySeq := ℕ → Bool
/-- Two disjoint clopen copies of Cantor space. -/
abbrev TaggedSeq := Bool × BinarySeq

/-- The coupled draw realizes a prescribed XOR. -/
def drawPair (S : Set BinarySeq) (d : S) (z : BinarySeq) : TaggedSeq × TaggedSeq :=
  ((false, z), (true, fun n ↦ Bool.xor (z n) (d.val n)))

/-- Opposite tagged points must have infinitely supported XOR. -/
def allowedPairs : Set (TaggedSeq × TaggedSeq) :=
  {z | z.1.1 = z.2.1 ∨ (fun n ↦ Bool.xor (z.1.2 n) (z.2.2 n)) ∈ infiniteSupport}

local instance : NonUnitalCommRing Bool := GeneralizedBooleanAlgebra.toNonUnitalCommRing
local instance : IsTopologicalAddGroup Bool :=
  { continuous_add := continuous_of_discreteTopology,
    continuous_neg := continuous_of_discreteTopology }

private theorem xor_eq_add (a b : Bool) : Bool.xor a b = a + b := by
  cases a <;> cases b <;> rfl

private theorem xor_seq (a b : BinarySeq) : (fun n ↦ Bool.xor (a n) (b n)) = a + b := by
  funext n
  change Bool.xor (a n) (b n) = a n + b n
  exact xor_eq_add _ _

private theorem coin_noAtoms : NullSingletonClass (Measure.addHaar : Measure BinarySeq) := by
  let : (𝓝[≠] (0 : BinarySeq)).NeBot := by
    refine ⟨fun h ↦ ?_⟩
    let : DiscreteTopology BinarySeq :=
      discreteTopology_iff_isOpen_singleton_zero.mpr ((isOpen_singleton_iff_punctured_nhds _).mpr h)
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := BinarySeq))
  infer_instance

/-- Haar measure on the Cantor group and the sum of its copies on the two tags satisfy
the sampling tests for all targets with infinite support. -/
theorem exists_sampling_laws (S : Set BinarySeq) (hS : S ⊆ infiniteSupport) :
    ∃ (μ : Measure TaggedSeq) (ν : Measure BinarySeq), IsFiniteMeasure μ ∧
      IsFiniteMeasure ν ∧ NeZero ν ∧ FullPairs μ ν (drawPair S) allowedPairs ∧
      (∀ d, Tendsto (fun z ↦ (drawPair S d z).1) (ae ν) (ae μ)) ∧
      (∀ d, Tendsto (fun z ↦ (drawPair S d z).2) (ae ν) (ae μ)) := by
  let ν : Measure BinarySeq := Measure.addHaar
  let : NullSingletonClass ν := coin_noAtoms
  let tag (j : Bool) (z : BinarySeq) : TaggedSeq := (j, z)
  have htag (j) : Measurable (tag j) := measurable_const.prodMk measurable_id
  let μ := ν.map (tag false) + ν.map (tag true)
  have htag₀ : Tendsto (tag false) (ae ν) (ae μ) :=
    (ν.tendsto_ae_map (htag false).aemeasurable).mono_right (ae_mono (Measure.le_add_right le_rfl))
  have htag₁ : Tendsto (tag true) (ae ν) (ae μ) :=
    (ν.tendsto_ae_map (htag true).aemeasurable).mono_right (ae_mono (Measure.le_add_left le_rfl))
  have hshift (a : BinarySeq) : Tendsto (fun b : BinarySeq ↦ b + a) (ae ν) (ae ν) :=
    (measurePreserving_add_right ν a).quasiMeasurePreserving.tendsto_ae
  have hinf : ∀ᵐ z ∂ν, z ∈ infiniteSupport := countable_finiteSupport.ae_notMem _
  have hm : MeasurableSet infiniteSupport := countable_finiteSupport.measurableSet.compl
  have hsection (a : TaggedSeq) : ∀ᵐ b ∂μ, b.2 + a.2 ∈ infiniteSupport := by
    apply ae_add_measure_iff.mpr
    have aux (j) : ∀ᵐ b ∂(ν.map (tag j)), b.2 + a.2 ∈ infiniteSupport :=
      (ae_map_iff (htag j).aemeasurable (hm.preimage (measurable_snd.add_const _))).2
        ((hshift a.2).eventually hinf)
    exact ⟨aux false, aux true⟩
  have hp : ∀ᵐ p ∂μ.prod μ, p.2.2 + p.1.2 ∈ infiniteSupport := by
    apply (Measure.ae_prod_iff_ae_ae (hm.preimage
      ((measurable_snd.comp measurable_snd).add (measurable_snd.comp measurable_fst)))).2
    exact Eventually.of_forall hsection
  refine ⟨μ, ν, inferInstance, inferInstance, inferInstance, ⟨?_, ?_, ?_⟩,
    fun _ ↦ htag₀, ?_⟩
  · filter_upwards [hp] with p h
    have hs : p.1.2 + p.2.2 ∈ infiniteSupport := add_comm p.1.2 p.2.2 ▸ h
    exact ⟨Or.inr (by simpa only [xor_seq] using hs), Or.inr (by simpa only [xor_seq] using h)⟩
  · exact Eventually.of_forall (fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩)
  · intro d
    apply Eventually.of_forall
    intro z
    have h₁ : (fun n ↦ Bool.xor (z n) (Bool.xor (z n) (d.val n))) = d.val := by
      funext n
      simp
    have h₂ : (fun n ↦ Bool.xor (Bool.xor (z n) (d.val n)) (z n)) = d.val := by
      funext n
      cases z n <;> cases d.val n <;> rfl
    exact ⟨Or.inr (h₁ ▸ hS d.property), Or.inr (h₂ ▸ hS d.property)⟩
  · intro d
    have he : (fun z ↦ (drawPair S d z).2) = (tag true ∘ fun b ↦ b + d.val) := by
      funext z
      exact Prod.ext rfl (xor_seq z d.val)
    rw [he]
    exact htag₁.comp (hshift d.val)

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
