/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Definitions
public import TopologyByExample.Theorems.ContinuousSelections
public import TopologyByExample.Operators.CountablePower
public import Mathlib.Topology.Instances.CantorSet
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Covers
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Targets
public import TopologyByExample.OpenProblems.SpmAndArxivSurveys
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Haar

/-!
# A Hurewicz set whose square is Menger and fails the Hurewicz property

Under CH choose two tagged sets of binary sequences. Their union meets each Borel null
set countably and its square is Menger. Their sums include a family whose gap lengths
are unbounded in Baire space, so the square fails the Hurewicz property. Encoding the
tag as the first Cantor coordinate gives a set of reals. This answers Samet and
Tsaban, SPM Bulletin 18, Problem 3.4 (https://arxiv.org/abs/math/0609401).

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open TopologyByExample.SelectionPrinciples TopologyByExample.CardinalCharacteristics

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

private theorem cat_hurewicz {Z : Type} [TopologicalSpace Z] :
    OpenProblems.IsHurewiczSpace Z ↔ Hurewicz Z := by
  classical
  constructor
  · intro hh U hU hn
    obtain ⟨F, hF, hγ⟩ := hh U fun n ↦ ⟨hU n, hn n⟩
    refine ⟨fun n ↦ (hF n).1.toFinset, ?_, ?_⟩
    · simpa using fun n ↦ (hF n).2
    · simpa using hγ
  · intro hh U hU
    obtain ⟨F, hF, hγ⟩ := hh U (fun n ↦ (hU n).1) (fun n ↦ (hU n).2)
    exact ⟨fun n ↦ ↑(F n), fun n ↦ ⟨(F n).finite_toSet, hF n⟩, hγ⟩

private theorem cat_menger {Z : Type} [TopologicalSpace Z] :
    OpenProblems.IsMengerSpace Z ↔ Menger Z := by
  classical
  constructor
  · intro hh U hU
    obtain ⟨F, hF, hcover⟩ := hh U hU
    refine ⟨fun n ↦ (hF n).1.toFinset, ?_, ?_⟩
    · simpa using fun n ↦ (hF n).2
    · simpa using hcover
  · intro hh U hU
    obtain ⟨F, hF, hcover⟩ := hh U hU
    exact ⟨fun n ↦ ↑(F n), fun n ↦ ⟨(F n).finite_toSet, hF n⟩, hcover⟩

/-- Embed the tagged space into the real Cantor set and transfer the three covering properties. -/
theorem exists_real_witness (X : Set (Bool × (ℕ → Bool)))
    (hB : ∀ f : X → ℕ → ℕ, Continuous f → IsEventuallyBounded (range f))
    (hM : OpenProblems.IsMengerSpace (X × X)) (hn : ¬ OpenProblems.IsHurewiczSpace (X × X)) :
    ∃ S : Set ℝ, OpenProblems.IsHurewiczSpace S ∧ OpenProblems.IsMengerSpace (S × S) ∧
      ¬ OpenProblems.IsHurewiczSpace (S × S) := by
  classical
  let enc (y : Bool × (ℕ → Bool)) : ℕ → Bool := Nat.rec y.1 (fun n _ ↦ y.2 n)
  have hec : Continuous enc := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have hei : Function.Injective enc := by
    intro p q hpq
    exact Prod.ext (congrFun hpq 0) (funext fun n ↦ congrFun hpq (n+1))
  let b := (hec.isClosedEmbedding hei).isEmbedding.comp
    (IsEmbedding.subtypeVal (p := fun x ↦ x ∈ X))
  let j : X → ℝ := ((↑) : cantorSet → ℝ) ∘ cantorSetHomeomorphNatToBool.symm ∘ enc ∘ Subtype.val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp
    (cantorSetHomeomorphNatToBool.symm.isEmbedding.comp b)
  let S := range j
  let e : X ≃ₜ S := hj.toHomeomorph
  let p := e.prodCongr e
  let : ZeroDimensionalSpace (ℕ → Bool) :=
    (zeroDimensionalSpace_pi_nat_iff (X := Bool)).mpr inferInstance
  let : ZeroDimensionalSpace X := zeroDimensionalSpace_of_isInducing b.isInducing
  let : ZeroDimensionalSpace S := zeroDimensionalSpace_of_isInducing
    (b.isInducing.comp e.symm.isInducing)
  refine ⟨S, cat_hurewicz.mpr ?_, cat_menger.mpr ?_, fun hs ↦ hn (cat_hurewicz.mpr ?_)⟩
  · apply hurewicz_of_continuous_images_bounded
    intro f hf
    simpa only [e.surjective.range_comp] using hB (f ∘ e) (hf.comp e.continuous)
  · apply menger_of_continuous_images_not_dominating
    intro f hf
    have h := (cat_menger.mp hM).not_isDominating_range (hf.comp p.continuous)
    rwa [p.surjective.range_comp] at h
  · apply hurewicz_of_continuous_images_bounded
    intro f hf
    have h := (cat_hurewicz.mp hs).isEventuallyBounded_range (hf.comp p.symm.continuous)
    rwa [p.symm.surjective.range_comp] at h

end TopologyByExample.OpenProblems.Solutions.TbeOp1771

open Set Filter MeasureTheory Topology Function Cardinal
open scoped Cardinal
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples CardinalCharacteristics ScaleSets
private theorem finish_of_laws
    (law : ∀ S : Set BinarySeq, S ⊆ infiniteSupport →
      ∃ (μ : Measure TaggedSeq) (ν : Measure BinarySeq), IsFiniteMeasure μ ∧
        IsFiniteMeasure ν ∧ NeZero ν ∧ FullPairs μ ν (drawPair S) allowedPairs ∧
        (∀ d, Tendsto (fun z ↦ (drawPair S d z).1) (ae ν) (ae μ)) ∧
        (∀ d, Tendsto (fun z ↦ (drawPair S d z).2) (ae ν) (ae μ))) :
    OpenProblems.SpmAndArxivSurveys.SpmChHurewiczSquareMengerNotHurewicz := by
  classical
  intro hCH
  obtain ⟨S, hs, hM, hu⟩ := exists_menger_unbounded_gap
  have hne : S.Nonempty := by
    by_contra! he
    exact hu ⟨fun _ ↦ 0, by simp [he]⟩
  let : Nonempty S := hne.to_subtype
  have hcard : #S ≤ 𝔠 := calc
    #S ≤ #(ℕ → Bool) := mk_le_of_injective (Subtype.val_injective (p := fun x ↦ x ∈ S))
    _ = 𝔠 := by simp
  obtain ⟨μ, ν, hμ, hν, hn, hlarge, hfst, hsnd⟩ := law S hs
  let := hμ
  let := hν
  let := hn
  have hedge : Continuous (Function.uncurry (drawPair S)) := by
    apply Continuous.prodMk
    · exact continuous_const.prodMk continuous_snd
    · refine continuous_const.prodMk (continuous_pi fun n ↦ ?_)
      have hp : Continuous (fun x : S × BinarySeq ↦ (x.2 n, x.1.val n)) :=
        ((continuous_apply n).comp continuous_snd).prodMk
          (((continuous_apply n).comp continuous_subtypeVal).comp continuous_fst)
      exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ Bool.xor p.1 p.2)).comp hp
  obtain ⟨X, hb, hM', hreal, hbase⟩ :=
    construct hCH hcard allowedPairs hlarge hM hedge hfst hsnd
  apply exists_real_witness X hb hM'
  apply not_isHurewiczSpace_square_of_target_sums hu
  · intro a b ha hb
    exact (hbase _ ha _ hb).resolve_left Bool.false_ne_true
  · intro d hd
    obtain ⟨z, h1, h2⟩ := hreal ⟨d, hd⟩
    exact ⟨z, fun n ↦ Bool.xor (z n) (d n), h1, h2, by funext n; simp⟩

/-- Under CH a Hurewicz set of reals can have a Menger square that fails the Hurewicz property. -/
theorem ch_hurewicz_square_menger_not_hurewicz :
    OpenProblems.SpmAndArxivSurveys.SpmChHurewiczSquareMengerNotHurewicz :=
  finish_of_laws exists_sampling_laws

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
