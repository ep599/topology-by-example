/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TopologyByExample.Theorems.LuzinSets
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecificLimits.Basic
public import TopologyByExample.Theorems.EventualBounds
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.SquareArrays
public import TopologyByExample.OpenProblems.Definitions
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Recursion

/-!
# Countable tasks and the covering properties of the resulting set

Under CH the countable ordinals enumerate null Borel sets, open arrays, and targets.
Meeting each null set countably bounds all continuous Baire-space images of the factor.
The array selections yield Menger selections for arbitrary open covers of its square.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Function Cardinal MeasureTheory
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771.Tasks

/-- Under CH every nonempty type of size at most continuum is covered by countable ordinals. -/
theorem enumerate_of_le {A : Type} [Nonempty A] (hCH : continuum.{0} = aleph 1)
    (hA : #A ≤ 𝔠) : ∃ e : OmegaOne → A, Surjective e := by
  have h : #A ≤ #OmegaOne := by rwa [OrdinalCardinalities.omegaOne, ← hCH]
  obtain ⟨j⟩ := h
  exact ⟨invFun j, (leftInverse_invFun j.injective).surjective⟩

/-- The Borel null sets in a countably generated measurable space can be enumerated under CH. -/
theorem enumerate_null {Y : Type} [m : MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (μ : Measure Y) (hCH : continuum.{0} = aleph 1) :
    ∃ N : OmegaOne → Set Y, (∀ a, MeasurableSet (N a) ∧ μ (N a) = 0) ∧
      ∀ B : Set Y, MeasurableSet B → μ B = 0 → ∃ a, N a = B := by
  let Borel := {s : Set Y | MeasurableSet s}
  let Null := {s : Set Y | MeasurableSet s ∧ μ s = 0}
  have : Nonempty Null := ⟨⟨∅, MeasurableSet.empty, measure_empty⟩⟩
  have hb : #Borel ≤ 𝔠 := by
    obtain ⟨g, hc, heq⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Y)
    change #{s : Set Y | @MeasurableSet Y m s} ≤ 𝔠
    rw [heq]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (hc.le_aleph0.trans aleph0_lt_continuum.le)
  obtain ⟨e, he⟩ := enumerate_of_le (A := Null) hCH
    ((mk_le_mk_of_subset (show Null ⊆ Borel from fun _ hz ↦ hz.1)).trans hb)
  refine ⟨fun a ↦ (e a).val, fun a ↦ (e a).property, fun s hs hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := he ⟨s, hs, hn⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp1771.Tasks

open Set Filter MeasureTheory Topology
open scoped ENNReal
open TopologyByExample.CardinalCharacteristics

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771.Unary

/-- Meeting each measurable null set countably bounds every continuous Baire-space image. -/
theorem bounded_images {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {X : Set Y}
    (hn : ∀ N : Set Y, MeasurableSet N → μ N = 0 → (X ∩ N).Countable)
    (f : X → ℕ → ℕ) (hf : Continuous f) : IsEventuallyBounded (range f) := by
  classical
  have ho (n m : ℕ) : IsOpen {x : X | f x n ≤ m} :=
    (isOpen_discrete (Iic m)).preimage ((continuous_apply n).comp hf)
  choose W hW heq using fun n m ↦ isOpen_induced_iff.mp (ho n m)
  let U (n m : ℕ) := ⋃ k ∈ Finset.range (m+1), W n k
  have hU n m : IsOpen (U n m) := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hW n k
  have hmono n : Monotone (U n) := by
    intro i j hij z hz
    obtain ⟨k, hk, he⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le
      (Nat.succ_le_succ hij)), he⟩
  have agrees (x : X) n m : x.val ∈ U n m ↔ f x n ≤ m := by
    constructor
    · intro h
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp h
      exact ((Set.ext_iff.mp (heq n k) x).mp hx).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    · intro h
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
        (Set.ext_iff.mp (heq n m) x).mpr h⟩
  let B := ⋂ n, ⋃ m, U n m
  have hB : MeasurableSet B := MeasurableSet.iInter fun n ↦ (isOpen_iUnion (hU n)).measurableSet
  have inc (x : X) : x.val ∈ B := mem_iInter.mpr fun n ↦
    mem_iUnion.mpr ⟨f x n, (agrees x _ _).mpr le_rfl⟩
  obtain ⟨δ, hpos, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (show (∞ : ℝ≥0∞) ≠ 0 by simp) ℕ
  have small (n : ℕ) : ∃ m, μ (B \ U n m) < δ n := by
    have hem : (⋂ m, B \ U n m) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hz := mem_iInter.mp hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp (hz 0).1 n)
      exact (hz m).2 hm
    have lim := tendsto_measure_iInter_atTop (μ := μ)
      (fun m ↦ (hB.diff (hU n m).measurableSet).nullMeasurableSet)
      (show Antitone fun m ↦ B \ U n m from fun i j hij ↦ sdiff_subset_sdiff_right (hmono n hij))
      ⟨0, measure_ne_top _ _⟩
    rw [hem, measure_empty] at lim
    exact (lim.eventually (gt_mem_nhds (hpos n))).exists
  choose g hg using small
  let bad := {y | ¬ ∀ᶠ n in atTop, y ∉ B \ U n (g n)}
  have hbad : μ bad = 0 := ae_iff.mp (ae_eventually_notMem
    ((tsum_le_tsum fun n ↦ (hg n).le).trans_lt hsum).ne)
  let N := toMeasurable μ bad
  have exc := hn N (measurableSet_toMeasurable _ _) ((measure_toMeasurable bad).trans hbad)
  have hpre : (Subtype.val ⁻¹' N : Set X).Countable := by
    apply (exc.preimage Subtype.val_injective).mono
    intro z hz
    exact ⟨z.property, hz⟩
  obtain ⟨b, hb⟩ := isEventuallyBounded_of_countable (hpre.image f)
  refine ⟨fun n ↦ max (g n) (b n), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x.val ∈ N
  · filter_upwards [hb (f x) ⟨x, hx, rfl⟩] with n h using h.trans (le_max_right _ _)
  · have hgood : ∀ᶠ n in atTop, x.val ∉ B \ U n (g n) :=
      not_not.mp (fun h ↦ hx (subset_toMeasurable μ bad h))
    filter_upwards [hgood] with n h using
      ((agrees x _ _).mp (not_not.mp (fun hh ↦ h ⟨inc x, hh⟩))).trans (le_max_left _ _)

end TopologyByExample.OpenProblems.Solutions.TbeOp1771.Unary

open Set Topology TopologicalSpace
open TopologyByExample.SelectionPrinciples
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

/-- Ambient array selections on the square give Menger selections for relative covers. -/
theorem square_menger_of_arrays {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    (X : Set Y) (h : ∀ A : SquareArray Y,
      (∀ a ∈ X, ∀ b ∈ X, ∀ n, ∃ m, (a, b) ∈ A.U n m) →
        ∃ g, ∀ a ∈ X, ∀ b ∈ X, (a, b) ∈ A.selected g) :
    OpenProblems.IsMengerSpace (X × X) := by
  classical
  intro C hC
  have hc (n : ℕ) : IsOpenCover (C n) := hC n
  have choose_row (n : ℕ) : ∃ V : ℕ → C n, ∀ x : X × X, ∃ k, x ∈ (V k).val := by
    have : Nonempty (C n) := (hc n).nonempty.to_subtype
    obtain ⟨V, hV⟩ := isLindelof_univ.indexed_countable_subcover
      (fun c : C n ↦ c.val) (fun c ↦ (hc n).isOpen _ c.property)
      (fun x _ ↦ by
        obtain ⟨v, hv, hx⟩ := (hc n).covers x
        exact mem_iUnion.mpr ⟨⟨v, hv⟩, hx⟩)
    exact ⟨V, fun x ↦ mem_iUnion.mp (hV (mem_univ x))⟩
  choose V hv using choose_row
  let e (z : X × X) : Y × Y := (z.1.val, z.2.val)
  have he : IsInducing e := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  choose W ho hw using fun n k ↦ he.isOpen_iff.mp ((hc n).isOpen _ (V n k).property)
  let A : SquareArray Y := {
    U := fun n m ↦ ⋃ k ∈ Finset.range (m + 1), W n k
    op := fun n m ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ ho n k
    mono := fun n i j hij z hz ↦ by
      obtain ⟨k, hk, hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le
        (Nat.succ_le_succ hij)), hz⟩ }
  obtain ⟨g, hg⟩ := h A (fun a ha b hb n ↦ by
    let z : X × X := (⟨a, ha⟩, ⟨b, hb⟩)
    obtain ⟨k, hk⟩ := hv n z
    refine ⟨k, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩⟩
    exact (Set.ext_iff.mp (hw n k) z).mpr hk)
  let F (n : ℕ) : Set (Set (X × X)) := (fun k ↦ (V n k).val) '' ↑(Finset.range (g n + 1))
  have sub (n : ℕ) : F n ⊆ C n := by
    rintro _ ⟨k, _, rfl⟩
    exact (V n k).property
  refine ⟨F, fun n ↦ ⟨(Finset.finite_toSet _).image _, sub n⟩, ?_⟩
  change IsOpenCover (⋃ n, F n)
  constructor
  · constructor
    · exact ⟨(V 0 0).val, mem_iUnion.mpr ⟨0, 0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩
    · intro z
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hg _ z.1.property _ z.2.property)
      obtain ⟨k, hk, hz⟩ := mem_iUnion₂.mp hn
      exact ⟨(V n k).val, mem_iUnion.mpr ⟨n, k, hk, rfl⟩, (Set.ext_iff.mp (hw n k) z).mp hz⟩
    · intro hall
      obtain ⟨n, hn⟩ := mem_iUnion.mp hall
      exact (hc n).not_univ (sub n hn)
  · intro v hv
    obtain ⟨n, hn⟩ := mem_iUnion.mp hv
    exact (hc n).isOpen _ (sub n hn)

end TopologyByExample.OpenProblems.Solutions.TbeOp1771

open Set Filter MeasureTheory Topology Function Cardinal
open scoped Cardinal
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples CardinalCharacteristics

/-- Under CH every increasing open array on the square occurs at a countable ordinal. -/
theorem enumerate_arrays {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    (hCH : continuum.{0} = aleph 1) :
    ∃ A : OmegaOne → SquareArray Y, Surjective A := by
  let enc (A : SquareArray Y) : LuzinGeneric.OpenSequences (Y × Y) :=
    fun n m ↦ ⟨A.U n m, A.op n m⟩
  have hinj : Injective enc := by
    intro A B h
    cases A with
    | mk v o i =>
      cases B with
      | mk w p j =>
        congr
        funext n m
        exact congrArg (fun f : LuzinGeneric.OpenSequences (Y × Y) ↦ (f n m : Set (Y × Y))) h
  let : Nonempty (SquareArray Y) :=
    ⟨⟨fun _ _ ↦ univ, fun _ _ ↦ isOpen_univ, fun _ ↦ monotone_const⟩⟩
  exact Tasks.enumerate_of_le hCH
    ((mk_le_of_injective hinj).trans LuzinGeneric.cardinal_openSequences)

variable {Y T F : Type} [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace T]
    [TopologicalSpace F] [MeasurableSpace F]
    {μ : Measure Y} {ν : Measure F} {edge : T → F → Y × Y}
    [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure μ]
    [T2Space F] [OpensMeasurableSpace F] [IsFiniteMeasure ν] [NeZero ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop (μ.prod μ)]
    [Measure.InnerRegularCompactLTTop ν] [Nonempty T]

/-- CH supplies a Menger square and a Hurewicz factor realizing the designated coupled draws. -/
theorem construct (hCH : continuum.{0} = aleph 1) (hcard : #T ≤ 𝔠)
    (base : Set (Y × Y)) (hlbase : FullPairs μ ν edge base)
    (hT : Menger T) (he : Continuous (Function.uncurry edge))
    (hfst : ∀ d, Tendsto (fun z ↦ (edge d z).1) (ae ν) (ae μ))
    (hsnd : ∀ d, Tendsto (fun z ↦ (edge d z).2) (ae ν) (ae μ)) :
    ∃ X : Set Y, (∀ f : X → ℕ → ℕ, Continuous f → IsEventuallyBounded (range f)) ∧
      OpenProblems.IsMengerSpace (X × X) ∧
      (∀ d, ∃ z, (edge d z).1 ∈ X ∧ (edge d z).2 ∈ X) ∧
      ∀ p ∈ X, ∀ q ∈ X, (p, q) ∈ base := by
  obtain ⟨A, hA⟩ := enumerate_arrays (Y := Y) hCH
  obtain ⟨t, ht⟩ := Tasks.enumerate_of_le hCH hcard
  obtain ⟨N, hN, hall⟩ := Tasks.enumerate_null μ hCH
  obtain ⟨X, hnull, hreal, hbase, hselection⟩ := build_square A t N (fun a ↦ (hN a).2)
    base hlbase hT he hfst hsnd
  refine ⟨X, Unary.bounded_images μ ?_, square_menger_of_arrays X ?_, ?_, hbase⟩
  · intro B hb hn
    obtain ⟨a, rfl⟩ := hall B hb hn
    exact hnull a
  · intro B
    obtain ⟨a, rfl⟩ := hA B
    exact hselection a
  · intro d
    obtain ⟨a, rfl⟩ := ht d
    exact hreal a

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
