/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.MengerNotHurewicz
public import TopologyByExample.OpenProblems.Definitions

/-!
# Menger targets for sums in the Cantor group

Gap lengths code Baire space by infinitely supported binary sequences. This coding
carries an unbounded Menger family to a family of target sums. A continuous unbounded
image of the square is obtained by decoding the sums on one clopen component.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Topology
open TopologyByExample.CardinalCharacteristics TopologyByExample.SelectionPrinciples
open TopologyByExample.ScaleSets

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

/-- The positions of the ones in the binary code prescribed by a sequence of gaps. -/
private def marks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => marks f n + 1 + f (n + 1)

private theorem strictMono_marks (f : ℕ → ℕ) : StrictMono (marks f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [marks]
  omega

private theorem continuous_marks_coord (n : ℕ) : Continuous (fun f ↦ marks f n) := by
  induction n with
  | zero => exact continuous_apply 0
  | succ n ih => exact (ih.add continuous_const).add (continuous_apply (n + 1))

/-- Number of zeros before the first one and between successive ones. -/
def gap (x : infiniteSupport) : ℕ → ℕ
  | 0 => supportEnum x 0
  | n + 1 => supportEnum x (n + 1) - (supportEnum x n + 1)

/-- The gap decoder is continuous on the complement of finite support. -/
theorem continuous_gap : Continuous gap := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact (continuous_apply 0).comp continuous_supportEnum
  | succ n =>
    exact ((continuous_apply (n + 1)).comp continuous_supportEnum).sub
      (((continuous_apply n).comp continuous_supportEnum).add continuous_const)

private def encode (f : ℕ → ℕ) : ℕ → Bool := rangeCode (marks f)

private theorem encode_mem (f : ℕ → ℕ) : encode f ∈ infiniteSupport :=
  rangeCode_notMem_finiteSupport (strictMono_marks f)

private theorem continuous_encode : Continuous encode := by
  classical
  apply continuous_pi
  intro k
  let check (a : Fin (k + 1) → ℕ) : Bool := decide (∃ i, a i = k)
  have hc := (continuous_of_discreteTopology (f := check)).comp
    (continuous_pi fun i : Fin (k + 1) ↦ continuous_marks_coord i.val)
  apply hc.congr
  intro f
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, check, encode, rangeCode, decide_eq_true_eq, mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩
  · rintro ⟨i, hi⟩
    have hik : i ≤ marks f i := (strictMono_marks f).id_le i
    exact ⟨⟨i, by omega⟩, hi⟩

private theorem gap_encode (f : ℕ → ℕ) : gap ⟨encode f, encode_mem f⟩ = f := by
  have h : supportEnum ⟨encode f, encode_mem f⟩ = marks f :=
    supportEnum_rangeCode (strictMono_marks f)
  funext n
  cases n with
  | zero => simp only [gap, h, marks]
  | succ n =>
    simp only [gap, h, marks]
    omega

/-- There is a Menger target family of infinite-support sequences with unbounded gaps. -/
theorem exists_menger_unbounded_gap :
    ∃ S : Set (ℕ → Bool), S ⊆ infiniteSupport ∧ Menger S ∧
      IsUnbounded (gap '' (Subtype.val ⁻¹' S)) := by
  classical
  obtain ⟨A, _, _, hM, hH⟩ := exists_cantor_menger_not_hurewicz_cardinal_d
  let : ZeroDimensionalSpace A :=
    zeroDimensionalSpace_of_isInducing IsEmbedding.subtypeVal.isInducing
  rw [hurewicz_iff_continuous_images_bounded] at hH
  push Not at hH
  obtain ⟨f, hf, hu⟩ := hH
  let t : A → (ℕ → Bool) := encode ∘ f
  let S := range t
  have hS : S ⊆ infiniteSupport := by
    rintro _ ⟨x, rfl⟩
    exact encode_mem _
  let : ZeroDimensionalSpace S :=
    zeroDimensionalSpace_of_isInducing IsEmbedding.subtypeVal.isInducing
  refine ⟨S, hS, menger_of_continuous_surjective (Set.rangeFactorization t)
    ((continuous_encode.comp hf).subtype_mk _) Set.rangeFactorization_surjective hM, ?_⟩
  intro hb
  apply hu
  obtain ⟨g, hg⟩ := hb
  refine ⟨g, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hg _ ⟨⟨t x, encode_mem _⟩, mem_range_self x, gap_encode _⟩

/-- A continuous Baire-space image witnessing failure of Hurewicz selection on the square.
Only the component with ordered tags (false, true) is used to realize the prescribed sums. -/
theorem exists_unbounded_square_image {X : Set (Bool × (ℕ → Bool))} {S : Set (ℕ → Bool)}
    (hu : IsUnbounded (gap '' (Subtype.val ⁻¹' S)))
    (havoid : ∀ a b, (false, a) ∈ X → (true, b) ∈ X →
      (fun n ↦ Bool.xor (a n) (b n)) ∈ infiniteSupport)
    (hrealize : ∀ d ∈ S, ∃ a b, (false, a) ∈ X ∧ (true, b) ∈ X ∧
      (fun n ↦ Bool.xor (a n) (b n)) = d) :
    ∃ f : (X × X) → ℕ → ℕ, Continuous f ∧ IsUnbounded (range f) := by
  let gate (q : Bool × Bool × Bool × Bool) : Bool :=
    if q.1 = false ∧ q.2.1 = true then Bool.xor q.2.2.1 q.2.2.2 else true
  let code (p : X × X) (n : ℕ) : Bool :=
    gate (p.1.val.1, p.2.val.1, p.1.val.2 n, p.2.val.2 n)
  have hc : Continuous code := by
    apply continuous_pi
    intro n
    apply (continuous_of_discreteTopology (f := gate)).comp
    fun_prop
  have hinf (p : X × X) : code p ∈ infiniteSupport := by
    by_cases h : p.1.val.1 = false ∧ p.2.val.1 = true
    · have h₁ : (false, p.1.val.2) ∈ X := by simpa only [← h.1] using p.1.property
      have h₂ : (true, p.2.val.2) ∈ X := by simpa only [← h.2] using p.2.property
      simpa only [code, gate, ite_eq_left h] using havoid _ _ h₁ h₂
    · change (support (code p)).Infinite
      have hfull : support (code p) = univ := by
        apply eq_univ_of_forall
        intro n
        change (if p.1.val.1 = false ∧ p.2.val.1 = true then _ else true) = true
        rw [ite_eq_right h]
      rw [hfull]
      exact infinite_univ
  let liftCode (p : X × X) : infiniteSupport := ⟨code p, hinf p⟩
  refine ⟨gap ∘ liftCode, continuous_gap.comp (hc.subtype_mk _), ?_⟩
  rintro ⟨g, hg⟩
  apply hu
  refine ⟨g, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨a, b, ha, hb, he⟩ := hrealize _ hd
  let p : X × X := (⟨(false, a), ha⟩, ⟨(true, b), hb⟩)
  have hp : liftCode p = d := by
    apply Subtype.ext
    simpa only [liftCode, code, gate, p, true_and, ite_true] using he
  exact hg _ ⟨p, congrArg gap hp⟩

/-- An unbounded continuous image contradicts the catalogue's Hurewicz property. -/
theorem not_isHurewiczSpace_of_unbounded_image {Z : Type} [TopologicalSpace Z]
    (f : Z → ℕ → ℕ) (hf : Continuous f) (hu : IsUnbounded (range f)) :
    ¬ OpenProblems.IsHurewiczSpace Z := by
  classical
  intro hh
  have h : Hurewicz Z := by
    intro U hU hn
    obtain ⟨F, hF, hγ⟩ := hh U fun n ↦ ⟨hU n, hn n⟩
    refine ⟨fun n ↦ (hF n).1.toFinset, ?_, ?_⟩
    · simpa using fun n ↦ (hF n).2
    · simpa using hγ
  exact hu (h.isEventuallyBounded_range hf)

/-- Realizing all target sums in one component of the square precludes Hurewicz selection. -/
theorem not_isHurewiczSpace_square_of_target_sums
    {X : Set (Bool × (ℕ → Bool))} {S : Set (ℕ → Bool)}
    (hu : IsUnbounded (gap '' (Subtype.val ⁻¹' S)))
    (havoid : ∀ a b, (false, a) ∈ X → (true, b) ∈ X →
      (fun n ↦ Bool.xor (a n) (b n)) ∈ infiniteSupport)
    (hrealize : ∀ d ∈ S, ∃ a b, (false, a) ∈ X ∧ (true, b) ∈ X ∧
      (fun n ↦ Bool.xor (a n) (b n)) = d) :
    ¬ OpenProblems.IsHurewiczSpace (X × X) := by
  obtain ⟨f, hf, hfu⟩ := exists_unbounded_square_image hu havoid hrealize
  exact not_isHurewiczSpace_of_unbounded_image f hf hfu

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
