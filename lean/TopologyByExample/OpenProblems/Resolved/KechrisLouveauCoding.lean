/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.EncyclopediaAndHandbook
public import TopologyByExample.OpenProblems.RecentProgress2
import TopologyByExample.Crosswalk.AssertDecl
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Two formulations of the Kechris–Louveau conjecture

TBE-OP-0044 uses eventual equality of real sequences. TBE-OP-0097 uses
sequences of points of Cantor space. A Borel isomorphism applied in each
coordinate carries one relation to the other. The orbit alternatives agree.

This file was written by Codex (OpenAI's GPT-6) under the direction of Evgenii Pavlov.
-/

namespace TopologyByExample.OpenProblems.Resolved.KechrisLouveauCoding

open RecentProgress2 TopologicalSpace

/-- On a space with its Borel σ-algebra the catalogue's closure test
is equivalent to measurability. -/
private theorem borel_iff {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} : IsBorelSet s ↔ MeasurableSet s := by
  constructor
  · intro hs
    exact hs {t | MeasurableSet t} (fun _ h ↦ h.measurableSet)
      (fun _ h ↦ MeasurableSet.compl h) (fun _ h ↦ MeasurableSet.iUnion h)
  · intro hs B ho hc hu
    exact MeasurableSet.induction_on_open (C := fun t _ ↦ t ∈ B) ho
      (fun t _ ↦ hc t) (fun f _ _ ↦ hu f) s hs

/-- Precompose a reduction of eventual equality with an injective Borel
coding of individual terms. The target needs no chosen measurable structure. -/
private theorem recode {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : A ≃ᵐ B) {E : X → X → Prop}
    (h : IsBorelReducible (fun x y : ℕ → B ↦ ∃ N : ℕ, ∀ n ≥ N, x n = y n) E) :
    IsBorelReducible (fun x y : ℕ → A ↦ ∃ N : ℕ, ∀ n ≥ N, x n = y n) E := by
  obtain ⟨f, hf, hr⟩ := h
  let code (x : ℕ → A) (n : ℕ) := e (x n)
  have hm : Measurable code :=
    Measurable.of_eval fun n ↦ e.measurable.comp (measurable_pi_apply n)
  refine ⟨f ∘ code, fun U hU ↦ borel_iff.mpr (hm (borel_iff.mp (hf U hU))), ?_⟩
  intro x y
  rw [Function.comp_apply, Function.comp_apply, ← hr]
  simp only [code, e.injective.eq_iff]

/-- TBE-OP-0097 and TBE-OP-0044 agree on every Borel equivalence relation. -/
public theorem dichotomy_iff_conjecture :
    KechrisLouveauE1DichotomyBorelEquivalenceRelations ↔
      EncyclopediaAndHandbook.KechrisLouveauEOneConjecture := by
  let e : ℝ ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable not_countable
  constructor
  · intro h X t E hX hE hB hn
    exact (h X E hX hE hB).resolve_left fun hr ↦ hn (recode e hr)
  · intro h X t E hX hE hB
    refine or_iff_not_imp_left.mpr fun hn ↦ h X E hX hE hB ?_
    exact fun hr ↦ hn (recode e.symm hr)

assert_standard_axioms dichotomy_iff_conjecture

end TopologyByExample.OpenProblems.Resolved.KechrisLouveauCoding
