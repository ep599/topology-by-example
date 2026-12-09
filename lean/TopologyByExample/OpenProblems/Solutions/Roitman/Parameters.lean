/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.EventualBounds
public import TopologyByExample.Spaces.OmegaOne

/-!
# Parameters for a recursion of length ω₁

When the dominating number is ℵ₁, taking the maximum of each member of an eventually
dominating family with each natural constant gives a pointwise dominating family of the same
size. To schedule pairs of countable ordinals, give every pair uncountably many potential
stages. They cannot all precede the first ordinal of the pair.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public section

open Set Filter Cardinal Function
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.Roitman

private theorem card_stages : #OmegaOne = ℵ₁ := by
  change #(Ordinal.omega 1 : Ordinal.{0}).ToType = _
  rw [Cardinal.mk_toType, Ordinal.card_omega]

/-- A family indexed by ω₁ which dominates every natural sequence at every coordinate. -/
theorem exists_pointwise_dominating (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    ∃ d : OmegaOne → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ i, ∀ n, g n ≤ d i n := by
  classical
  obtain ⟨F, hF, hc⟩ := CardinalCharacteristics.exists_dominating_cardinal_eq
  obtain ⟨e⟩ : Nonempty (OmegaOne ≃ F × ℕ) := by
    apply Cardinal.eq.mp
    rw [mk_prod, lift_id, lift_id, mk_nat, hc, h, card_stages]
    exact (mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero).symm
  refine ⟨fun i n ↦ max ((e i).1.val n) (e i).2, ?_⟩
  intro g
  obtain ⟨f, hf, hfg⟩ := hF g
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
  let k := (Finset.range N).sup g
  refine ⟨e.symm (⟨f, hf⟩, k), fun n ↦ ?_⟩
  simp only [e.apply_symm_apply]
  by_cases hn : n < N
  · exact (Finset.le_sup (f := g) (Finset.mem_range.mpr hn)).trans (le_max_right ..)
  · exact (hN n (le_of_not_gt hn)).trans (le_max_left ..)

/-- Every pair receives a stage no earlier than its first coordinate. -/
theorem exists_schedule :
    ∃ s : OmegaOne → OmegaOne × OmegaOne, (∀ ξ, (s ξ).1 ≤ ξ) ∧ Surjective s := by
  classical
  obtain ⟨e⟩ : Nonempty (OmegaOne ≃ (OmegaOne × OmegaOne) × OmegaOne) := by
    apply Cardinal.eq.mp
    simp only [mk_prod, lift_id, card_stages]
    rw [mul_eq_self (aleph0_le_aleph 1), mul_eq_self (aleph0_le_aleph 1)]
  let s (i : OmegaOne) := if (e i).1.1 ≤ i then (e i).1 else (i, i)
  refine ⟨s, fun i ↦ ?_, fun p ↦ ?_⟩
  · dsimp [s]
    split <;> simp_all
  · have hx : ∃ j, p.1 ≤ e.symm (p, j) := by
      by_contra! h
      let f (j : OmegaOne) : Iio p.1 := ⟨_, h j⟩
      have hf : Injective f := fun x y hxy ↦ congrArg Prod.snd
        (e.symm.injective (Subtype.ext_iff.mp hxy))
      let : Countable (Iio p.1) := (OmegaOne.countable_Iio _).to_subtype
      exact not_countable (α := OmegaOne) hf.countable
    obtain ⟨j, hj⟩ := hx
    exact ⟨e.symm (p, j), by simp [s, hj]⟩

end TopologyByExample.OpenProblems.Solutions.Roitman
