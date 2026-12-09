/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Solutions.Roitman.Recursion
public import TopologyByExample.OpenProblems.Solutions.Roitman.Extend
public import TopologyByExample.OpenProblems.Solutions.Roitman.Parameters

/-!
# Roitman's problem when the dominating number is the first uncountable cardinal

We formalize Theorem 1.1 of José de Jesús Pelayo Gómez, arXiv:2610.00639v1 (2026).
A first dominating parameter selects blocks that meet an arbitrary infinite set.
A second one bounds its finite intersection with each earlier member of the family.
The stage assigned to those parameters captures the set on arbitrarily late blocks.
The argument is in ZFC. We do not address the paper's separate preservation assertions.

This file was written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov.
-/

public section

open Set Function Cardinal
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0020

open Roitman CardinalCharacteristics

private theorem exists_capture (d : OmegaOne → ℕ → ℕ)
    (hd : ∀ g : ℕ → ℕ, ∃ α, ∀ n, g n ≤ d α n)
    (s : OmegaOne → OmegaOne × OmegaOne) (hs : ∀ ξ, (s ξ).1 ≤ ξ) (hsur : Surjective s)
    (f : OmegaOne → Set ℕ) (hf : ∀ ξ, Good (block d) d s ξ (past ξ f) (f ξ))
    (y : Set ℕ) (hy : y.Infinite) : ∃ ξ, (y ∩ f ξ).Infinite := by
  classical
  by_contra! h
  choose q hq hgt using fun n : ℕ ↦ hy.exists_gt n
  obtain ⟨α,hα⟩ := hd q
  have hits (j) : q j ∈ block d α j :=
    Finset.mem_Icc.mpr ⟨(hgt j).le, (hα j).trans (le_max_right ..)⟩
  have hb (η : Iio α) : ∃ m, ∀ k ∈ y ∩ f η.val, k ≤ m := (h η.val).bddAbove
  choose bound hbound using hb
  let trace := Function.extend (code α) bound (fun _ ↦ 0)
  obtain ⟨β,hβ⟩ := hd trace
  obtain ⟨ξ,hξ⟩ := hsur (α,β)
  have hle : α ≤ ξ := by simpa only [hξ] using hs ξ
  have hsafe : y ⊆ safe (past ξ f) α (d β) := by
    intro k hk η he
    have hη := η.property.trans_le hle
    have hm := hbound η k ⟨hk, by simpa only [past, ite_eq_left hη] using he⟩
    exact hm.trans (by simpa [trace, (code α).injective.extend_apply] using hβ (code α η))
  have hc := (hf ξ).captures
  rw [hξ] at hc
  have cap := hc (fun j ↦ ⟨q j, hits j, hsafe (hq j)⟩)
  obtain ⟨m,hm⟩ := (h ξ).bddAbove
  obtain ⟨j,hj,hcap⟩ := cap (m+1)
  have e := hm (show q j ∈ y ∩ f ξ from ⟨hq j, hcap _ (hits j) (hsafe (hq j))⟩)
  have := hgt j
  omega

/-- If the dominating number is ℵ₁, there is a maximal almost disjoint family of size ℵ₁. -/
theorem proved : SetTheoreticFlagship.RoitmanDEqAleph1ImpliesAEqAleph1 := by
  classical
  intro h
  obtain ⟨d,hd⟩ := exists_pointwise_dominating h
  obtain ⟨s,hs,hsur⟩ := exists_schedule
  have he : CanExtend (block d) := fun ξ ρ f H hρ hH hOld hFree ↦
    Roitman.extend d f ρ ξ hρ H hH hOld hFree
  obtain ⟨f,hf⟩ := exists_stages (block d)
    (fun γ j ↦ ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩) he d s hs
  have ad {i j : OmegaOne} (hij : i < j) : (f j ∩ f i).Finite := by
    simpa only [past,ite_eq_left hij] using (hf j).ad i hij
  have inj : Injective f := by
    intro i j hEq
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((hf j).infinite (by simpa [hEq] using ad hlt)).elim
    · exact heq
    · exact ((hf j).infinite (by simpa [hEq] using ad hgt)).elim
  have mad : IsMADFamily (range f) := by
    refine ⟨infinite_range_of_injective inj, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (hf i).infinite
    · rintro _ ⟨i, rfl⟩ _ ⟨j,rfl⟩ hne
      rcases lt_or_gt_of_ne (fun hij ↦ hne (congrArg f hij)) with hlt | hgt
      · simpa only [AlmostDisjoint, inter_comm (f j) (f i)] using ad hlt
      · exact ad hgt
    · intro A hA hsub
      apply Subset.antisymm _ hsub
      intro y hy
      obtain ⟨i,hi⟩ := exists_capture d hd s hs hsur f hf y (hA.1 _ hy)
      by_contra hn
      exact hi (hA.2 _ hy _ (hsub (mem_range_self i)) (fun e ↦ hn (e ▸ mem_range_self i)))
  refine le_antisymm ((almostDisjointNumber_le_of_witness mad).trans (mk_range_le.trans ?_))
    aleph_one_le_almostDisjointNumber
  change #(Ordinal.omega 1 : Ordinal.{0}).ToType ≤ _
  rw [mk_toType, Ordinal.card_omega]

end TopologyByExample.OpenProblems.Solutions.TbeOp0020
