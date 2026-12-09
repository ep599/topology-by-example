/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.SetTheoreticFlagship

/-!
# Transfinite recursion for Roitman's problem

Following Pelayo Gómez, arXiv:2610.00639, schedule pairs of parameters along the countable
ordinals. At each stage every finite family of earlier sets from a given tail still misses
arbitrarily late blocks for that tail. Looking at the largest index of the finite family
recovers the invariant at limit stages without choosing a tower of reservations.

This file was written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public section

open Set Function
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.Roitman

variable (I : OmegaOne → ℕ → Finset ℕ)

/-- A block avoids all sets indexed by a given finite subset. -/
def Avoid (f : OmegaOne → Set ℕ) (F : Finset OmegaOne) (γ : OmegaOne) (j : ℕ) : Prop :=
  ∀ η ∈ F, ∀ k ∈ I γ j, k ∉ f η

/-- Initially available blocks for every finite portion of every tail. -/
def Free (ξ : OmegaOne) (f : OmegaOne → Set ℕ) : Prop :=
  ∀ γ ≤ ξ, ∀ F : Finset OmegaOne, (∀ η ∈ F, γ ≤ η ∧ η < ξ) →
    ∀ b : ℕ, ∃ j ≥ b, Avoid I f F γ j

/-- The new set leaves blocks available on each tail. -/
def Keeps (ξ : OmegaOne) (f : OmegaOne → Set ℕ) (a : Set ℕ) : Prop :=
  ∀ γ ≤ ξ, ∀ F : Finset OmegaOne, (∀ η ∈ F, γ ≤ η ∧ η < ξ) →
    ∀ b : ℕ, ∃ j ≥ b, (∀ k ∈ I γ j, k ∉ a) ∧ Avoid I f F γ j

/-- A fixed enumeration of predecessors, used for recording finite intersections. -/
noncomputable def code (α : OmegaOne) : Iio α ↪ ℕ := by
  have : Countable (Iio α) := (OmegaOne.countable_Iio α).to_subtype
  let h := Countable.exists_injective_nat (Iio α)
  exact ⟨h.choose, h.choose_spec⟩

/-- Remove the unbounded part of each member before α according to its individual cutoff. -/
def safe (f : OmegaOne → Set ℕ) (α : OmegaOne) (g : ℕ → ℕ) : Set ℕ :=
  {k | ∀ η : Iio α, k ∈ f η.val → k ≤ g (code α η)}

private theorem safe_finite (f : OmegaOne → Set ℕ) (α : OmegaOne) (g : ℕ → ℕ)
    (η : OmegaOne) (hη : η < α) : (safe f α g ∩ f η).Finite := by
  exact (finite_Iic (g (code α ⟨η, hη⟩))).subset fun _ hk ↦ hk.1 ⟨η, hη⟩ hk.2

/-- Only the portion below ξ enters the recursion. -/
noncomputable def past (ξ : OmegaOne) (f : OmegaOne → Set ℕ) (η : OmegaOne) : Set ℕ :=
  if η < ξ then f η else ∅

theorem free_of_keeps (ξ : OmegaOne) (f : OmegaOne → Set ℕ)
    (h : ∀ η < ξ, Keeps I η (past η f) (f η)) : Free I ξ (past ξ f) := by
  classical
  intro γ hγ F hF b
  by_cases hn : F.Nonempty
  · let η := F.max' hn
    have hm : η ∈ F := F.max'_mem hn
    have he (δ) (hδ : δ ∈ F.erase η) := F.lt_max'_of_mem_erase_max' hn hδ
    obtain ⟨j,hj,ha,hb⟩ := h η (hF _ hm).2 γ (hF _ hm).1 (F.erase η)
      (fun δ hδ ↦ ⟨(hF _ (Finset.mem_of_mem_erase hδ)).1, he δ hδ⟩) b
    refine ⟨j, hj, ?_⟩
    intro δ hδ k hk
    simp only [past, ite_eq_left (hF _ hδ).2]
    by_cases e : δ = η
    · exact e ▸ ha k hk
    · have hδ' := Finset.mem_erase.mpr ⟨e,hδ⟩
      have hlt : δ < η := he δ hδ'
      simpa only [past, ite_eq_left hlt] using hb δ hδ' k hk
  · exact ⟨b, le_rfl, fun η hη ↦ (hn ⟨η, hη⟩).elim⟩

/-- At the stage for (α,β), arbitrarily late blocks capture every allowed point. -/
def Captures (α : OmegaOne) (H a : Set ℕ) : Prop :=
  ∀ b : ℕ, ∃ j ≥ b, ∀ k ∈ I α j, k ∈ H → k ∈ a

/-- Specifications of one successful stage. -/
structure Good (d : OmegaOne → ℕ → ℕ) (s : OmegaOne → OmegaOne × OmegaOne)
    (ξ : OmegaOne) (f : OmegaOne → Set ℕ) (a : Set ℕ) : Prop where
  infinite : a.Infinite
  ad : ∀ η < ξ, (a ∩ f η).Finite
  keeps : Keeps I ξ f a
  captures : (∀ j, ∃ k ∈ I (s ξ).1 j, k ∈ safe f (s ξ).1 (d (s ξ).2)) →
    Captures I (s ξ).1 (safe f (s ξ).1 (d (s ξ).2)) a

/-- The countable combinatorial assertion needed at a stage. -/
def CanExtend : Prop :=
  ∀ (ξ ρ : OmegaOne) (f : OmegaOne → Set ℕ) (H : Set ℕ), ρ ≤ ξ →
    (∀ j, ∃ k ∈ I ρ j, k ∈ H) → (∀ η < ρ, (H ∩ f η).Finite) → Free I ξ f →
    ∃ a : Set ℕ, a.Infinite ∧ (∀ η < ξ, (a ∩ f η).Finite) ∧ Keeps I ξ f a ∧ Captures I ρ H a

theorem exists_stages (hne : ∀ γ j, (I γ j).Nonempty) (he : CanExtend I)
    (d : OmegaOne → ℕ → ℕ) (s : OmegaOne → OmegaOne × OmegaOne) (hs : ∀ ξ, (s ξ).1 ≤ ξ) :
    ∃ f : OmegaOne → Set ℕ, ∀ ξ, Good I d s ξ (past ξ f) (f ξ) := by
  classical
  have step (ξ : OmegaOne) (f : OmegaOne → Set ℕ) (hf : Free I ξ f) :
      ∃ a, Good I d s ξ f a := by
    let H := safe f (s ξ).1 (d (s ξ).2)
    by_cases hh : ∀ j, ∃ k ∈ I (s ξ).1 j, k ∈ H
    · obtain ⟨a,hi,had,hk,hc⟩ := he ξ (s ξ).1 f H (hs ξ) hh
        (safe_finite f (s ξ).1 (d (s ξ).2)) hf
      exact ⟨a,hi,had,hk,fun _ ↦ hc⟩
    · obtain ⟨a,hi,had,hk,_⟩ := he ξ ⊥ f univ bot_le
        (fun j ↦ (hne ⊥ j).imp fun k hk ↦ ⟨hk, mem_univ k⟩)
        (fun η hη ↦ (not_lt_bot hη).elim) hf
      exact ⟨a,hi,had,hk,fun h ↦ (hh h).elim⟩
  let pick (ξ : OmegaOne) (f : OmegaOne → Set ℕ) : Set ℕ :=
    if hf : Free I ξ f then (step ξ f hf).choose else ∅
  let f : OmegaOne → Set ℕ := wellFounded_lt.fix fun ξ prev ↦
    pick ξ fun η ↦ if h : η < ξ then prev η h else ∅
  have eqn (ξ) : f ξ = pick ξ (past ξ f) := wellFounded_lt.fix_eq _ _
  refine ⟨f, fun ξ ↦ ?_⟩
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have hf := free_of_keeps I ξ f fun η hη ↦ (ih η hη).keeps
    rw [eqn ξ, show pick ξ (past ξ f) = _ from dite_eq_left hf]
    exact (step ξ (past ξ f) hf).choose_spec

end TopologyByExample.OpenProblems.Solutions.Roitman
