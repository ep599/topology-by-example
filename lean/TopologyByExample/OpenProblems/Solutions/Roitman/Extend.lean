/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Solutions.Roitman.SplitBlocks
public import TopologyByExample.Spaces.OmegaOne

/-!
# The countable extension in the almost disjoint family construction

This is a finite-subfamily form of the successor construction in J. de J. Pelayo-Gómez,
*𝔡 = ω₁ implies 𝔞 = ω₁*, arXiv:2610.00639v1, §3. At a countable stage, finite
subfamilies of the old sets must continue to miss arbitrarily late blocks from each
relevant family, even after adding the new set. Simultaneously the new set must capture
the trace of a safe set on arbitrarily late blocks. We enumerate the old indices and
all reservation requirements. The finite sets chosen by `splitBlocks` realize both.

This file was written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov.
-/

open Set Filter

namespace TopologyByExample.OpenProblems.Solutions.Roitman

/-- A block starting at `j` for the function indexed by `α`. -/
@[expose] public def block (d : OmegaOne → ℕ → ℕ) (α : OmegaOne) (j : ℕ) : Finset ℕ :=
  Finset.Icc j (max j (d α j))

/-- Add a new infinite set almost disjoint from each preceding set, while capturing a
prescribed safe trace and preserving the finite-subfamily block avoidance conditions. -/
public theorem extend (d : OmegaOne → ℕ → ℕ) (f : OmegaOne → Set ℕ)
    (ρ ξ : OmegaOne) (hρ : ρ ≤ ξ) (H : Set ℕ)
    (hH : ∀ j, ∃ k ∈ block d ρ j, k ∈ H)
    (hOld : ∀ η < ρ, (H ∩ f η).Finite)
    (hFree : ∀ γ ≤ ξ, ∀ F : Finset OmegaOne, (∀ η ∈ F, γ ≤ η ∧ η < ξ) →
      ∀ b : ℕ, ∃ j ≥ b, ∀ η ∈ F, ∀ k ∈ block d γ j, k ∉ f η) :
    ∃ a : Set ℕ, a.Infinite ∧ (∀ η < ξ, (a ∩ f η).Finite) ∧
      (∀ γ ≤ ξ, ∀ F : Finset OmegaOne, (∀ η ∈ F, γ ≤ η ∧ η < ξ) →
        ∀ b : ℕ, ∃ j ≥ b, (∀ k ∈ block d γ j, k ∉ a) ∧
          (∀ η ∈ F, ∀ k ∈ block d γ j, k ∉ f η)) ∧
      (∀ b, ∃ j ≥ b, ∀ k ∈ block d ρ j, k ∈ H → k ∈ a) := by
  classical
  have : Countable (Iic ξ) := OmegaOne.countable_Iic ξ
  have : Nonempty (Iic ξ) := ⟨⟨ξ, Set.mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Iic ξ)
  let E (γ : OmegaOne) (n : ℕ) :=
    ((Finset.range n).image (fun t => (e t).val)).filter (fun η => γ ≤ η ∧ η < ξ)
  have hE (γ n) (η) (hη : η ∈ E γ n) : γ ≤ η ∧ η < ξ :=
    (Finset.mem_filter.mp hη).2
  have hEvent {γ η} (h : γ ≤ η ∧ η < ξ) : ∀ᶠ n in atTop, η ∈ E γ n := by
    obtain ⟨t, ht⟩ := he ⟨η, h.2.le⟩
    filter_upwards [eventually_gt_atTop t] with n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hn,
      congrArg Subtype.val ht⟩, h⟩
  choose pick hLate hAvoid using fun (γ : Iic ξ) (n b : ℕ) =>
    hFree γ γ.property (E γ n) (hE γ n) b
  let r : Iic ξ := ⟨ρ, hρ⟩
  let c (n b : ℕ) := pick r n (max n b)
  let P (n b : ℕ) := (block d ρ (c n b)).filter (· ∈ H)
  have hP (n b : ℕ) : ∃ j, (P n j).Nonempty ∧ ∀ k ∈ P n j, b ≤ k := by
    obtain ⟨k, hk, hkH⟩ := hH (c n b)
    refine ⟨b, ⟨k, Finset.mem_filter.mpr ⟨hk, hkH⟩⟩, fun t ht => ?_⟩
    exact (le_max_right n b).trans ((hLate r n _).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1)
  obtain ⟨u, hu⟩ := exists_surjective_nat (Iic ξ × ℕ × ℕ)
  let q (n b : ℕ) := pick (u n).1 (u n).2.1 (max (u n).2.2 b)
  let Q (n b : ℕ) := block d (u n).1 (q n b)
  have hQ (n b : ℕ) : ∃ j, (Q n j).Nonempty ∧ ∀ k ∈ Q n j, b ≤ k := by
    refine ⟨b, ⟨q n b, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩, fun k hk => ?_⟩
    exact (le_max_right _ _).trans ((hLate ..).trans (Finset.mem_Icc.mp hk).1)
  obtain ⟨j, hj, hi⟩ := splitBlocks P hP Q hQ
  let a : Set ℕ := {k | ∃ n, k ∈ P n (j n)}
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨k, hk⟩ := (hj (b+1)).1
    exact ⟨k, ⟨b+1, hk⟩, (hj (b+1)).2 k hk⟩
  · intro η hη
    rcases lt_or_ge η ρ with h | h
    · apply (hOld η h).subset
      rintro k ⟨⟨n, hn⟩, hkn⟩
      exact ⟨(Finset.mem_filter.mp hn).2, hkn⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (hEvent ⟨h, hη⟩)
      apply ((Finset.range N).biUnion (fun n => P n (j n))).finite_toSet.subset
      rintro k ⟨⟨n, hn⟩, hk⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨n, Finset.mem_range.mpr ?_, hn⟩
      by_contra! hle
      exact hAvoid r n _ η (hN n hle) k (Finset.mem_filter.mp hn).1 hk
  · intro γ hγ F hF b
    obtain ⟨N, hN⟩ := ((Filter.eventually_all_finset F).mpr
      (fun η hη => hEvent (hF η hη))).exists
    obtain ⟨n, hn⟩ := hu (⟨γ, hγ⟩, N, b)
    obtain ⟨i, _, _, hDisj⟩ := hi n
    have heq : (u n).1.val = γ := congrArg (fun z : Iic ξ × ℕ × ℕ => z.1.val) hn
    have heqN : (u n).2.1 = N := congrArg (fun z : Iic ξ × ℕ × ℕ => z.2.1) hn
    have heqb : (u n).2.2 = b := congrArg (fun z : Iic ξ × ℕ × ℕ => z.2.2) hn
    refine ⟨q n i, heqb ▸ (le_max_left _ _).trans (hLate (u n).1 (u n).2.1 _), ?_, ?_⟩
    · rintro k hk ⟨m, hm⟩
      exact Finset.disjoint_left.mp (hDisj m) hm (by simpa only [Q, heq] using hk)
    · intro η hη k hk
      exact hAvoid (u n).1 (u n).2.1 _ η (by simpa [heq, heqN] using hN η hη)
        k (heq ▸ hk)
  · intro b
    exact ⟨c b (j b), (le_max_left ..).trans (hLate r b _), fun k hk hkH =>
      ⟨b, Finset.mem_filter.mpr ⟨hk, hkH⟩⟩⟩

end TopologyByExample.OpenProblems.Solutions.Roitman
