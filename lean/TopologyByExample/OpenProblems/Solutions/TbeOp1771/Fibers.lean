/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.SelectionBasic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Selections on Menger families of measure spaces

Partition the rows into infinitely many sequences and apply Menger selection to the
parameters of large compact fiber sets. One term per row then covers almost every point
of every fiber.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples

/-- A selection from rows that increase to the entire parameter space. -/
theorem menger_array {B : Type*} [TopologicalSpace B] (hB : Menger B)
    (V : ℕ → ℕ → Set B) (ho : ∀ n m, IsOpen (V n m)) (hm : ∀ n, Monotone (V n))
    (hc : ∀ n x, ∃ m, x ∈ V n m) : ∃ g : ℕ → ℕ, ∀ x, ∃ n, x ∈ V n (g n) := by
  classical
  by_cases hu : ∃ n m, V n m = univ
  · obtain ⟨n, m, h⟩ := hu
    exact ⟨fun _ ↦ m, fun x ↦ ⟨n, h ▸ mem_univ x⟩⟩
  have hrow (n : ℕ) : IsOpenCover (range (V n)) := by
    refine ⟨⟨range_nonempty _, ?_, ?_⟩, ?_⟩
    · intro x
      obtain ⟨m, hx⟩ := hc n x
      exact ⟨_, mem_range_self m, hx⟩
    · rintro ⟨m, h⟩
      exact hu ⟨n, m, h⟩
    · rintro _ ⟨m, rfl⟩
      exact ho n m
  obtain ⟨F, hF, hcover⟩ := hB (fun n ↦ range (V n)) hrow
  let idx (n : ℕ) (s : Set B) := if h : s ∈ range (V n) then h.choose else 0
  refine ⟨fun n ↦ (F n).sup (idx n), fun x ↦ ?_⟩
  obtain ⟨s, hs, hx⟩ := hcover.covers x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hs
  have h := hF n hn
  have heq : V n (idx n s) = s := by
    dsimp only [idx]
    rw [dite_eq_left h]
    exact h.choose_spec
  exact ⟨n, hm n (Finset.le_sup (f := idx n) hn) (show x ∈ V n (idx n s) from heq.symm ▸ hx)⟩

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  [T2Space F] [MeasurableSpace F] [OpensMeasurableSpace F]
  (μ : Measure F) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]

/-- Menger parameters permit a row choice which is conull in every fiber. -/
theorem menger_fiber_selection (hB : Menger B) (U : ℕ → ℕ → Set (B × F))
    (ho : ∀ n m, IsOpen (U n m)) (hm : ∀ n, Monotone (U n))
    (h : ∀ n x, ∀ᵐ y ∂μ, ∃ m, (x, y) ∈ U n m) :
    ∃ g : ℕ → ℕ, ∀ x, ∀ᵐ y ∂μ, ∃ n, (x, y) ∈ U n (g n) := by
  classical
  let good (ε : ℝ≥0∞) (n m : ℕ) : Set B := {x | ∃ K : Set F, IsCompact K ∧ μ Kᶜ < ε ∧
    ∀ y ∈ K, (x, y) ∈ U n m}
  have hopen (ε n m) : IsOpen (good ε n m) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨K, hK, hμ, hsub⟩
    obtain ⟨V, W, hVo, _, hx, hW, hVW⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := x)) hK (ho n m)
        (by rintro ⟨a, b⟩ ⟨ha, hb⟩; obtain rfl : a = x := ha; exact hsub b hb)
    exact Filter.mem_of_superset (hVo.mem_nhds (hx (mem_singleton x)))
      (fun a ha ↦ ⟨K, hK, hμ, fun b hb ↦ hVW ⟨ha, hW hb⟩⟩)
  have hmono (ε n) : Monotone (good ε n) := fun i j hij x ⟨K, hK, hμ, hsub⟩ ↦
    ⟨K, hK, hμ, fun y hy ↦ hm n hij (hsub y hy)⟩
  have hall (ε : ℝ≥0∞) (he : ε ≠ 0) (n : ℕ) (x : B) : ∃ m, x ∈ good ε n m := by
    let S (m : ℕ) : Set F := (fun y ↦ (x, y)) ⁻¹' U n m
    have hS (m : ℕ) : IsOpen (S m) := (ho n m).preimage (continuous_const.prodMk continuous_id)
    have hc : ⋃ m, S m =ᵐ[μ] univ := by
      filter_upwards [h n x] with y hy
      exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr hy⟩
    obtain ⟨K, hKsub, hK, hμ⟩ := (isOpen_iUnion hS).measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top μ _) he
    have hdiff : (⋃ m, S m) \ K =ᵐ[μ] Kᶜ := by
      filter_upwards [hc] with y hy
      change (y ∈ (⋃ m, S m) ∧ y ∉ K) ↔ (y ∉ K)
      have hy' : y ∈ ⋃ m, S m := hy.mpr trivial
      simp [hy']
    obtain ⟨m, hmK⟩ := hK.elim_directed_cover S hS hKsub
      (Monotone.directed_le (fun _ _ hij ↦ preimage_mono (hm n hij)))
    exact ⟨m, K, hK, (measure_congr hdiff) ▸ hμ, fun _ hy ↦ hmK hy⟩
  obtain ⟨δ, hpos, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (show (∞ : ℝ≥0∞) ≠ 0 by simp) ℕ
  choose f hf using fun k ↦ menger_array hB (fun i ↦ good (δ k) (Nat.pair k i))
    (fun i ↦ hopen _ _) (fun i ↦ hmono _ _) (fun i ↦ hall _ (hpos k).ne' _)
  let g (n : ℕ) := f n.unpair.1 n.unpair.2
  refine ⟨g, fun x ↦ ?_⟩
  choose i hi using fun k ↦ hf k x
  choose K _ hμ hK using hi
  have hfin := (tsum_le_tsum (fun k ↦ (hμ k).le)).trans_lt hsum
  have he := ae_eventually_notMem (μ := μ) (s := fun k ↦ (K k)ᶜ) hfin.ne
  filter_upwards [he] with y hy
  obtain ⟨k, hk⟩ := hy.exists
  refine ⟨Nat.pair k (i k), ?_⟩
  simpa [g] using hK k y (not_not.mp hk)

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
