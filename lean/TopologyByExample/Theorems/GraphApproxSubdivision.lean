/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxStar
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Reading a walk from an open star cover

Subdivide a path so that each subinterval maps into a single member of a
cover. Record a weakly increasing list of sample times including both endpoints,
respecting prescribed choices of cover members at shared vertices.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology unitInterval
open TopologyByExample.OpenProblems.Solutions.IngramStar

namespace TopologyByExample.GraphApprox

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] {U : Vertex n → Set Y}

/-- An open cover indexed by the star. Distinct members can meet only along an edge. -/
public structure StarCover (U : Vertex n → Set Y) : Prop where
  /-- Every member is open. -/
  isOpen : ∀ u, IsOpen (U u)
  /-- Every point belongs to some member. -/
  covers : ∀ y, ∃ u, y ∈ U u
  /-- Intersecting members have equal or adjacent indices. -/
  step : ∀ u v, (U u ∩ U v).Nonempty → Star.Step u v

/-- A path gives a finite walk with prescribed endpoint indices. The sample at the
start of each step lies in both members, and each interval lies in its final member. -/
public theorem StarCover.subdivide (h : StarCover U) (γ : C(I, Y)) {u v : Vertex n}
    (hu : γ 0 ∈ U u) (hv : γ 1 ∈ U v) :
    ∃ (w : ℕ → Vertex n) (t : ℕ → I) (N : ℕ), w 0 = u ∧ w N = v ∧
      t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧ (∀ k ≤ N, γ (t k) ∈ U (w k)) ∧
      (∀ k < N, Star.Step (w k) (w (k + 1))) ∧
      ∀ k < N, MapsTo γ (Icc (t k) (t (k + 1))) (U (w (k + 1))) := by
  obtain ⟨t, ht, hm, ⟨m, he⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ γ ⁻¹' U i) (fun i ↦ (h.isOpen i).preimage γ.continuous)
      (fun s _ ↦ mem_iUnion.mpr (h.covers (γ s)))
  choose j hj using hs
  let w : ℕ → Vertex n
    | 0 => u
    | k + 1 => if k < m then j k else v
  have sub (k : ℕ) (hk : k < m + 1) :
      MapsTo γ (Icc (t k) (t (k + 1))) (U (w (k + 1))) := by
    intro s hs
    simp only [w]
    split
    · exact hj k hs
    have h1 : s = 1 := le_antisymm (hs.2.trans_eq (he _ (by omega)))
      ((he k (by omega)).symm.trans_le hs.1)
    exact h1.symm ▸ hv
  have hw (k : ℕ) (hk : k ≤ m + 1) : γ (t k) ∈ U (w k) := by
    cases k with
    | zero => rw [ht]; exact hu
    | succ k => exact sub k (by omega) (right_mem_Icc.mpr (hm (Nat.le_succ k)))
  refine ⟨w, t, m + 1, rfl, by simp [w], ht, he _ (by omega), hm, hw, ?_, sub⟩
  exact fun k hk ↦ h.step _ _ ⟨γ (t k), hw k hk.le,
    sub k hk (left_mem_Icc.mpr (hm (Nat.le_succ k)))⟩

end TopologyByExample.GraphApprox
