/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxSubdivision
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Fine star covers from maps to unions of rays

In nonnegative coordinates with at most one positive coordinate, take a small
central cube and overlapping intervals of twice its radius on each ray.
Pull back this cover along a continuous map.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology
open TopologyByExample.OpenProblems.Solutions.IngramStar

namespace TopologyByExample.GraphApprox

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A continuous map into the union of the nonnegative coordinate rays pulls back
arbitrarily fine star covers. -/
public theorem star_mesh (q : C(X, Fin n → ℝ))
    (hn : ∀ x i, 0 ≤ q x i) (hr : ∀ x i j, 0 < q x i → 0 < q x j → i = j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Vertex n → Set X, StarCover U ∧ ∀ u, ∀ x ∈ U u, ∀ y ∈ U u,
      dist (q x) (q y) < ε := by
  let r := ε / 2
  have hpos : 0 < r := half_pos hε
  let a (x : X) (i : Fin n) := q x i / r
  have hc (i : Fin n) : Continuous (fun x ↦ a x i) :=
    ((continuous_apply i).comp q.continuous).div_const r
  have ha (x : X) (i : Fin n) : 0 ≤ a x i := div_nonneg (hn x i) hpos.le
  have unique (x : X) (i j : Fin n) (hi : 0 < a x i) (hj : 0 < a x j) : i = j :=
    hr x i j (by simpa using (lt_div_iff₀ hpos).mp hi)
      (by simpa using (lt_div_iff₀ hpos).mp hj)
  let U : Vertex n → Set X
    | none => {x | ∀ i, a x i < 1}
    | some (i, k) => {x | k < a x i ∧ a x i < k + 2}
  have pos {x : X} {i : Fin n} {k : ℕ} (h : x ∈ U (some (i, k))) : 0 < a x i :=
    (Nat.cast_nonneg k).trans_lt h.1
  have central {x : X} {i : Fin n} {k : ℕ} (h : x ∈ U none) (h' : x ∈ U (some (i, k))) :
      k = 0 := by
    have : (k : ℝ) < 1 := h'.1.trans (h i)
    have : k < 1 := by exact_mod_cast this
    omega
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (_ | ⟨i, k⟩)
    · change IsOpen {x | ∀ i, a x i < 1}
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hc i) continuous_const
    exact (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)
  · intro x
    by_cases h : ∀ i, a x i < 1
    · exact ⟨none, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h₀ := Nat.floor_pos.mpr hi
    have h₁ := Nat.floor_le (ha x i)
    have h₂ := Nat.lt_floor_add_one (a x i)
    refine ⟨some (i, ⌊a x i⌋₊ - 1), ?_⟩
    change ((⌊a x i⌋₊ - 1 : ℕ) : ℝ) < a x i ∧ a x i < ((⌊a x i⌋₊ - 1 : ℕ) : ℝ) + 2
    rw [Nat.cast_sub h₀, Nat.cast_one]
    constructor <;> linarith
  · rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩) ⟨x, hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr (central hx hy)
    · exact Or.inr (central hy hx)
    have he := unique x i j (pos hx) (pos hy)
    subst j
    have hkl : k < l + 2 := by
      exact_mod_cast (show (k : ℝ) < (l : ℝ) + 2 from hx.1.trans hy.2)
    have hlk : l < k + 2 := by
      exact_mod_cast (show (l : ℝ) < (k : ℝ) + 2 from hy.1.trans hx.2)
    by_cases h : k = l
    · subst l
      exact Or.inl rfl
    exact Or.inr ⟨rfl, by omega⟩
  · intro u x hx y hy
    apply (dist_pi_lt_iff hε).mpr
    intro i
    have hb : |a x i - a y i| < 2 := by
      obtain _ | ⟨j, k⟩ := u
      · exact abs_lt.mpr ⟨by linarith [hx i, hy i, ha x i], by linarith [hx i, hy i, ha y i]⟩
      by_cases he : i = j
      · subst j
        exact abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hz (z : X) (h : z ∈ U (some (j, k))) : a z i = 0 :=
        le_antisymm (le_of_not_gt fun h' ↦ he (unique z i j h' (pos h))) (ha z i)
      rw [hz x hx, hz y hy, sub_zero, abs_zero]
      norm_num
    rw [Real.dist_eq]
    dsimp only [a] at hb
    rw [← sub_div, abs_div, abs_of_pos hpos] at hb
    exact ((div_lt_iff₀ hpos).mp hb).trans_eq (mul_div_cancel₀ ε two_ne_zero)

end TopologyByExample.GraphApprox
