/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxRealization
public import TopologyByExample.Theorems.GraphApproxMarked

/-!
# The eight-edge marked four-od

The four arms have eight edges each and carry the alternating marks of
Ingram's wrapping word. On the finite graph obtained by joining the marked
vertices, every geometric triod cover has a member with variation at least
one third in a model coordinate.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

open Set Topology
open TopologyByExample.OpenProblems.Solutions.IngramStar
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree

namespace TopologyByExample.GraphApprox.Ingram

private theorem bounds (x : WordVertex) {b : ℕ} {t : ℝ}
    (h : ingramMark x = some (b, t)) : (0 ≤ t ∧ t ≤ 1) ∧ b < 4 := by
  obtain _ | ⟨i, k⟩ := x
  · change some (0, (1 : ℝ)) = some (b, t) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    norm_num
  rw [ingramMark] at h
  split at h
  · contradiction
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  constructor
  · have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    split
    · norm_num
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  unfold color at *
  split_ifs at * <;> omega

private theorem even (i : Fin 4) (k : Fin 8) :
    ingramMark (some (i, k)) = none ↔ k.val % 2 = 0 := by
  fin_cases k <;> simp [ingramMark, color]

/-- The eight-step word has alternating origin and branch marks. -/
theorem alternating : Alternating sourceAdj ingramMark where
  valid x _ _ h := (bounds x h).1
  incidence x y h := by
    obtain _ | ⟨i, k⟩ := x <;> obtain _ | ⟨j, l⟩ := y
    · exact False.elim h
    · change l.val = 0 at h
      exact Or.inr ⟨(even j l).mpr (by omega), by simp [ingramMark]⟩
    · change k.val = 0 at h
      exact Or.inl ⟨(even i k).mpr (by omega), by simp [ingramMark]⟩
    change i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) at h
    simp only [ne_eq, even]
    omega

/-- The four-od with each arm subdivided into eight edges. -/
abbrev Graph := Alternating.graph sourceAdj ingramMark

/-- The four model coordinates, interpolated linearly across the edges. -/
def coordinates : C(Graph.Space, Fin 4 → ℝ) where
  toFun x i := alternating.placement.height x i.val
  continuous_toFun := continuous_pi fun _ ↦ alternating.continuous_height _

private theorem zero_above (x : Graph.Space) (b : ℕ) (hb : 4 ≤ b) :
    alternating.placement.height x b = 0 := by
  have zero (v : WordVertex) : Alternating.radial (ingramMark v) b = 0 := by
    rcases h : ingramMark v with _ | ⟨i, t⟩
    · rfl
    have hi := (bounds v h).2
    rw [Alternating.radial, spoke, ite_eq_right (by omega)]
  change Alternating.model x b = 0
  cases x with
  | vtx v => exact zero v
  | edgePt e r =>
    change r.val * Alternating.radial (ingramMark e.val.2) b = 0
    rw [zero, mul_zero]

/-- Every open triod cover of the marked four-od has two points in a common
member whose model positions differ by at least one third in the supremum metric. -/
theorem obstruction {U : Vertex 3 → Set Graph.Space} (hU : StarCover U) :
    ∃ u, ∃ x ∈ U u, ∃ y ∈ U u, 1 / 3 ≤ dist (coordinates x) (coordinates y) := by
  obtain ⟨u, x, hx, y, hy, b, h⟩ := alternating.placement.ingram_obstruction hU
  have hb : b < 4 := by
    by_contra! hb
    rw [zero_above _ _ hb, zero_above _ _ hb] at h
    norm_num at h
  let i : Fin 4 := ⟨b, hb⟩
  refine ⟨u, x, hx, y, hy, le_trans ?_ (dist_le_pi_dist (coordinates x) (coordinates y) i)⟩
  rw [Real.dist_eq]
  exact h.trans (le_abs_self _)

end TopologyByExample.GraphApprox.Ingram
