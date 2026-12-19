/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxMarked
import TopologyByExample.Theorems.Consolidated.GeneralLayer023

/-!
# Recovering marks in an eight-edge expansion

The radial estimate on the compressed cover forces turns at collisions of
unequal legs. The parity theorem then recovers the original mark at every
collision of old vertices in the expansion.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology
open TopologyByExample.OpenProblems.Solutions.IngramStar
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree

namespace TopologyByExample.GraphApprox

variable {Y X : Type*} [TopologicalSpace Y] {edge : X → X → Prop}
  {mark : X → Mark} {U : Vertex 3 → Set Y} {δ : ℝ}

private theorem collision_turn (P : Placement Y edge mark)
    (F : CombinatorialCover 3 edge mark δ)
    {x y z v : X} {b : ℕ} {s t : ℝ} (hedge : edge x y) (hedge' : edge y z)
    (hy : mark y = some (b, s)) (hv : mark v = some (b, t))
    (hlt : s < t) (hd : δ ≤ t - s) (he : F.vertex v = F.vertex y) :
    F.vertex y = none ∨ F.vertex x = F.vertex z := by
  by_contra! hn
  have hx := ((P.incidence _ _ hedge).resolve_right (by simp [hy])).1
  have hz := ((P.incidence _ _ hedge').resolve_left (by simp [hy])).1
  have hvy : v ≠ y := by
    rintro rfl
    exact hlt.ne (Prod.mk.inj (Option.some.inj (hy.symm.trans hv))).2
  exact not_lt_of_ge hd (F.radial x y z v hedge hedge' (fun h ↦ hn.2 (congrArg _ h))
    (fun h ↦ by rw [h, hx] at hv; contradiction) hvy
    (fun h ↦ by rw [h, hz] at hv; contradiction) hn.2 he hn.1 _ _ _
    (P.valid _ _ _ hy).1 hlt (P.valid _ _ _ hv).2 hy hv)

/-- In a connected eight-edge expansion, a geometric triod cover of sufficiently
small oscillation gives a combinatorial cover preserving the original marks on
colliding old vertices. An old edge on leg i carries radius 1 − i/3 at each
internal even position. -/
public theorem Placement.expansion (P : Placement Y edge mark)
    (hU : StarCover U) (hδ : 0 < δ) (hd : δ ≤ 1 / 3) (hs : P.Small U δ)
    {A E : Type*} (lo hi : E → A) (original : A → Option (Fin 4))
    (leg : E → Fin 4) (hlo : ∀ e, original (lo e) = none)
    (hhi : ∀ e, original (hi e) = some (leg e))
    (connected : ∀ x y, Relation.ReflTransGen
      (fun a b ↦ ∃ e, (lo e = a ∧ hi e = b) ∨ (lo e = b ∧ hi e = a)) x y)
    (old : A → X) (word : E → ℕ → X)
    (hstart : ∀ e, word e 0 = old (lo e)) (hend : ∀ e, word e 8 = old (hi e))
    (hedge : ∀ e k, k < 8 → edge (word e k) (word e (k + 1)))
    (hc : ∀ e p, p ≤ 8 → ((mark (word e p)).map Prod.fst).getD 4 = color p)
    (hr : ∀ e p, p ∈ [2, 4, 6] →
      mark (word e p) = some (color p, 1 - ((leg e).val : ℝ) / 3)) :
    ∃ F : CombinatorialCover 3 edge mark δ, ∀ x y,
      F.vertex (old x) = F.vertex (old y) → original x = original y := by
  obtain ⟨F⟩ := P.combinatorial_cover hU hδ hd hs
  refine ⟨F, fun x y ↦ ExpansionParity.old_mark_equality lo hi original leg hlo hhi connected
    (fun a ↦ F.vertex (old a)) (fun e k ↦ F.vertex (word e k))
    (fun e ↦ congrArg _ (hstart e)) (fun e ↦ congrArg _ (hend e))
    (fun e k hk ↦ F.adjacent _ _ (hedge e k hk)) ?_ ?_⟩
  · intro e d p q hp hq h
    exact (hc e p hp).symm.trans ((congrArg (fun a : Option ℕ ↦ a.getD 4)
      (F.color_eq _ _ h)).trans (hc d q hq))
  intro e d p hp hlt h
  have hk : p = 2 ∨ p = 4 ∨ p = 6 := by simpa using hp
  have h₁ : edge (word d (p - 1)) (word d p) := by
    have := hedge d (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega] at this
  have hl : ((leg e).val : ℝ) + 1 ≤ (leg d).val := by
    exact_mod_cast (show (leg e).val + 1 ≤ (leg d).val from hlt)
  exact collision_turn P F h₁ (hedge d p (by omega)) (hr d p hp) (hr e p hp)
    (by linarith) (by linarith) h

end TopologyByExample.GraphApprox
