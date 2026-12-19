/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxSubdivision
public import TopologyByExample.Theorems.GraphApproxProfile
public import TopologyByExample.Theorems.GraphApproxWalk

/-!
# Reading marked edges from a geometric cover

The hub thresholds ensure that every change along the walk read from an edge
goes from the origin to the prescribed branch. Compression therefore gives
an edge. We also show that the path meets every intervening member on a ray.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology unitInterval
open TopologyByExample.OpenProblems.Solutions.IngramStar
open TopologyByExample.OpenProblems.Solutions.IngramStar.WordThree

namespace TopologyByExample.GraphApprox

variable {n : ℕ} {Y X : Type*} [TopologicalSpace Y] {edge : X → X → Prop}
  {mark : X → Mark} {U : Vertex n → Set Y} {δ : ℝ} {P : Placement Y edge mark}

open TopologyByExample.GraphApprox.Star

private theorem hits_forward {f : ℕ → Vertex n} {N : ℕ} {i : Fin n} {v : Vertex n}
    (hs : ∀ t < N, Step (f t) (f (t + 1))) (hv : 0 < level i v)
    (ha : level i (f 0) ≤ level i v) (hb : level i v ≤ level i (f N)) :
    ∃ t ≤ N, f t = v := by
  rcases hb.eq_or_lt with he | h
  · exact ⟨N, le_rfl, (ray_level (he ▸ hv : 0 < level i (f N))).symm.trans
      ((congrArg (ray i) he.symm).trans (ray_level hv))⟩
  obtain ⟨t, ht, he⟩ := cross hs ha h
  exact ⟨t, ht.le, he.trans (ray_level hv)⟩

/-- A path between members on opposite sides of a noncentral index must meet that
member. Either endpoint is allowed to coincide with the given index. -/
public theorem StarCover.hits (h : StarCover U) (γ : C(I, Y)) {u v w : Vertex n}
    (hu : γ 0 ∈ U u) (hw : γ 1 ∈ U w) {i : Fin n} (hv : 0 < level i v)
    (ha : level i v ∈ uIcc (level i u) (level i w)) : ∃ t, γ t ∈ U v := by
  obtain ⟨f, t, N, rfl, rfl, _, _, _, hm, hs, _⟩ := h.subdivide γ hu hw
  rcases mem_uIcc.mp ha with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨k, hk, rfl⟩ := hits_forward hs hv hl hr
    exact ⟨t k, hm _ hk⟩
  have hs' (k : ℕ) (hk : k < N) : Step (f (N - k)) (f (N - (k + 1))) := by
    have hh := (hs (N - (k + 1)) (by omega)).symm
    rwa [show N - (k + 1) + 1 = N - k by omega] at hh
  obtain ⟨k, _, rfl⟩ := hits_forward (f := fun k ↦ f (N - k)) hs' hv
    (by simpa using hl) (by simpa using hr)
  exact ⟨t (N - k), hm _ (Nat.sub_le _ _)⟩

namespace Placement.Labels

variable (L : P.Labels U δ)

private theorem change_on_edge (hδ : 0 < δ) (hd : δ ≤ 1 / 3)
    {u v : Vertex n} {c e : Option ℕ} {x y : Y} {b : ℕ} {s t : ℝ}
    (hx : x ∈ U u) (hy : y ∈ U v) (hs : P.height x = spoke b s)
    (ht : P.height y = spoke b t) (hle : s ≤ t)
    (hc : L.tag u = some c) (he : L.tag v = some e) (hne : c ≠ e) :
    c = none ∧ e = some b := by
  have branch {z : Y} {w : Vertex n} {a : ℕ} {r : ℝ}
      (hz : z ∈ U w) (ha : L.tag w = some (some a)) (hr : P.height z = spoke b r) : a = b := by
    have h := L.high w a ha z hz
    by_contra hne
    rw [hr, spoke, ite_eq_right hne] at h
    split at h <;> linarith
  rcases c with _ | a <;> rcases e with _ | j
  · exact (hne rfl).elim
  · exact ⟨rfl, congrArg some (branch hy he ht)⟩
  · have heq := branch hx hc hs
    subst a
    have hu := L.high u b hc x hx
    have hv := L.low v he y hy b
    rw [hs, spoke, ite_eq_left rfl] at hu
    rw [ht, spoke, ite_eq_left rfl] at hv
    have huv : u ≠ v := by
      rintro rfl
      exact hne (Option.some.inj (hc.symm.trans he))
    split at hu <;> split at hv
    · exact (huv (by grind)).elim
    all_goals linarith
  exact (hne (congrArg some ((branch hx hc hs).trans (branch hy he ht).symm))).elim

/-- Read the ordered colours along the image of an oriented source edge. -/
public theorem walk (h : StarCover U) (hδ : 0 < δ) (hd : δ ≤ 1 / 3)
    {u v : Vertex n} {x y : X} {b : ℕ} {r : ℝ} (hu : P.point x ∈ U u)
    (hv : P.point y ∈ U v) (he : edge x y ∨ edge y x) (hx : mark x = none)
    (hy : mark y = some (b, r)) : L.toColouring.Walk u v none (some b) := by
  obtain ⟨γ, hγ⟩ := P.along x y b r he hx hy
  obtain ⟨f, t, N, hf, hf', _, _, ht, hm, hs, _⟩ := h.subdivide γ.toContinuousMap
    (by simpa using hu) (by simpa using hv)
  refine ⟨f, N, hf, hf', hs, fun k l hkl hl c e hc he hne ↦ ?_⟩
  exact L.change_on_edge hδ hd (hm k (hkl.le.trans hl)) (hm l hl) (hγ _) (hγ _)
    (mul_le_mul_of_nonneg_right (ht hkl.le : (t k).val ≤ (t l).val)
      (add_nonneg zero_le_one (P.valid _ _ _ hy).1)) hc he hne

/-- Compressing the indices at the ends of a source edge gives adjacent vertices. -/
public theorem adjacent (h : StarCover U) (hδ : 0 < δ) (hd : δ ≤ 1 / 3)
    {u v : Vertex n} {x y : X} (hu : P.point x ∈ U u)
    (hv : P.point y ∈ U v) (he : edge x y) :
    Adj (L.compress u) (L.compress v) := by
  have aux {u v : Vertex n} {x y : X} (hu : P.point x ∈ U u) (hv : P.point y ∈ U v)
      (he : edge x y ∨ edge y x) (hx : mark x = none) (hy : mark y ≠ none) :
      Adj (L.compress u) (L.compress v) := by
    rcases hy' : mark y with _ | ⟨b, t⟩
    · exact (hy hy').elim
    exact (L.walk h hδ hd hu hv he hx hy').adjacent (by simpa [hx] using L.occupied x u hu)
      (by simpa [hy'] using L.occupied y v hv) (by simp)
  rcases P.incidence x y he with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact aux hu hv (Or.inl he) hx hy
  exact adj_symm (aux hv hu (Or.inr he) hy hx)

end Placement.Labels

end TopologyByExample.GraphApprox
