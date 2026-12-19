/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.Consolidated.GeneralLayer028

/-!
# Walks in the subdivided star

A walk reaching a positive level on a ray from below crosses each intervening
vertex in order. We allow a walk to pause at a vertex.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public section

open TopologyByExample.OpenProblems.Solutions.IngramStar

namespace TopologyByExample.GraphApprox.Star

variable {n : ℕ} {u v w : Vertex n}

/-- A step may either traverse an edge or stay put. -/
def Step (u v : Vertex n) : Prop := u = v ∨ Adj u v

/-- Adjacency in the subdivided star is symmetric. -/
theorem adj_symm (h : Adj u v) : Adj v u := by
  cases u with
  | none => cases v <;> exact h
  | some u =>
    obtain ⟨i, k⟩ := u
    cases v with
    | none => exact h
    | some v =>
      obtain ⟨j, l⟩ := v
      exact ⟨h.1.symm, h.2.symm⟩

/-- Reverse one step of a walk. -/
theorem Step.symm (h : Step u v) : Step v u := h.imp Eq.symm adj_symm

/-- Level zero on every ray is the common hub. -/
def ray (i : Fin n) : ℕ → Vertex n
  | 0 => none
  | k + 1 => some (i, k)

/-- The level on one ray, set to zero on the other rays. -/
def level (i : Fin n) : Vertex n → ℕ
  | none => 0
  | some (j, k) => if i = j then k + 1 else 0

/-- The coordinate on its own ray. -/
@[simp] theorem level_ray (i : Fin n) (k : ℕ) : level i (ray i k) = k := by
  cases k <;> simp [ray, level]

/-- A positive coordinate determines a vertex. -/
theorem ray_level {i : Fin n} (h : 0 < level i v) : ray i (level i v) = v := by
  obtain _ | ⟨j, k⟩ := v
  · exact (lt_irrefl 0 h).elim
  by_cases hi : i = j
  · simp [hi, level, ray]
  simp [level, hi] at h

/-- Consecutive levels on a ray are adjacent. -/
theorem adj_ray (i : Fin n) (k : ℕ) : Adj (ray i k) (ray i (k + 1)) := by
  cases k
  · exact rfl
  · exact ⟨rfl, Or.inl rfl⟩

private theorem cut {i : Fin n} {k : ℕ} (h : Step u v)
    (hu : level i u ≤ k) (hv : k < level i v) : u = ray i k := by
  rcases h with rfl | h
  · omega
  obtain _ | ⟨j, m⟩ := v
  · simp [level] at hv
  have hij : i = j := by
    by_contra hn
    simp [level, hn] at hv
  subst j
  simp only [level, ↓reduceIte] at hv
  obtain _ | ⟨j, l⟩ := u
  · change m = 0 at h
    rw [show k = 0 by omega]
    rfl
  obtain ⟨rfl, hh⟩ := h
  simp only [level, ↓reduceIte] at hu
  rw [show k = l + 1 by omega]
  rfl

/-- Reach the lower endpoint of the cut on the way to a higher level. -/
theorem cross {f : ℕ → Vertex n} {N k : ℕ} {i : Fin n}
    (hs : ∀ t < N, Step (f t) (f (t + 1)))
    (ha : level i (f 0) ≤ k) (hb : k < level i (f N)) :
    ∃ t < N, f t = ray i k := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : k < level i (f N)
    · obtain ⟨t, ht, he⟩ := ih (fun t ht ↦ hs t (by omega)) h
      exact ⟨t, by omega, he⟩
    exact ⟨N, Nat.lt_succ_self _, cut (hs N (Nat.lt_succ_self _)) (le_of_not_gt h) hb⟩

/-- A walk climbing past two levels visits them in the indicated order. -/
theorem cross_pair {f : ℕ → Vertex n} {N a b : ℕ} {i : Fin n}
    (hs : ∀ t < N, Step (f t) (f (t + 1)))
    (ha : level i (f 0) ≤ a) (hab : a < b) (hb : b ≤ level i (f N)) :
    ∃ k l, k < l ∧ l ≤ N ∧ f k = ray i a ∧ f l = ray i b := by
  obtain ⟨l, hl, he⟩ : ∃ l ≤ N, f l = ray i b := by
    rcases hb.eq_or_lt with he | h
    · exact ⟨N, le_rfl, he.symm ▸ (ray_level (by omega : 0 < level i (f N))).symm⟩
    obtain ⟨l, hl, he⟩ := cross hs (ha.trans hab.le) h
    exact ⟨l, hl.le, he⟩
  obtain ⟨k, hk, hk'⟩ := cross (N := l) (fun t ht ↦ hs t (by omega)) ha
    (by rw [he, level_ray]; exact hab)
  exact ⟨k, l, hk, hl, hk', he⟩

/-- The two distinct neighbours of a noncentral vertex lie on opposite sides in its
ray coordinate. -/
theorem straight (h : v ≠ none) (hu : Adj v u) (hw : Adj v w) (hne : u ≠ w) :
    ∃ i : Fin n, 0 < level i v ∧
      ((level i u < level i v ∧ level i v < level i w) ∨
       (level i w < level i v ∧ level i v < level i u)) := by
  obtain _ | ⟨i, k⟩ := v
  · exact (h rfl).elim
  refine ⟨i, by simp [level], ?_⟩
  obtain _ | ⟨j, l⟩ := u <;> obtain _ | ⟨m, r⟩ := w
  · exact (hne rfl).elim
  · obtain ⟨rfl, hw⟩ := hw
    change k = 0 at hu
    simp [level]
    omega
  · obtain ⟨rfl, hu⟩ := hu
    change k = 0 at hw
    simp [level]
    omega
  obtain ⟨rfl, hu⟩ := hu
  obtain ⟨rfl, hw⟩ := hw
  have hl : l ≠ r := fun h ↦ hne (by rw [h])
  simp [level]
  omega

end TopologyByExample.GraphApprox.Star
