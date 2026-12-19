/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxStar

/-!
# Compression of partially coloured stars

Starting at the hub, count changes between consecutive colours on each ray,
skipping uncoloured vertices. The count is the new level. Vertices identified
by compression cannot have different colours.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public section

open TopologyByExample.OpenProblems.Solutions.IngramStar

namespace TopologyByExample.GraphApprox.Star

/-- A partial colouring with a specified colour at the hub. -/
structure Colouring (n : ℕ) (C : Type*) where
  /-- The original colour, absent at uncoloured vertices. -/
  tag : Vertex n → Option C
  /-- The hub colour. -/
  root : C
  /-- The hub is coloured. -/
  marked : tag none = some root

namespace Colouring

variable {n : ℕ} {C : Type*} (d : Colouring n C) {u v : Vertex n}

/-- Most recent colour at or before the specified level of a ray. -/
def latest (i : Fin n) : ℕ → C
  | 0 => d.root
  | k + 1 => (d.tag (ray i (k + 1))).getD (latest i k)

/-- A coloured vertex carries its own inherited colour. -/
theorem latest_of_tag {i : Fin n} {k : ℕ} {a : C} (h : d.tag (ray i k) = some a) :
    d.latest i k = a := by
  cases k with
  | zero => exact Option.some.inj (d.marked.symm.trans h)
  | succ k => rw [latest, h]; rfl

variable [DecidableEq C]

/-- Number of changes of colour in the initial segment of a ray. -/
def count (i : Fin n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if d.latest i k = d.latest i (k + 1) then count i k else count i k + 1

/-- The compressed level is nondecreasing along a ray. -/
theorem monotone_count (i : Fin n) : Monotone (d.count i) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [count]
  split <;> omega

private theorem latest_of_count_le (i : Fin n) {k l : ℕ} (h : k ≤ l)
    (he : d.count i k = d.count i l) : d.latest i k = d.latest i l := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have hc := d.monotone_count i h
    rw [count] at he
    split at he
    · exact (ih he).trans ‹_›
    · omega

private theorem latest_of_count (i : Fin n) {k l : ℕ} (he : d.count i k = d.count i l) :
    d.latest i k = d.latest i l := by
  rcases le_total k l with h | h
  · exact d.latest_of_count_le i h he
  · exact (d.latest_of_count_le i h he.symm).symm

/-- Compress every run of a colour on a ray to a single vertex. -/
def compress : Vertex n → Vertex n
  | none => none
  | some (i, k) => ray i (d.count i (k + 1))

/-- Compression on a specified ray. -/
theorem compress_ray (i : Fin n) (k : ℕ) :
    d.compress (ray i k) = ray i (d.count i k) := by
  cases k <;> rfl

/-- Each ray coordinate is transformed by its own count function. -/
theorem level_compress (i : Fin n) (v : Vertex n) :
    level i (d.compress v) = d.count i (level i v) := by
  obtain _ | ⟨j, k⟩ := v
  · rfl
  by_cases he : i = j
  · subst j
    rw [compress, level_ray, level, ite_eq_left rfl]
  rw [compress, level, ite_eq_right he, count]
  cases d.count j (k + 1) <;> simp [ray, level, he]

/-- A strict coordinate comparison after compression reflects to the original vertices. -/
theorem level_lt {i : Fin n} (h : level i (d.compress u) < level i (d.compress v)) :
    level i u < level i v := by
  rw [level_compress, level_compress] at h
  exact lt_of_not_ge fun h' ↦ not_lt_of_ge (d.monotone_count i h') h

private theorem tag_of_central {a : C} (h : d.tag v = some a) (he : d.compress v = none) :
    a = d.root := by
  obtain _ | ⟨i, k⟩ := v
  · exact Option.some.inj (h.symm.trans d.marked)
  have hd := d.level_compress i (some (i, k))
  rw [he, level, level, ite_eq_left rfl] at hd
  exact (d.latest_of_tag (i := i) (k := k + 1) h).symm.trans
    (d.latest_of_count i (l := 0) hd.symm)

/-- Compression never identifies two differently coloured vertices. -/
theorem colour_eq {a b : C} (hu : d.tag u = some a) (hv : d.tag v = some b)
    (he : d.compress u = d.compress v) : a = b := by
  by_cases hc : d.compress u = none
  · exact (d.tag_of_central hu hc).trans (d.tag_of_central hv (he.symm.trans hc)).symm
  obtain _ | ⟨i, k⟩ := u
  · exact (hc rfl).elim
  obtain _ | ⟨j, l⟩ := v
  · exact (hc he).elim
  have h := congrArg (level i) he
  rw [level_compress, level_compress, level, ite_eq_left rfl, level] at h
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at h
    exact (d.latest_of_tag (i := i) (k := k + 1) hu).symm.trans
      ((d.latest_of_count i h).trans (d.latest_of_tag (i := i) (k := l + 1) hv))
  rw [ite_eq_right hij] at h
  exact (hc (by rw [compress, h]; rfl)).elim

/-- If every change of colour in an interval is from one fixed colour to another,
then the endpoint colours determine the change in the compressed coordinate. -/
theorem count_interval (i : Fin n) {a b c e : C} {l r : ℕ} (hlr : l ≤ r)
    (hl : d.tag (ray i l) = some c) (hr : d.tag (ray i r) = some e)
    (ho : ∀ s t, l ≤ s → s < t → t ≤ r → ∀ u v, d.tag (ray i s) = some u →
      d.tag (ray i t) = some v → u ≠ v → u = a ∧ v = b) :
    d.count i r = d.count i l + if c = e then 0 else 1 := by
  have aux (k : ℕ) (hk : l ≤ k) (hkr : k ≤ r) :
      (∃ j, l ≤ j ∧ j ≤ k ∧ d.tag (ray i j) = some (d.latest i k)) ∧
      d.count i k = d.count i l + if c = d.latest i k then 0 else 1 := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [d.latest_of_tag hl, ite_eq_left rfl]
      exact ⟨⟨l, le_rfl, le_rfl, hl⟩, rfl⟩
    | succ k hk ih =>
      obtain ⟨⟨j, hj, hjk, he⟩, hd⟩ := ih (by omega)
      rw [count]
      by_cases h : d.latest i k = d.latest i (k + 1)
      · rw [ite_eq_left h, ← h]
        exact ⟨⟨j, hj, by omega, he⟩, hd⟩
      have ht : d.tag (ray i (k + 1)) = some (d.latest i (k + 1)) := by
        rw [latest]
        cases hh : d.tag (ray i (k + 1)) with
        | none => exact (h (by rw [latest, hh]; rfl)).elim
        | some => rfl
      obtain ⟨-, hb⟩ := ho j _ hj (by omega) hkr _ _ he ht h
      have hc : c = d.latest i k := by
        by_contra hn
        rcases hj.eq_or_lt with hh | hh
        · subst j
          exact hn (Option.some.inj (hl.symm.trans he))
        have h' := (ho l j le_rfl hh (by omega) _ _ hl he hn).2
        exact h (h'.trans hb.symm)
      refine ⟨⟨_, by omega, le_rfl, ht⟩, ?_⟩
      rw [ite_eq_right h, hd, ite_eq_left hc,
        ite_eq_right (show c ≠ d.latest i (k + 1) by rwa [hc])]
  simpa only [d.latest_of_tag hr] using (aux r hlr le_rfl).2

end Colouring

end TopologyByExample.GraphApprox.Star
