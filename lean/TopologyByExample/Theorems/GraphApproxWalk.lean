/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.GraphApproxCompression

/-!
# Compressing a walk to one edge

If the ordered colours of a walk have just one change, its endpoints become
adjacent after compression. In particular a walk can traverse uncoloured
regions and backtrack before the change.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public section

open TopologyByExample.OpenProblems.Solutions.IngramStar

namespace TopologyByExample.GraphApprox.Star.Colouring

variable {n : ℕ} {C : Type*} (d : Colouring n C) {a b : C} {u v : Vertex n}

/-- An equal-or-adjacent walk along which every change of colour is from a to b. -/
def Walk (u v : Vertex n) (a b : C) : Prop :=
  ∃ (f : ℕ → Vertex n) (N : ℕ), f 0 = u ∧ f N = v ∧
    (∀ k < N, Step (f k) (f (k + 1))) ∧
    ∀ k l, k < l → l ≤ N → ∀ c e, d.tag (f k) = some c → d.tag (f l) = some e →
      c ≠ e → c = a ∧ e = b

variable {d}

/-- Reversing the walk reverses each change. -/
theorem Walk.symm (h : d.Walk u v a b) : d.Walk v u b a := by
  obtain ⟨f, N, h₀, hN, hs, ho⟩ := h
  refine ⟨fun k ↦ f (N - k), N, by simpa using hN, by simpa using h₀, ?_, ?_⟩
  · intro k hk
    have he := (hs (N - (k + 1)) (by omega)).symm
    rwa [show N - (k + 1) + 1 = N - k by omega] at he
  · intro k l hkl hl c e hc he hne
    exact (ho (N - l) (N - k) (by omega) (by omega) _ _ he hc hne.symm).symm

private theorem Walk.changes (h : d.Walk u v a b) {i : Fin n} {k l : ℕ}
    (hk : level i u ≤ k) (hkl : k < l) (hl : l ≤ level i v) {c e : C}
    (hc : d.tag (ray i k) = some c) (he : d.tag (ray i l) = some e) (hne : c ≠ e) :
    c = a ∧ e = b := by
  obtain ⟨f, N, rfl, rfl, hs, ho⟩ := h
  obtain ⟨s, t, hst, ht, h₁, h₂⟩ := cross_pair hs hk hkl hl
  exact ho s t hst ht _ _ (h₁.symm ▸ hc) (h₂.symm ▸ he) hne

variable [DecidableEq C]

private theorem Walk.count_eq (h : d.Walk u v a b) (i : Fin n) {c e : C}
    (hu : d.tag (ray i (level i u)) = some c) (hv : d.tag (ray i (level i v)) = some e)
    (hle : level i u ≤ level i v) :
    d.count i (level i v) = d.count i (level i u) + if c = e then 0 else 1 :=
  d.count_interval (a := a) (b := b) i hle hu hv
    fun _ _ hs hst ht _ _ h₁ h₂ ↦ h.changes hs hst ht h₁ h₂

private theorem Walk.one_ray {i : Fin n} {k l : ℕ}
    (h : d.Walk (ray i k) (ray i l) a b)
    (ha : d.tag (ray i k) = some a) (hb : d.tag (ray i l) = some b) (hne : a ≠ b)
    (hle : k ≤ l) : Adj (d.compress (ray i k)) (d.compress (ray i l)) := by
  have he := h.count_eq i (c := a) (e := b) (by rwa [level_ray]) (by rwa [level_ray])
    (by rwa [level_ray, level_ray])
  rw [level_ray, level_ray, ite_eq_right hne] at he
  rw [compress_ray, compress_ray, he]
  exact adj_ray i _

private theorem Walk.across {i j : Fin n} {k l : ℕ}
    (h : d.Walk (some (i, k)) (some (j, l)) a b) (hij : i ≠ j)
    (ha : d.tag (some (i, k)) = some a) (hb : d.tag (some (j, l)) = some b)
    (hne : a ≠ b) : Adj (d.compress (some (i, k))) (d.compress (some (j, l))) := by
  have h₁ := h.count_eq j (c := d.root) (e := b)
    (by simpa [level, hij.symm, ray] using d.marked)
    (by simpa [level, ray] using hb) (by simp [level, hij.symm])
  have h₂ := h.symm.count_eq i (c := d.root) (e := a)
    (by simpa [level, hij, ray] using d.marked)
    (by simpa [level, ray] using ha) (by simp [level, hij])
  have hz (r : Fin n) : d.count r 0 = 0 := rfl
  simp only [level, hij, hij.symm, ↓reduceIte, hz, zero_add] at h₁ h₂
  rw [compress, compress, h₁, h₂]
  by_cases he : d.root = b
  · rw [ite_eq_left he, ite_eq_right (show d.root ≠ a by rwa [he, ne_comm])]
    exact rfl
  have hh : d.root = a := (h.changes (i := j) (k := 0) (l := l + 1)
    (by simp [level, hij.symm]) (Nat.succ_pos _) (by simp [level]) d.marked hb he).1
  rw [ite_eq_right he, ite_eq_left hh]
  exact rfl

/-- The endpoints of a walk with one change of colour compress to adjacent vertices. -/
theorem Walk.adjacent (h : d.Walk u v a b) (ha : d.tag u = some a)
    (hb : d.tag v = some b) (hne : a ≠ b) : Adj (d.compress u) (d.compress v) := by
  obtain _ | ⟨i, k⟩ := u <;> obtain _ | ⟨j, l⟩ := v
  · exact (hne (Option.some.inj (ha.symm.trans hb))).elim
  · exact Walk.one_ray (i := j) (k := 0) (l := l + 1) h ha hb hne (Nat.zero_le _)
  · exact adj_symm (Walk.one_ray (i := i) (k := 0) (l := k + 1) h.symm hb ha hne.symm
      (Nat.zero_le _))
  by_cases hij : i = j
  · subst j
    rcases le_total (k + 1) (l + 1) with hkl | hlk
    · exact Walk.one_ray (i := i) h ha hb hne hkl
    · exact adj_symm (Walk.one_ray (i := i) h.symm hb ha hne.symm hlk)
  exact h.across hij ha hb hne

end TopologyByExample.GraphApprox.Star.Colouring
