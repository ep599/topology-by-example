/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.OrbitRestrictions
import all TopologyByExample.Theorems.OrbitRestrictions
import all TopologyByExample.Theorems.NetworkMultiplicity

/-!
# Bounding homeomorphism orbits by a global π-base

Take local π-bases at the points of a dense set. Recording one dense point
in the image of each basic set determines a homeomorphism up to topological
indistinguishability in a semiregular space. This works for noncommuting actions.

This file was written by OpenAI Codex (GPT-6) under the direction of Evgenii Pavlov.
-/

public section

open Set Topology TopologicalSpace
open Cardinal hiding univ

namespace TopologyByExample.OrbitRestrictions

variable {X : Type*} [TopologicalSpace X] [SemiregularSpace X] [CountablePiCharacter X]

private theorem dense_codes {D : Set X} (hd : Dense D) :
    ∃ c : (X ≃ₜ X) → D → ℕ → D, ∀ f g, c f = c g → ∀ x, Inseparable (f x) (g x) := by
  choose B hb using fun d : D ↦ PiBounds.local_family d.val
  have pick (f : X ≃ₜ X) (d : D) (n : ℕ) : ∃ a : D, a.val ∈ f '' B d n := by
    obtain ⟨ho, hn⟩ := (hb d).1 _ (mem_range_self n)
    obtain ⟨a, h, ha⟩ := hd.inter_open_nonempty _ (f.isOpenMap _ ho) (hn.image f)
    exact ⟨⟨a, ha⟩, h⟩
  choose c hc using pick
  have meet (f g : X ≃ₜ X) (he : c f = c g) (U : Set X) (hu : IsOpen U)
      (hn : U.Nonempty) : (f '' U ∩ g '' U).Nonempty := by
    obtain ⟨x, hx, hxD⟩ := hd.inter_open_nonempty _ hu hn
    let d : D := ⟨x, hxD⟩
    obtain ⟨_, ⟨n, rfl⟩, hs⟩ := (hb d).2 _ hu hx
    refine ⟨(c f d n).val, image_mono hs (hc f d n), ?_⟩
    rw [he]
    exact image_mono hs (hc g d n)
  refine ⟨c, fun f g he x ↦ inseparable_iff_forall_isOpen.mpr fun _ ho ↦ ?_⟩
  exact ⟨mem_of_intersections (meet f g he) ho, mem_of_intersections (meet g f he.symm) ho⟩

/-- A bound on the number of orbits and on the size of each indistinguishability
class lifts to the same bound on the whole space. -/
theorem card_bound_of_dense_codes (hd : Cardinals.density X ≤ 𝔠)
    (horb : #(Quotient (homeoOrbitSetoid X)) ≤ 2 ^ 𝔠)
    (hclass : ∀ x : X, #{y : X | Inseparable y x} ≤ 2 ^ 𝔠) :
    #X ≤ 2 ^ 𝔠 := by
  obtain ⟨D, hD, hc⟩ := Cardinals.exists_dense_mk_le_density X
  obtain ⟨c, hcode⟩ := dense_codes hD
  have hsize : #(D → ℕ → D) ≤ 2 ^ 𝔠 := by
    rw [← power_def]
    exact ((power_le_power_right (PiBounds.seq_size (hc.trans hd))).trans
      (power_le_power_left continuum_ne_zero (hc.trans hd))).trans_eq
        (power_self_eq aleph0_le_continuum)
  have hmul := mul_eq_self (aleph0_le_continuum.trans (cantor 𝔠).le)
  let q := Quotient.mk (homeoOrbitSetoid X)
  refine le_trans (b := #(Quotient (homeoOrbitSetoid X)) * 2 ^ 𝔠) ?_
    ((mul_le_mul' horb le_rfl).trans_eq hmul)
  apply mk_le_mk_mul_of_mk_preimage_le q
  intro a
  choose f hf using fun y : (q ⁻¹' {a}) ↦ Quotient.exact
    ((Quotient.out_eq a).trans (show q y.val = a from y.property).symm)
  refine le_trans (b := #(D → ℕ → D) * 2 ^ 𝔠) ?_
    ((mul_le_mul' hsize le_rfl).trans_eq hmul)
  apply mk_le_mk_mul_of_mk_preimage_le (c ∘ f)
  intro u
  rcases ((c ∘ f) ⁻¹' {u}).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, mk_eq_zero]
    exact zero_le
  have hs : (c ∘ f) ⁻¹' {u} ⊆ Subtype.val ⁻¹' {z : X | Inseparable z y.val} := by
    intro z hz
    have heq := (show c (f z) = u from hz).trans (show c (f y) = u from hy).symm
    change Inseparable z.val y.val
    simpa only [hf] using hcode _ _ heq a.out
  exact (mk_le_mk_of_subset hs).trans
    ((mk_preimage_of_injective _ _ Subtype.val_injective).trans (hclass y.val))

/-- Torsion forces finite indistinguishability classes. -/
theorem torsion_pi [TorsionHomeomorphismGroup X] [FinitelyManyOrbitsSpace X]
    (hd : Cardinals.density X ≤ 𝔠) : #X ≤ 2 ^ 𝔠 := by
  have := FinitelyManyOrbitsSpace.out (X := X)
  have hle := aleph0_le_continuum.trans (cantor 𝔠).le
  exact card_bound_of_dense_codes hd (mk_le_aleph0.trans hle) fun x ↦
    (le_aleph0_iff_set_countable.mpr (NetworkMultiplicity.torsion x)).trans hle

end TopologyByExample.OrbitRestrictions
