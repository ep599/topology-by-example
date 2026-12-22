/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Cardinals.Basic
public import TopologyByExample.Theorems.PiBases
public import TopologyByExample.Theorems.PrivateExtension

/-!
# Size and local π-bases of a private extension

Every dense set must contain the isolated leaves. Conversely adding two leaves per
point preserves any infinite cardinal bound. One leaf suffices for a local π-base
at its original point.

This file was written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
-/

public section

open Set Cardinal

namespace TopologyByExample.PrivateExtension

universe u
variable {X : Type u}

/-- Adding two private leaves preserves every infinite cardinal bound. -/
theorem cardinality_le_iff {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) :
    #(PrivateExtension X) ≤ κ ↔ #X ≤ κ := by
  constructor
  · exact fun h ↦ (mk_le_of_injective (f := base) fun _ _ ↦ base.inj).trans h
  intro h
  let f : X ⊕ X ⊕ X → PrivateExtension X :=
    Sum.elim base (Sum.elim (fun x ↦ leaf x false) fun x ↦ leaf x true)
  have hf : Function.Surjective f := by
    intro z
    cases z with
    | base x => exact ⟨Sum.inl x, rfl⟩
    | leaf x i =>
      cases i with
      | false => exact ⟨Sum.inr (Sum.inl x), rfl⟩
      | true => exact ⟨Sum.inr (Sum.inr x), rfl⟩
  apply (mk_le_of_surjective hf).trans
  simp only [mk_sum, lift_id]
  exact (add_le_add h ((add_le_add h h).trans_eq (add_eq_self hk))).trans_eq (add_eq_self hk)

/-- A power-set cardinal bound for the private extension. -/
theorem cardinality_two_pow_iff :
    #(PrivateExtension X) ≤ 2 ^ 𝔠 ↔ #X ≤ 2 ^ 𝔠 :=
  cardinality_le_iff (aleph0_le_continuum.trans (cantor _).le)

variable [TopologicalSpace X]

/-- The density of the private extension detects every infinite bound on the original size. -/
theorem density_le_iff {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) :
    Cardinals.density (PrivateExtension X) ≤ κ ↔ #X ≤ κ := by
  rw [Cardinals.density_le_iff hk]
  constructor
  · rintro ⟨D, hd, hc⟩
    let f : X → D := fun x ↦ ⟨leaf x false, hd.mem_of_isOpen_singleton (open_leaf x false)⟩
    have hf : Function.Injective f := fun _ _ he ↦ (leaf.inj (congrArg Subtype.val he)).1
    exact (mk_le_of_injective hf).trans hc
  intro h
  exact ⟨Set.univ, dense_univ, mk_univ.trans_le ((cardinality_le_iff hk).mpr h)⟩

/-- An isolated leaf within every neighbourhood gives a singleton local π-base. -/
theorem countablePiCharacter : CountablePiCharacter (PrivateExtension X) := by
  constructor
  intro z
  obtain ⟨w, ho, hw⟩ : ∃ w, IsOpen ({w} : Set (PrivateExtension X)) ∧
      ∀ U : Set (PrivateExtension X), IsOpen U → z ∈ U → w ∈ U := by
    cases z with
    | base x => exact ⟨_, open_leaf x false, fun _ h hx ↦ h.2 x hx false⟩
    | leaf x i => exact ⟨_, open_leaf x i, fun _ _ hx ↦ hx⟩
  refine ⟨{{w}}, ⟨?_, fun U h hz ↦ ⟨_, rfl, singleton_subset_iff.mpr (hw U h hz)⟩⟩,
    countable_singleton _⟩
  rintro _ rfl
  exact ⟨ho, singleton_nonempty _⟩

end TopologyByExample.PrivateExtension
