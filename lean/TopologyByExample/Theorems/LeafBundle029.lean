/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.TinyBundle063
public import TopologyByExample.Theorems.PolishBiconnectedDispersion
public import TopologyByExample.Theorems.TinyBundle017
import TopologyByExample.Theorems.CdhPairsComponents
import TopologyByExample.Theorems.PolishSpacesSmallStrata
public import TopologyByExample.Theorems.TinyBundle039

/-!
# `TopologyByExample.Theorems.LeafBundle029`

Sparse DAG bundle of 14 module(s) preserving tree sparsity for parallel builds.

This file was consolidated by Antigravity (Google's AI model) working under the
direction of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: TopologyByExample.Theorems.ArithmeticProgressionBiconnected
section _Consolidated_001

/-!
# Connected partitions of arithmetic progression spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.ArithProgSpace

variable {M : ModulusSet}

/-- Every set meeting every residue class for every positive modulus is preconnected. -/
theorem isPreconnected_of_meets_progressions {s : Set (ArithProgSpace M)}
    (hs : ∀ a : ℕ, 0 < a → ∀ b : ArithProgSpace M, (prog a b ∩ s).Nonempty) :
    IsPreconnected s := by
  have hd : Dense s := dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ ↦ by
    obtain ⟨a, ha, -, has⟩ := hU x hx
    exact (hs a (M.pos ha) x).mono (inter_subset_inter_left _ has)
  have hcl {U : Set (ArithProgSpace M)} (hU : IsOpen U) :
      closure U ⊆ closure (U ∩ s) := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    exact hU.inter_closure ⟨hx, hd x⟩
  apply isPreconnected_iff_preconnectedSpace.mpr
  apply preconnectedSpace_of_closure_inter_closure
  intro u v hu hv ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨a, ha, -, haU⟩ := hU x.val hx
  obtain ⟨b, hb, -, hbV⟩ := hV y.val hy
  have hab := Nat.mul_pos (M.pos ha) (M.pos hb)
  obtain ⟨z, hz, hzs⟩ := hs (a * b) hab (mk _ hab)
  have hz₀ : a * b ∣ z.val := by
    simpa [mem_prog, Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using hz
  refine ⟨⟨z, hzs⟩, ?_⟩
  have hr : range (Subtype.val : s → ArithProgSpace M) = s := Subtype.range_coe
  simp only [mem_inter_iff, closure_subtype, image_preimage_eq_inter_range, hr]
  exact ⟨hcl hU (closure_mono haU (mem_closure_prog_of_dvd (M.pos ha) _
    ((dvd_mul_right a b).trans hz₀))), hcl hV (closure_mono hbV (mem_closure_prog_of_dvd
      (M.pos hb) _ ((dvd_mul_left b a).trans hz₀)))⟩

/-- The initial portion of each block between consecutive squares. -/
def squareBlocks (M : ModulusSet) : Set (ArithProgSpace M) :=
  {x | ∃ n : ℕ, n ^ 2 ≤ x.val ∧ x.val < n ^ 2 + n}

private theorem meets_squareBlocks_and_compl (a : ℕ) (ha : 0 < a) (b : ArithProgSpace M) :
    (prog a b ∩ squareBlocks M).Nonempty ∧ (prog a b ∩ (squareBlocks M)ᶜ).Nonempty := by
  let n := a * (b.val + 1)
  have hbn : b.val < n := by
    have h := Nat.le_mul_of_pos_left (b.val + 1) ha
    omega
  have hb := b.val_pos
  have hn : n ≡ 0 [MOD a] := by simp [n, Nat.ModEq]
  have hn₂ : n ^ 2 ≡ 0 [MOD a] := by simpa using hn.pow 2
  refine ⟨⟨mk (n ^ 2 + b.val) (by positivity), ?_, n, by simp, ?_⟩,
    ⟨mk (n ^ 2 + n + b.val) (by positivity), ?_, ?_⟩⟩
  · simpa only [mem_prog, val_mk, Nat.add_modEq_right_iff, zero_add] using hn₂.add_right b.val
  · simpa only [val_mk, add_lt_add_iff_left] using hbn
  · simpa only [mem_prog, val_mk, Nat.add_modEq_right_iff, add_zero,
      zero_add] using (hn₂.add hn).add_right b.val
  · rintro ⟨m, h₁, h₂⟩
    simp only [val_mk] at h₁ h₂
    rcases le_or_gt m n with hm | hm
    · have : m ^ 2 + m ≤ n ^ 2 + n := by gcongr
      omega
    · have : (n + 1) ^ 2 ≤ m ^ 2 := by gcongr; omega
      nlinarith

private theorem not_subsingleton_of_meets_progressions {s : Set (ArithProgSpace M)}
    (hs : ∀ a : ℕ, 0 < a → ∀ b : ArithProgSpace M, (prog a b ∩ s).Nonempty) :
    ¬ s.Subsingleton := by
  obtain ⟨x, hx, hxs⟩ := hs 2 two_pos (mk 1 one_pos)
  obtain ⟨y, hy, hys⟩ := hs 2 two_pos (mk 2 two_pos)
  intro h
  rw [h hxs hys] at hx
  have := (Nat.ModEq.symm hx).trans hy
  norm_num [Nat.ModEq] at this

/-- Splitting each block between consecutive squares gives a partition into two
nondegenerate connected sets. -/
theorem not_biconnected (M : ModulusSet) : ¬ BiconnectedSpace (ArithProgSpace M) := by
  intro _
  have h₁ := fun a ha (b : ArithProgSpace M) ↦ (meets_squareBlocks_and_compl a ha b).1
  have h₂ := fun a ha (b : ArithProgSpace M) ↦ (meets_squareBlocks_and_compl a ha b).2
  exact (BiconnectedSpace.subsingleton_or_subsingleton (isPreconnected_of_meets_progressions h₁)
    (isPreconnected_of_meets_progressions h₂) disjoint_compl_right).elim
    (not_subsingleton_of_meets_progressions h₁) (not_subsingleton_of_meets_progressions h₂)

end TopologyByExample.ArithProgSpace

/-- The Golomb space is not biconnected. -/
theorem TopologyByExample.GolombSpace.not_biconnected : ¬ BiconnectedSpace GolombSpace :=
  ArithProgSpace.not_biconnected golombModuli

end
end _Consolidated_001

-- Source: TopologyByExample.Theorems.CdhComponents
section _Consolidated_002

/-!
# Connected components in homogeneous countable dense homogeneous spaces

In a homogeneous space with a nontrivial connected component, one can choose
a countable dense set meeting no component exactly once. Countable dense
homogeneity then makes each component open. Matching dense sets repeated
across the components proves that
the components are themselves countable dense homogeneous.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set TopologicalSpace Topology

namespace TopologyByExample.PolishSpaces

variable {X : Type*} [TopologicalSpace X]

private theorem component_image (h : X ≃ₜ X) (x : X) :
    h '' connectedComponent x = connectedComponent (h x) := by
  simpa only [connectedComponentIn_univ, image_univ,
      EquivLike.range_eq_univ] using h.image_connectedComponentIn (mem_univ x)

variable [SecondCountableTopology X] [CountableDenseHomogeneousSpace X]

variable [HomogeneousSpace X]

private theorem component_interior (ht : ¬TotallyDisconnectedSpace X) (x : X) :
    (interior (connectedComponent x)).Nonempty := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_subsingleton] at ht
  obtain ⟨a,ha⟩ := not_forall.mp ht
  obtain ⟨u,hu,v,hv,huv⟩ := not_subsingleton_iff.mp ha
  have step (b : X) : ∃ c ∈ connectedComponent b, c ≠ b := by
    obtain ⟨h,hh⟩ := HomogeneousSpace.out u b
    refine ⟨h v,?_,fun eq ↦ huv (h.injective (hh.trans eq.symm))⟩
    rw [← hh,← component_image,← connectedComponent_eq hu]
    exact mem_image_of_mem _ hv
  choose f hf hne using step
  obtain ⟨D,hd,hd'⟩ := exists_countable_dense X
  let E := D ∪ f '' D
  have paired (b : X) (hb : b ∈ E) : ∃ c ∈ E, c ∈ connectedComponent b ∧ c ≠ b := by
    rcases hb with hb | ⟨c,hc,rfl⟩
    · exact ⟨f b,Or.inr (mem_image_of_mem _ hb),hf b,hne b⟩
    exact ⟨c,Or.inl hc,connectedComponent_eq_iff_mem.mp (connectedComponent_eq (hf c)),
      (hne c).symm⟩
  by_contra h
  have hc := interior_eq_empty_iff_dense_compl.mp (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨B,hs,hB,hdB⟩ := hc.exists_countable_dense_subset
  obtain ⟨g,hg⟩ := CountableDenseHomogeneousSpace.out E (insert x B)
    (hd.union (hd.image f)) (hd'.mono subset_union_left)
    (hB.insert x) (hdB.mono (subset_insert _ _))
  obtain ⟨b,hb,rfl⟩ := (show x ∈ g '' E by rw [hg]; exact mem_insert _ _)
  obtain ⟨c,he,hc,hne⟩ := paired b hb
  have hm : g c ∈ insert (g b) B := hg ▸ mem_image_of_mem g he
  apply hs (hm.resolve_left fun h ↦ hne (g.injective h))
  rw [← component_image]
  exact mem_image_of_mem g hc

/-- In a homogeneous second-countable CDH space which is not totally disconnected,
all components are open. -/
theorem homogeneous_cdh_components_open (ht : ¬TotallyDisconnectedSpace X)
    (x : X) : IsOpen (connectedComponent x) := by
  obtain ⟨q,hq⟩ := component_interior ht x
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ?_
  obtain ⟨f,hf⟩ := HomogeneousSpace.out q y
  refine ⟨_,?_,f.isOpenMap _ isOpen_interior,q,hq,hf⟩
  apply (image_mono interior_subset).trans
  conv_lhs => rw [connectedComponent_eq (interior_subset hq),component_image,hf]
  rw [connectedComponent_eq hy]

omit [SecondCountableTopology X] [CountableDenseHomogeneousSpace X] in
private theorem component_equiv (x y : X) :
    Nonempty (connectedComponent x ≃ₜ connectedComponent y) := by
  obtain ⟨h,hh⟩ := HomogeneousSpace.out x y
  exact ⟨h.subtype fun z ↦ by
    rw [← hh,← component_image,h.injective.mem_set_image]⟩

/-- When all components are open in a second-countable homogeneous CDH space, each is CDH. -/
theorem cdh_component_of_open (ho : ∀ x : X, IsOpen (connectedComponent x)) (x : X) :
    CountableDenseHomogeneousSpace (connectedComponent x) := by
  classical
  let I := range (connectedComponent : X → Set X)
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  have hc : I.Countable := by
    apply (hD.image connectedComponent).mono
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb,hba⟩ := hd.exists_mem_open (ho a) ⟨a,mem_connectedComponent⟩
    exact ⟨b,hb,(connectedComponent_eq hba).symm⟩
  have := hc.to_subtype
  have he (i : I) : Nonempty (connectedComponent x ≃ₜ i.val) := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy]
    exact component_equiv x y
  let e := fun i ↦ Classical.choice (he i)
  let idx (a : X) : I := ⟨connectedComponent a,a,rfl⟩
  let lift (A : Set (connectedComponent x)) := ⋃ i : I, Subtype.val '' (e i '' A)
  have count {A : Set (connectedComponent x)} (ha : A.Countable) : (lift A).Countable :=
    countable_iUnion fun i ↦ (ha.image (e i)).image _
  have dense {A : Set (connectedComponent x)} (ha : Dense A) : Dense (lift A) := by
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨y,hy⟩
    let i := idx y
    have hn : ((Subtype.val : i.val → X) ⁻¹' U).Nonempty :=
      ⟨⟨y,mem_connectedComponent⟩,hy⟩
    have hdi := (e i).surjective.denseRange.dense_image (e i).continuous ha
    obtain ⟨a,ha,hU⟩ := hdi.exists_mem_open (hu.preimage continuous_subtypeVal) hn
    exact ⟨a.val,hU,mem_iUnion.mpr ⟨i,a,ha,rfl⟩⟩
  have trace (A : Set (connectedComponent x)) (i : I) (z : i.val) :
      z.val ∈ lift A ↔ z ∈ e i '' A := by
    have uniq (j : I) (w : j.val) : j = idx w.val := by
      apply Subtype.ext
      obtain ⟨a,ha⟩ := j.property
      exact ha.symm.trans (connectedComponent_eq (ha.symm ▸ w.property))
    constructor
    · intro hz
      obtain ⟨j,w,hw,he⟩ := mem_iUnion.mp hz
      have : j = i := (uniq j w).trans ((congrArg idx he).trans (uniq i z).symm)
      subst j
      exact (Subtype.ext he : w = z) ▸ hw
    exact fun hz ↦ mem_iUnion.mpr ⟨i,z,hz,rfl⟩
  constructor
  intro A B hA hdA hB hdB
  obtain ⟨f,hf⟩ := CountableDenseHomogeneousSpace.out (lift A) (lift B)
    (count hA) (dense hdA) (count hB) (dense hdB)
  let g : (idx x).val ≃ₜ (idx (f x)).val := f.subtype fun z ↦ by
    change z ∈ connectedComponent x ↔ f z ∈ connectedComponent (f x)
    rw [← component_image,f.injective.mem_set_image]
  let F := ((e (idx x)).trans g).trans (e (idx (f x))).symm
  refine ⟨F, ?_⟩
  suffices heq : ∀ a, g (e (idx x) a) ∈ e (idx (f x)) '' B ↔ a ∈ A by
    ext b
    obtain ⟨a,rfl⟩ := F.surjective b
    rw [F.injective.mem_set_image, ← heq, ← (e _).preimage_symm]
    rfl
  intro a
  rw [← trace,← hf]
  change f (e (idx x) a).val ∈ _ ↔ _
  rw [f.injective.mem_set_image,trace,(e _).injective.mem_set_image]

open CdhLocallyCompact

omit [HomogeneousSpace X] in
/-- Every nontrivial connected component of a second-countable CDH space is clopen,
homogeneous and CDH. -/
theorem nontrivial_component_cdh (x : X) (hn : ¬ (connectedComponent x).Subsingleton) :
    IsClopen (connectedComponent x) ∧ HomogeneousSpace (connectedComponent x) ∧
      CountableDenseHomogeneousSpace (connectedComponent x) := by
  obtain ⟨ho,hh,hc⟩ := (CdhOrbits.decomposition X).2 x
  let y : orbit x := ⟨x,mem_orbit_self x⟩
  have he : Subtype.val '' connectedComponent y = connectedComponent x := by
    rw [← connectedComponentIn_eq_image (mem_orbit_self x)]
    exact Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn (mem_orbit_self x)))
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
        (ho.connectedComponent_subset (mem_orbit_self x)))
  have ht : ¬TotallyDisconnectedSpace (orbit x) := by
    intro h
    exact hn (he ▸ (totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mp h y).image _)
  have hop := homogeneous_cdh_components_open ht
  have hom : HomogeneousSpace (connectedComponent y) := by
    constructor
    intro a b
    obtain ⟨f,hf⟩ := HomogeneousSpace.out a.val b.val
    have heq : f '' connectedComponent y = connectedComponent y := by
      conv_lhs => rw [connectedComponent_eq a.property,component_image,hf]
      exact (connectedComponent_eq b.property).symm
    exact ⟨f.subtype fun z ↦ (f.injective.mem_set_image (s := connectedComponent y)).symm.trans
      (by rw [heq]),Subtype.ext hf⟩
  refine ⟨⟨isClosed_connectedComponent,he ▸ ho.isOpen.isOpenMap_subtypeVal _ (hop y)⟩,?_⟩
  rw [← he]
  let e := IsEmbedding.subtypeVal.homeomorphImage (connectedComponent y)
  exact ⟨(Homeomorph.homogeneousSpace_iff e).mp hom,
    (Homeomorph.countableDenseHomogeneousSpace_iff e).mp (cdh_component_of_open hop y)⟩

variable [T2Space X] [LocallyCompactSpace X]

private theorem good_component (ho : ∀ x : X, IsOpen (connectedComponent x)) (x : X) :
    BihomogeneousSpace (connectedComponent x) := by
  have := cdh_component_of_open ho x
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  have : LocallyCompactSpace (connectedComponent x) :=
    isClosed_connectedComponent.locallyCompactSpace
  have : IsCompletelyMetrizableSpace (connectedComponent x) :=
    isCompletelyMetrizableSpace_of_metrizableSpace_of_weaklyLocallyCompactSpace
  exact connected_locallyCompact_polish_cdh_bihomogeneous

/-- Homogeneity implies bihomogeneity among second-countable locally compact Hausdorff
countable dense homogeneous spaces. -/
theorem homogeneous_cdh_bihomogeneous : BihomogeneousSpace X := by
  by_cases ht : TotallyDisconnectedSpace X
  · have : StronglyTwoHomogeneousSpace X := stronglyTwoHomogeneous_of_totallySeparated
    exact HomeoGroups.stronglyTwoHomogeneous_bihomogeneous
  have ho := homogeneous_cdh_components_open ht
  exact bihomogeneous_of_open_components ho (good_component ho)

end TopologyByExample.PolishSpaces

end
end _Consolidated_002

-- Source: TopologyByExample.Theorems.ClopenLocalization
section _Consolidated_003

/-!
# Localizing homeomorphisms to clopen neighbourhoods

In a space with open orbits we can realize germs of homeomorphisms fixing a point by
homeomorphisms supported in a prescribed clopen neighbourhood, with finite constraints.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Filter

namespace TopologyByExample.HomeoGroups

variable {X : Type*} [TopologicalSpace X]

/-- Exchange just the pairs linked by a homeomorphism from one clopen set to another. -/
private theorem clopen_exchange {A B : Set X} (hA : IsClopen A) (hB : IsClopen B)
    (hab : Disjoint A B) (h : X ≃ₜ X) :
    ∃ k : X ≃ₜ X, ∀ z, (z ∈ A → h z ∈ B → k z = h z) ∧
      (z ∈ B → h.symm z ∈ A → k z = h.symm z) ∧
      (z ∉ A ∩ h ⁻¹' B → z ∉ B ∩ h.symm ⁻¹' A → k z = z) := by
  classical
  let U := A ∩ h ⁻¹' B
  let V := B ∩ h.symm ⁻¹' A
  have hu : IsClopen U := hA.inter (hB.preimage h.continuous)
  have hv : IsClopen V := hB.inter (hA.preimage h.symm.continuous)
  have disj : Disjoint U V := hab.mono inter_subset_left inter_subset_left
  let f := U.piecewise h (V.piecewise h.symm id)
  have hf : Continuous f := h.continuous.piecewise (by simp [hu.frontier_eq])
    (h.symm.continuous.piecewise (by simp [hv.frontier_eq]) continuous_id)
  have left (z : X) (hz : z ∈ U) : f z = h z := by simp only [hz, piecewise_eq_of_mem, f]
  have right (z : X) (hz : z ∈ V) : f z = h.symm z := by
    have hzu : z ∉ U := fun hz' ↦ Set.disjoint_left.mp disj hz' hz
    simp only [hzu, not_false_eq_true, piecewise_eq_of_notMem, hz, piecewise_eq_of_mem, f]
  have rest (z : X) (hzu : z ∉ U) (hzv : z ∉ V) : f z = z := by simp only [hzu, not_false_eq_true,
      piecewise_eq_of_notMem, hzv, id_eq, f]
  have inv (z : X) : f (f z) = z := by
    by_cases hzu : z ∈ U
    · rw [left z hzu, right (h z) ⟨hzu.2, by simpa using hzu.1⟩, h.symm_apply_apply]
    by_cases hzv : z ∈ V
    · rw [right z hzv, left (h.symm z) ⟨hzv.2, by simpa using hzv.1⟩, h.apply_symm_apply]
    · rw [rest z hzu hzv, rest z hzu hzv]
  exact ⟨⟨⟨f, f, inv, inv⟩, hf, hf⟩, fun z ↦
    ⟨fun ha hb ↦ left z ⟨ha, hb⟩, fun hb ha ↦ right z ⟨hb, ha⟩, rest z⟩⟩

/-- If there is a second clopen patch in the orbit, exchange the patches twice. -/
private theorem localize_by_exchange {A B : Set X} (hA : IsClopen A) (hB : IsClopen B)
    (hab : Disjoint A B) (h : X ≃ₜ X) {x : X} (hx : x ∈ A) (hy : h x ∈ B)
    {F : Set X} (hF : F.Finite) :
    ∃ E : Set X, E.Finite ∧ ∀ g : X ≃ₜ X, (∀ z ∈ E, g z = z) →
      ∃ k : X ≃ₜ X, (∀ z ∈ F, k z = z) ∧ (∀ z ∉ A ∪ B, k z = z) ∧
        (k : X → X) =ᶠ[𝓝 x] (g : X → X) := by
  refine ⟨insert x (F ∪ h.symm '' F), (hF.union (hF.image _)).insert _, fun g hg ↦ ?_⟩
  let t := g.trans h
  obtain ⟨u, hu⟩ := clopen_exchange hA hB hab t
  obtain ⟨v, hv⟩ := clopen_exchange hA hB hab h
  refine ⟨u.trans v.symm, ?_, ?_, ?_⟩
  · intro z hz
    change v.symm (u z) = z
    rw [v.symm_apply_eq]
    have hf : t z = h z := by simp only [Homeomorph.trans_apply,
        hg z (mem_insert_of_mem _ (Or.inl hz)), t]
    have hi : t.symm z = h.symm z := g.symm_apply_eq.mpr
      (hg _ (mem_insert_of_mem _ (Or.inr ⟨z, hz, rfl⟩))).symm
    by_cases h1 : z ∈ A ∩ h ⁻¹' B
    · rw [(hu z).1 h1.1 (hf.symm ▸ h1.2), hf, (hv z).1 h1.1 h1.2]
    by_cases h2 : z ∈ B ∩ h.symm ⁻¹' A
    · rw [(hu z).2.1 h2.1 (hi.symm ▸ h2.2), hi, (hv z).2.1 h2.1 h2.2]
    · rw [(hu z).2.2 (by simpa only [mem_inter_iff, mem_preimage, hf] using h1)
          (by simpa only [mem_inter_iff, mem_preimage, hi] using h2), (hv z).2.2 h1 h2]
  · intro z hz
    have na : z ∉ A := fun ha ↦ hz (Or.inl ha)
    have nb : z ∉ B := fun hb ↦ hz (Or.inr hb)
    change v.symm (u z) = z
    rw [v.symm_apply_eq, (hu z).2.2 (fun m ↦ na m.1) (fun m ↦ nb m.1),
      (hv z).2.2 (fun m ↦ na m.1) (fun m ↦ nb m.1)]
  · have gx := hg x (mem_insert x _)
    have tx : t x ∈ B := by simpa [t, gx] using hy
    filter_upwards [hA.isOpen.mem_nhds hx, g.continuous.continuousAt
      (hA.isOpen.mem_nhds (gx.symm ▸ hx : g x ∈ A)),
      t.continuous.continuousAt (hB.isOpen.mem_nhds tx)] with z hz hzg hzt
    exact v.symm_apply_eq.mpr (((hu z).1 hz hzt).trans ((hv (g z)).1 hzg hzt).symm)

/-- In a space with open orbits, fixing a suitable finite set suffices to realize a germ at
a point by a homeomorphism supported in a given clopen neighbourhood and fixing a prescribed
finite set pointwise. -/
theorem localize_clopen [OpenOrbitsSpace X] {C : Set X} (hC : IsClopen C) {x : X} (hx : x ∈ C)
    {F : Set X} (hF : F.Finite) :
    ∃ E : Set X, E.Finite ∧ ∀ g : X ≃ₜ X, (∀ z ∈ E, g z = z) →
      ∃ k : X ≃ₜ X, (∀ z ∈ F, k z = z) ∧ (∀ z ∉ C, k z = z) ∧
        (k : X → X) =ᶠ[𝓝 x] (g : X → X) := by
  classical
  let D := C ∩ CdhLocallyCompact.orbit x
  have hD : IsClopen D := hC.inter (CdhOrbits.isClopen_of_invariant
    fun h _ ↦ (CdhLocallyCompact.map_mem_orbit_iff h).symm)
  have hxD : x ∈ D := ⟨hx, CdhLocallyCompact.mem_orbit_self x⟩
  by_cases split : ∃ S : Set X, IsClopen S ∧ x ∈ S ∧ ¬D ⊆ S
  · obtain ⟨S, hs, hxs, hnot⟩ := split
    obtain ⟨y, ⟨hyc, h, rfl⟩, hys⟩ := Set.not_subset.mp hnot
    obtain ⟨E, he, loc⟩ := localize_by_exchange (hC.inter hs) (hC.inter hs.compl)
      (disjoint_compl_right.mono inter_subset_right inter_subset_right) h ⟨hx, hxs⟩ ⟨hyc, hys⟩ hF
    refine ⟨E, he, fun g hg ↦ ?_⟩
    obtain ⟨k, hk, hrest, hnear⟩ := loc g hg
    exact ⟨k, hk, fun z hz ↦ hrest z fun hmem ↦
      hz ((union_subset inter_subset_left inter_subset_left) hmem), hnear⟩
  · have whole {S : Set X} (hs : IsClopen S) (hxs : x ∈ S) : D ⊆ S := by
      by_contra hn
      exact split ⟨S, hs, hxs, hn⟩
    refine ⟨insert x F, hF.insert x, fun g hg ↦ ?_⟩
    have gx := hg x (mem_insert x _)
    have fw : D ⊆ g ⁻¹' D := whole (hD.preimage g.continuous) (by simpa [gx] using hxD)
    have bw : D ⊆ g.symm ⁻¹' D := whole (hD.preimage g.symm.continuous)
      (by simpa [g.symm_apply_eq.mpr gx.symm] using hxD)
    let k : X ≃ₜ X :=
      { toFun := D.piecewise g id
        invFun := D.piecewise g.symm id
        left_inv := fun z ↦ by
          by_cases hz : z ∈ D
          · simp only [piecewise, hz, ↓reduceIte, show g z ∈ D from fw hz,
              Homeomorph.symm_apply_apply]
          · simp only [piecewise, hz, ↓reduceIte, id_eq]
        right_inv := fun z ↦ by
          by_cases hz : z ∈ D
          · simp only [piecewise, hz, ↓reduceIte, show g.symm z ∈ D from bw hz,
              Homeomorph.apply_symm_apply]
          · simp only [piecewise, hz, ↓reduceIte, id_eq]
        continuous_toFun := g.continuous.piecewise (by simp [hD.frontier_eq]) continuous_id
        continuous_invFun := g.symm.continuous.piecewise (by simp [hD.frontier_eq]) continuous_id }
    refine ⟨k, ?_, ?_, ?_⟩
    · intro z hz
      change D.piecewise g id z = z
      simp only [piecewise, hg z (mem_insert_of_mem x hz), id_eq, ite_self]
    · intro z hz
      change D.piecewise g id z = z
      simp only [show z ∉ D from fun m ↦ hz m.1, not_false_eq_true, piecewise_eq_of_notMem, id_eq]
    · filter_upwards [hD.isOpen.mem_nhds hxD] with z hz
      exact piecewise_eq_of_mem _ _ _ hz

end TopologyByExample.HomeoGroups

end
end _Consolidated_003

-- Source: TopologyByExample.Theorems.CdhStabilizers
section _Consolidated_004

/-!
# Cardinalities of finite pointwise stabilizers in CDH spaces

Encode sequences by their graphs outside a countable dense set. Countable dense homogeneity
transports all resulting sets to a fixed target. Normalizing the transports on a finite set
costs only a countable factor. In a Hausdorff space restriction to a dense set gives the
matching upper bound.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Cardinal Set TopologicalSpace

namespace TopologyByExample.HomeoGroups

variable {X : Type*} [TopologicalSpace X]

/-- The homeomorphisms fixing every point of a set. -/
def pointwiseStabilizer (F : Set X) : Set (X ≃ₜ X) := {h | ∀ x ∈ F, h x = x}

/-- Encode a family of distinct homeomorphisms by their restrictions to a set and
the residual homeomorphisms fixing that set pointwise. -/
private theorem nonempty_embedding_restriction_stabilizer {I : Type*} {F D : Set X}
    (g : I → (X ≃ₜ X)) (hg : Function.Injective g) (hm : ∀ i, MapsTo (g i) F D) :
    Nonempty (I ↪ ((F → D) × pointwiseStabilizer F)) := by
  classical
  let r : I → F → D := fun i x ↦ ⟨g i x, hm i x.property⟩
  choose rep hrep using fun t : range r ↦ t.property
  let k (i : I) := rep ⟨r i, mem_range_self i⟩
  have hk (i : I) : r (k i) = r i := hrep _
  have hfix (i : I) : (g i).trans (g (k i)).symm ∈ pointwiseStabilizer F := by
    intro x hx
    have he : g (k i) x = g i x := congrArg Subtype.val (congrFun (hk i) ⟨x, hx⟩)
    exact ((g (k i)).symm_apply_eq).mpr he.symm
  refine ⟨⟨fun i ↦ (r i, ⟨_, hfix i⟩), ?_⟩⟩
  intro i j he
  have hr : r i = r j := congrArg Prod.fst he
  have heq : k i = k j := congrArg rep (Subtype.ext hr)
  have ht : (g i).trans (g (k i)).symm = (g j).trans (g (k j)).symm :=
    congrArg (fun z ↦ z.2.val) he
  rw [heq] at ht
  apply hg
  ext x
  exact (g (k j)).symm.injective (congrArg (fun h : X ≃ₜ X ↦ h x) ht)

section Separable

variable [SeparableSpace X] [CountableDenseHomogeneousSpace X]

/-- With no separation assumption, the pointwise stabilizer of a finite set in a non-discrete
separable CDH space has at least as many elements as there are sequences in the space. -/
theorem power_aleph0_le_pointwiseStabilizer (hnd : ¬DiscreteTopology X)
    {F : Set X} (hF : F.Finite) : #X ^ ℵ₀ ≤ #(pointwiseStabilizer F) := by
  classical
  have : Uncountable X := by
    rw [uncountable_iff_not_countable]
    exact fun _ ↦ countable_not_discrete_not_cdh hnd inferInstance
  obtain ⟨S, hc, hd⟩ := exists_countable_dense X
  let D := S ∪ F
  have hD : D.Countable := hc.union hF.countable
  have hdD : Dense D := hd.mono subset_union_left
  have hsize : #(ℕ × X) = #(Dᶜ : Set X) := by
    rw [mk_compl_of_infinite D ((le_aleph0_iff_set_countable.mpr hD).trans_lt aleph0_lt_mk)]
    simp only [mk_prod, mk_eq_aleph0, lift_aleph0, lift_uzero, aleph0_le_mk, aleph0_mul_eq]
  obtain ⟨e⟩ := Cardinal.eq.mp hsize
  let code (s : ℕ → X) (n : ℕ) := (e (n, s n)).val
  let A (s : ℕ → X) := D ∪ range (code s)
  have hA : Function.Injective A := by
    intro s t h
    funext n
    have hm : code s n ∈ A t := h ▸ (show code s n ∈ A s from Or.inr (mem_range_self n))
    obtain ⟨m, he⟩ := hm.resolve_left (e (n, s n)).property
    have hp : (m, t m) = (n, s n) := e.injective (Subtype.ext he)
    obtain ⟨rfl, heq⟩ := Prod.mk.inj hp
    exact heq.symm
  choose g hg using fun s ↦ CountableDenseHomogeneousSpace.out (A s) D
    (hD.union (countable_range _)) (hdD.mono subset_union_left) hD hdD
  have hinj : Function.Injective g := by
    intro s t he
    apply hA
    apply Set.image_injective.mpr (g t).injective
    rw [hg t, ← he, hg s]
  have hm (s) : MapsTo (g s) F D := fun x hx ↦
    hg s ▸ mem_image_of_mem (g s) (show x ∈ A s from Or.inl (Or.inr hx))
  obtain ⟨emb⟩ := nonempty_embedding_restriction_stabilizer g hinj hm
  have hbound : #X ^ ℵ₀ ≤ #(F → D) * #(pointwiseStabilizer F) := by
    simpa only [mk_pi, prod_const, lift_eq_id, id_eq, lift_uzero, mk_eq_aleph0, lift_aleph0,
        mk_prod] using mk_le_of_injective emb.injective
  have : Finite F := hF.to_subtype
  have : Countable D := hD.to_subtype
  have hlt : ℵ₀ < #X ^ ℵ₀ := aleph0_lt_continuum.trans_le
    (power_le_power_right (two_le_iff.mpr (exists_pair_ne X)))
  exact le_of_not_gt fun h ↦ (mul_lt_of_lt hlt.le (mk_le_aleph0.trans_lt hlt) h).not_ge hbound

/-- In particular, the pointwise stabilizer of any finite set has size at least continuum. -/
theorem continuum_le_pointwiseStabilizer (hnd : ¬DiscreteTopology X)
    {F : Set X} (hF : F.Finite) : 𝔠 ≤ #(pointwiseStabilizer F) := by
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun _ ↦ hnd inferInstance
  exact (power_le_power_right (two_le_iff.mpr (exists_pair_ne X))).trans
    (power_aleph0_le_pointwiseStabilizer hnd hF)

/-- For Hausdorff spaces the bound is exact, including for the empty fixed set. -/
theorem mk_pointwiseStabilizer [T2Space X] (hnd : ¬DiscreteTopology X)
    {F : Set X} (hF : F.Finite) : #(pointwiseStabilizer F) = #X ^ ℵ₀ := by
  refine le_antisymm ?_ (power_aleph0_le_pointwiseStabilizer hnd hF)
  obtain ⟨D, hc, hd⟩ := exists_countable_dense X
  let r : pointwiseStabilizer F → D → X := fun g x ↦ g.val x
  have hr : Function.Injective r := by
    intro g h he
    apply Subtype.ext
    exact Homeomorph.ext fun x ↦ congrFun (Continuous.ext_on hd g.val.continuous h.val.continuous
      (fun y hy ↦ congrFun he ⟨y, hy⟩)) x
  have : Nonempty X := not_isEmpty_iff.mp fun _ ↦ hnd inferInstance
  apply (mk_le_of_injective hr).trans
  rw [mk_arrow, lift_id, lift_id]
  exact power_le_power_left (mk_ne_zero _) (le_aleph0_iff_set_countable.mpr hc)

end Separable

/-- A second-countable T₀ space has at most continuum many homeomorphisms. Each is determined
by the pairs of basic opens for which it maps the first into the second. -/
theorem mk_homeomorph_le_continuum [SecondCountableTopology X] [T0Space X] :
    #(X ≃ₜ X) ≤ 𝔠 := by
  obtain ⟨b, hc, _, hb⟩ := exists_countable_basis X
  have : Countable b := hc.to_subtype
  let code : (X ≃ₜ X) → Set (b × b) := fun g ↦ {p | MapsTo g p.1.val p.2.val}
  have hinj : Function.Injective code := by
    intro g h he
    ext x
    apply hb.eq_iff.mpr
    intro V hV
    have aux (f : X ≃ₜ X) : f x ∈ V ↔ ∃ U : b, x ∈ U.val ∧ (U, ⟨V, hV⟩) ∈ code f := by
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, hm⟩ ↦ hm hx⟩
      obtain ⟨U, hU, hxU, hUV⟩ := hb.exists_subset_of_mem_open
        (show x ∈ f ⁻¹' V from hx) ((hb.isOpen hV).preimage f.continuous)
      exact ⟨⟨U, hU⟩, hxU, hUV⟩
    rw [aux g, aux h, he]
  apply (mk_le_of_injective hinj).trans
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

/-- Second countability gives an exact continuum bound without a separation assumption. -/
theorem mk_pointwiseStabilizer_of_secondCountable [SecondCountableTopology X]
    [CountableDenseHomogeneousSpace X] (hnd : ¬DiscreteTopology X) {F : Set X} (hF : F.Finite) :
    #(pointwiseStabilizer F) = 𝔠 := by
  have : T0Space X := separable_cdh_t0Space
  refine le_antisymm (le_trans ?_ (mk_homeomorph_le_continuum (X := X)))
    (continuum_le_pointwiseStabilizer hnd hF)
  exact mk_le_of_injective (Subtype.val_injective (p := (· ∈ pointwiseStabilizer F)))

end TopologyByExample.HomeoGroups

end
end _Consolidated_004

-- Source: TopologyByExample.Theorems.CdhGerms
section _Consolidated_005

/-!
# Germs and supported homeomorphisms of second-countable CDH spaces

At any non-isolated point, continuum many different germs survive finite pointwise constraints.
Inside a clopen neighbourhood, the same holds even if the entire complement must be fixed.
A convergent sequence visits a clopen set missing its limit only finitely often.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Cardinal Filter Topology TopologicalSpace Set

namespace TopologyByExample.HomeoGroups

/-- A countable family of uncountable sets admits distinct representatives outside a given
countable set. -/
private theorem pick_outside_countable {X I : Type*} [Countable I] {D : Set X}
    (hc : D.Countable) (U : I → Set X) (hu : ∀ i, ¬(U i).Countable) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ U i ∧ f i ∉ D := by
  classical
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat I
  have wf : WellFounded (fun i j ↦ r i < r j) := (measure r).wf
  have step (i : I) (old : ∀ j, r j < r i → X) :
      ∃ x ∈ U i, x ∉ D ∧ ∀ j (h : r j < r i), x ≠ old j h := by
    let g (j : {j // r j < r i}) := old j.val j.property
    obtain ⟨x, hx, hn⟩ := not_subset.mp (show ¬U i ⊆ D ∪ range g from
      fun h ↦ hu i ((hc.union (countable_range g)).mono h))
    exact ⟨x, hx, fun h ↦ hn (Or.inl h), fun j h he ↦ hn (Or.inr ⟨⟨j, h⟩, he.symm⟩)⟩
  let f : I → X := wf.fix fun i old ↦ (step i old).choose
  have hf (i : I) : f i ∈ U i ∧ f i ∉ D ∧ ∀ j, r j < r i → f i ≠ f j := by
    have he : f i = (step i (fun j _ ↦ f j)).choose := by
      dsimp only [f]
      rw [WellFounded.fix_eq]
    rw [he]
    exact (step i (fun j _ ↦ f j)).choose_spec
  refine ⟨f, fun i j he ↦ ?_, fun i ↦ ⟨(hf i).1, (hf i).2.1⟩⟩
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · exact ((hf j).2.2 i h he.symm).elim
  · exact hr h
  · exact ((hf i).2.2 j h he).elim

/-- At any non-isolated point of a second-countable CDH space there are continuum many
countable dense supersets of a given countable dense set with pairwise distinct germs. -/
theorem germ_codes {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [CountableDenseHomogeneousSpace X] {x : X} (hx : ¬IsOpen ({x} : Set X)) {D : Set X}
    (hc : D.Countable) (hd : Dense D) :
    ∃ A : Set ℕ → Set X, (∀ s, D ⊆ A s ∧ (A s).Countable ∧ Dense (A s)) ∧
      ∀ s t, (∀ᶠ y in 𝓝 x, y ∈ A s ↔ y ∈ A t) → s = t := by
  obtain ⟨b, hb, _, hB⟩ := exists_countable_basis X
  let B := {U ∈ b | x ∈ U}
  have : Countable B := (hb.mono (show B ⊆ b from fun _ h ↦ h.1)).to_subtype
  obtain ⟨f, hi, hf⟩ := pick_outside_countable hc (fun p : B × ℕ ↦ p.1.val)
    (fun p h ↦ hx (CdhOrbits.isOpen_singleton_of_countable_open
      (hB.isOpen p.1.property.1) h p.1.property.2))
  let A (s : Set ℕ) := D ∪ f '' {p | p.2 ∈ s}
  have mem (s : Set ℕ) (p : B × ℕ) : f p ∈ A s ↔ p.2 ∈ s := by
    simp only [mem_union, (hf p).2, hi.mem_set_image, mem_ofPred_eq, false_or, A]
  refine ⟨A, fun s ↦ ⟨subset_union_left, hc.union ((to_countable _).image f),
    hd.mono subset_union_left⟩, fun s t he ↦ ?_⟩
  obtain ⟨U, hUb, hxU, hU⟩ := hB.mem_nhds_iff.mp he
  ext n
  let p : B × ℕ := (⟨U, hUb, hxU⟩, n)
  exact (mem s p).symm.trans ((hU (hf p).1).trans (mem t p))

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Germs at a fixed point of homeomorphisms fixing a prescribed set pointwise. -/
def germsFixing (x : X) (F : Set X) : Set (Germ (𝓝 x) X) :=
  (fun g : X ≃ₜ X ↦ Germ.ofFun (g : X → X)) '' pointwiseStabilizer (insert x F)

variable [SecondCountableTopology X] [CountableDenseHomogeneousSpace X]

/-- Realise continuum many germs fixing a set whenever finite constraints suffice to
realise a germ by a homeomorphism fixing that set and the base point. -/
private theorem mk_germsFixing_of_localization {x : X} (hx : ¬IsOpen ({x} : Set X))
    {K E : Set X} (hE : E.Finite)
    (hloc : ∀ g : X ≃ₜ X, (∀ z ∈ E, g z = z) →
      ∃ k : X ≃ₜ X, k ∈ pointwiseStabilizer (insert x K) ∧
        (k : X → X) =ᶠ[𝓝 x] (g : X → X)) :
    #(germsFixing x K) = 𝔠 := by
  classical
  have : T0Space X := separable_cdh_t0Space
  refine le_antisymm (mk_image_le.trans ((mk_set_le _).trans mk_homeomorph_le_continuum)) ?_
  obtain ⟨S, hc, hd⟩ := exists_countable_dense X
  let D := S ∪ E
  have hD : D.Countable := hc.union hE.countable
  have hdD : Dense D := hd.mono subset_union_left
  obtain ⟨A, hA, hsep⟩ := germ_codes hx hD hdD
  choose g hg using fun s ↦ CountableDenseHomogeneousSpace.out (A s) D
    (hA s).2.1 (hA s).2.2 hD hdD
  have hmem (s : Set ℕ) (z : X) : g s z ∈ D ↔ z ∈ A s := by
    rw [← hg s, (g s).injective.mem_set_image]
  let r : Set ℕ → E → D := fun s z ↦
    ⟨g s z, (hmem s z).mpr ((hA s).1 (Or.inr z.property))⟩
  choose rep hrep using fun t : range r ↦ t.property
  let a (s : Set ℕ) := rep ⟨r s, mem_range_self s⟩
  have ha (s : Set ℕ) : r (a s) = r s := hrep _
  let f (s : Set ℕ) := (g s).trans (g (a s)).symm
  have hf (s : Set ℕ) (z : X) (hz : z ∈ E) : f s z = z := by
    have he : g (a s) z = g s z := congrArg Subtype.val (congrFun (ha s) ⟨z, hz⟩)
    exact (g (a s)).symm_apply_eq.mpr he.symm
  choose k hk he using fun s ↦ hloc (f s) (hf s)
  let code (s : Set ℕ) : (E → D) × germsFixing x K :=
    (r s, ⟨Germ.ofFun (k s : X → X), k s, hk s, rfl⟩)
  have hinj : Function.Injective code := by
    intro s t h
    have hr : r s = r t := congrArg Prod.fst h
    have hab : a s = a t := congrArg rep (Subtype.ext hr)
    have heq : (k s : X → X) =ᶠ[𝓝 x] (k t : X → X) :=
      Germ.coe_eq.mp (congrArg (fun z ↦ z.2.val) h)
    apply hsep
    filter_upwards [(he s).symm.trans (heq.trans (he t))] with y hy
    change (g (a s)).symm (g s y) = (g (a t)).symm (g t y) at hy
    rw [hab] at hy
    rw [← hmem, ← hmem, (g (a t)).symm.injective hy]
  have bound : 𝔠 ≤ #(E → D) * #(germsFixing x K) := by
    simpa only [mk_pi, prod_const, lift_eq_id, id_eq, mk_set, mk_eq_aleph0, two_power_aleph0,
        lift_continuum, mk_prod, lift_uzero] using lift_mk_le_lift_mk_of_injective hinj
  have : Finite E := hE.to_subtype
  have : Countable D := hD.to_subtype
  exact le_of_not_gt fun h ↦ (mul_lt_of_lt aleph0_le_continuum
    (mk_le_aleph0.trans_lt aleph0_lt_continuum) h).not_ge bound

/-- Even when fixing finitely many prescribed points there are continuum many distinct
germs at any non-isolated point, fixing the point itself. -/
theorem mk_germsFixing_finite {x : X} (hx : ¬IsOpen ({x} : Set X)) {F : Set X}
    (hF : F.Finite) : #(germsFixing x F) = 𝔠 :=
  mk_germsFixing_of_localization hx (hF.insert x) fun g hg ↦ ⟨g, hg, .rfl⟩

/-- A clopen neighbourhood need only meet the prescribed fixed set in finitely many points.
All points outside the neighbourhood can be fixed as well. -/
theorem mk_germsFixing_clopen {x : X} (hx : ¬IsOpen ({x} : Set X)) {C K : Set X}
    (hC : IsClopen C) (hxC : x ∈ C) (hK : (K ∩ C).Finite) :
    #(germsFixing x (K ∪ Cᶜ)) = 𝔠 := by
  have : OpenOrbitsSpace X := ⟨CdhLocallyCompact.isOpen_orbit⟩
  obtain ⟨E, hE, hloc⟩ := localize_clopen hC hxC (hK.insert x)
  apply mk_germsFixing_of_localization hx hE
  intro g hg
  obtain ⟨k, hk, hout, he⟩ := hloc g hg
  refine ⟨k, ?_, he⟩
  rintro z (rfl | hz | hz)
  · exact hk _ (mem_insert _ _)
  · by_cases h : z ∈ C
    · exact hk z (Or.inr ⟨hz, h⟩)
    · exact hout z h
  · exact hout z hz

/-- Any fixed set meeting a clopen neighbourhood of a non-isolated point in only finitely
many points has a pointwise stabilizer of cardinality continuum. -/
theorem mk_pointwiseStabilizer_of_clopen {x : X} (hx : ¬IsOpen ({x} : Set X)) {C K : Set X}
    (hC : IsClopen C) (hxC : x ∈ C) (hK : (K ∩ C).Finite) :
    #(pointwiseStabilizer K) = 𝔠 := by
  have : T0Space X := separable_cdh_t0Space
  refine le_antisymm ((mk_set_le _).trans mk_homeomorph_le_continuum) ?_
  rw [← mk_germsFixing_clopen hx hC hxC hK]
  exact mk_image_le.trans (mk_le_mk_of_subset fun _ hg z hz ↦ hg z (Or.inr (Or.inl hz)))

/-- A convergent sequence together with its limit admits continuum many pointwise
symmetries if a clopen set separates the limit from a non-isolated point. -/
theorem mk_pointwiseStabilizer_convergent {u : ℕ → X} {p : X} (hu : Tendsto u atTop (𝓝 p))
    {C : Set X} (hC : IsClopen C) (hp : p ∉ C) {x : X} (hxC : x ∈ C)
    (hx : ¬IsOpen ({x} : Set X)) : #(pointwiseStabilizer (insert p (range u))) = 𝔠 := by
  apply mk_pointwiseStabilizer_of_clopen hx hC hxC
  have hev : ∀ᶠ n in cofinite, u n ∉ C := by
    rw [Nat.cofinite_eq_atTop]
    exact hu.eventually (hC.isClosed.isOpen_compl.eventually_mem hp)
  refine ((eventually_cofinite.mp hev).image u).subset ?_
  rintro _ ⟨rfl | ⟨n, rfl⟩, h⟩
  · exact (hp h).elim
  · exact ⟨n, not_not.mpr h, rfl⟩

/-- In a disconnected second-countable CDH space without isolated points, every
convergent sequence and its limit have continuum many pointwise symmetries. -/
theorem mk_pointwiseStabilizer_convergent_of_disconnected (hd : ¬PreconnectedSpace X)
    (hi : ¬HasIsolatedPoint X) {u : ℕ → X} {p : X} (hu : Tendsto u atTop (𝓝 p)) :
    #(pointwiseStabilizer (insert p (range u))) = 𝔠 := by
  rw [preconnectedSpace_iff_clopen] at hd
  push Not at hd
  obtain ⟨C, hC, hne, hproper⟩ := hd
  by_cases hp : p ∈ C
  · obtain ⟨x, hx⟩ := nonempty_compl.mpr hproper
    exact mk_pointwiseStabilizer_convergent hu hC.compl (not_not.mpr hp) hx
      (fun h ↦ hi ⟨x, h⟩)
  · obtain ⟨x, hx⟩ := hne
    exact mk_pointwiseStabilizer_convergent hu hC hp hx (fun h ↦ hi ⟨x, h⟩)

/-- In the crowded zero-dimensional case a set determines all homeomorphisms precisely
when it is dense. Otherwise its pointwise stabilizer has cardinality continuum. -/
theorem mk_pointwiseStabilizer_zeroDimensional [ZeroDimensionalSpace X]
    (hi : ¬HasIsolatedPoint X) (K : Set X) :
    (Dense K → #(pointwiseStabilizer K) = 1) ∧
    (¬Dense K → #(pointwiseStabilizer K) = 𝔠) := by
  have : T0Space X := separable_cdh_t0Space
  constructor
  · intro hd
    have : Nonempty (pointwiseStabilizer K) := ⟨⟨Homeomorph.refl X, fun _ _ ↦ rfl⟩⟩
    have : Subsingleton (pointwiseStabilizer K) := by
      refine ⟨fun g h ↦ Subtype.ext (Homeomorph.ext fun x ↦ ?_)⟩
      exact congrFun (Continuous.ext_on hd g.val.continuous h.val.continuous
        (fun z hz ↦ (g.property z hz).trans (h.property z hz).symm)) x
    exact mk_eq_one _
  · intro hd
    obtain ⟨x, hx⟩ := not_forall.mp hd
    obtain ⟨C, hC, hxC, hsub⟩ := exists_isClopen_mem_of_isOpen
      (isClosed_closure (s := K)).isOpen_compl hx
    apply mk_pointwiseStabilizer_of_clopen (fun h ↦ hi ⟨x, h⟩) hC hxC
    exact Set.finite_empty.subset fun z hz ↦ (hsub hz.2 (subset_closure hz.1)).elim

end TopologyByExample.HomeoGroups

end
end _Consolidated_005

-- Source: TopologyByExample.Theorems.CdhInterpolation
section _Consolidated_006

/-!
# Moving countable sets and shrinking neighbourhoods

Countable dense homogeneity lets us move a countable set into any dense set.
We apply this to dispersion sets and separators, then to the boundaries of the
values of an operator on a countable base. The latter argument applies in
particular to closure in any coarser topology preserved by all homeomorphisms.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.CountableDenseHomogeneousSpace

variable {X : Type*} [TopologicalSpace X] [CountableDenseHomogeneousSpace X]
  [SecondCountableTopology X]

/-- A countable subset can be moved into any prescribed dense set. -/
theorem exists_image_subset {S D : Set X} (hS : S.Countable) (hD : Dense D) :
    ∃ e : X ≃ₜ X, e '' S ⊆ D := by
  obtain ⟨E, hED, hEc, hEd⟩ := hD.exists_countable_dense_subset
  obtain ⟨e, he⟩ := out (S ∪ E) E (hS.union hEc) (hEd.mono subset_union_right) hEc hEd
  exact ⟨e, (image_mono subset_union_left).trans (by rw [he]; exact hED)⟩

/-- Every dense set contains a countable dispersion set if one exists. -/
theorem exists_dispersion_subset [HasCountableDispersionSet X] {D : Set X} (hD : Dense D) :
    ∃ S ⊆ D, S.Countable ∧ IsTotallyDisconnected Sᶜ := by
  obtain ⟨S, hS, ht⟩ := HasCountableDispersionSet.exists_set (X := X)
  obtain ⟨e, he⟩ := exists_image_subset hS hD
  refine ⟨e '' S, he, hS.image _, ?_⟩
  simpa only [e.image_eq_preimage_symm, preimage_compl] using
    e.isEmbedding.isTotallyDisconnected_image.mpr ht

/-- In particular, no set with empty interior contains a nondegenerate connected subset. -/
theorem totallyDisconnected_of_interior_eq_empty [HasCountableDispersionSet X] {A : Set X}
    (hA : interior A = ∅) : IsTotallyDisconnected A := by
  obtain ⟨S, hS, _, ht⟩ := exists_dispersion_subset (interior_eq_empty_iff_dense_compl.mp hA)
  exact fun t h ↦ ht t fun _ hx hs ↦ hS hs (h hx)

omit [SecondCountableTopology X] in
/-- Every dense set in a nontrivial biconnected CDH Polish space contains a
countable closed separator. -/
theorem exists_closedSeparator_subset [PolishSpace X] [Nontrivial X] [BiconnectedSpace X]
    {D : Set X} (hD : Dense D) : ∃ S ⊆ D, ClosedSeparator S ∧ S.Countable := by
  obtain ⟨S, ⟨hs, U, V, hu, hv, hd, hU, hV, heq⟩, hc⟩ :=
    exists_countable_closedSeparator_of_polishSpace_biconnected (X := X)
  obtain ⟨e, he⟩ := exists_image_subset hc hD
  refine ⟨e '' S, he, ⟨e.isClosedMap S hs, e '' U, e '' V, e.isOpenMap U hu,
    e.isOpenMap V hv,
    hd.image e.injective.injOn subset_union_left subset_union_right,
    hU.image _, hV.image _, ?_⟩, hc.image _⟩
  rw [← image_union, heq, e.image_eq_preimage_symm, e.image_eq_preimage_symm, preimage_compl]

/-- For a monotone closed-valued operator commuting with homeomorphisms, one can
shrink an open neighbourhood so its value lies inside the interior of the old value. -/
theorem exists_open_image_subset_interior [BaireSpace X] (F : Set X → Set X)
    (hm : Monotone F) (hc : ∀ U, IsClosed (F U))
    (he : ∀ (e : X ≃ₜ X) U, e '' F U = F (e '' U))
    {W : Set X} {x : X} (hw : W ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ F V ⊆ interior (F W) := by
  classical
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis X
  have := hB.to_subtype
  by_contra! hn
  let I := {U : B // x ∈ U.val ∧ U.val ⊆ W}
  choose p hp hbad using fun U : I ↦
    not_subset.mp (hn U.val.val (hb.isOpen U.val.property) U.property.1 U.property.2)
  have hd : Dense (⋂ U : B, (frontier (F U.val))ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      fun U ↦ interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc U.val))
  obtain ⟨e, havoid⟩ := exists_image_subset (countable_range p) hd
  obtain ⟨A, hA, hxa, haw⟩ := hb.mem_nhds_iff.mp (e.isOpenMap.image_mem_nhds hw)
  obtain ⟨V, hV, hxv, hv⟩ := hb.mem_nhds_iff.mp
    (Filter.inter_mem hw
      (e.continuous.continuousAt.preimage_mem_nhds ((hb.isOpen hA).mem_nhds hxa)))
  let i : I := ⟨⟨V, hV⟩, hxv, fun _ h ↦ (hv h).1⟩
  have hmem : e (p i) ∈ F A := by
    apply hm (show e '' V ⊆ A from image_subset_iff.mpr fun _ h ↦ (hv h).2)
    rw [← he]
    exact mem_image_of_mem e (hp i)
  have hnot := mem_iInter.mp (havoid (mem_image_of_mem e (mem_range_self i))) ⟨A, hA⟩
  have hi : e (p i) ∈ interior (F A) := by
    by_contra h
    exact hnot ⟨subset_closure hmem, h⟩
  have hfin := interior_mono (hm haw) hi
  rw [← he, ← e.image_interior, e.injective.mem_set_image] at hfin
  exact hbad i hfin

end TopologyByExample.CountableDenseHomogeneousSpace

end
end _Consolidated_006

-- Source: TopologyByExample.Theorems.ExtensionBiconnected
section _Consolidated_007

/-!
# Biconnectedness and open extensions

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/
@[expose] public section
open Set Topology
namespace TopologyByExample.OpenExtension

/-- A connected space whose open extension is biconnected is biconnected. -/
theorem biconnectedSpace_of_openExtension {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [BiconnectedSpace (OpenExtension X)] : BiconnectedSpace X where
  partition_subsingleton s t hs ht hd hu := by
    by_cases hte : t = ∅
    · exact Or.inr (hte ▸ subsingleton_empty)
    have htn : t.Nonempty := Set.ne_empty_iff_nonempty.mp hte
    have hA : IsPreconnected (some '' s : Set (OpenExtension X)) :=
      hs.image _ continuous_some.continuousOn
    have hB : IsPreconnected (insert point (some '' t) : Set (OpenExtension X)) := by
      apply (ht.image _ continuous_some.continuousOn).subset_closure (subset_insert _ _)
      exact insert_subset (point_mem_closure (htn.image some)) subset_closure
    have hdis : Disjoint (some '' s : Set (OpenExtension X)) (insert point (some '' t)) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨x, hx, rfl⟩ hz
      rcases hz with hz | ⟨y, hy, he⟩
      · exact some_ne_point x hz
      · exact Set.disjoint_left.mp hd hx (some_injective he ▸ hy)
    have hcover : (some '' s ∪ insert point (some '' t) : Set (OpenExtension X)) = univ := by
      apply eq_univ_of_forall
      intro z
      induction z using OpenExtension.rec with
      | point => exact Or.inr (mem_insert _ _)
      | coe x =>
        have hx : x ∈ s ∪ t := hu ▸ mem_univ x
        exact hx.elim (fun h ↦ Or.inl ⟨x, h, rfl⟩)
          (fun h ↦ Or.inr (mem_insert_of_mem _ ⟨x, h, rfl⟩))
    rcases BiconnectedSpace.partition_subsingleton _ _ hA hB hdis hcover with h | h
    · exact Or.inl fun x hx y hy ↦ some_injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    · exact Or.inr fun x hx y hy ↦ some_injective
        (h (mem_insert_of_mem _ ⟨x, hx, rfl⟩) (mem_insert_of_mem _ ⟨y, hy, rfl⟩))

end TopologyByExample.OpenExtension

end
end _Consolidated_007

-- Source: TopologyByExample.Theorems.IrrationalSlopeBiconnected
section _Consolidated_008

/-!
# Connected sets confined to disjoint intervals of the irrational-slope axis

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.IrrationalSlope

/-- Points whose two projections lie strictly between fixed endpoints. -/
def overInterval (a b : ℝ) : Set IrrationalSlope := {p | a < p.proj false ∧ p.proj true < b}

/-- Confining both projections to the open interval defines an open subset. -/
theorem isOpen_overInterval (a b : ℝ) : IsOpen (overInterval a b) := by
  intro p hp
  let r := min (p.proj false - a) (b - p.proj true)
  have hr : 0 < r := lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)
  refine ⟨r, hr, ?_⟩
  rintro q (rfl | ⟨hy, i, hi⟩)
  · exact hp
  have hL : p.proj false ≤ p.proj i := by cases i <;> simp [p.proj_false_le_proj_true]
  have hR : p.proj i ≤ p.proj true := by cases i <;> simp [p.proj_false_le_proj_true]
  obtain ⟨hl, hu⟩ := abs_lt.mp hi
  change a < q.proj false ∧ q.proj true < b
  rw [proj_of_y_eq_zero hy, proj_of_y_eq_zero hy]
  constructor <;> linarith [min_le_left (p.proj false - a) (b - p.proj true),
    min_le_right (p.proj false - a) (b - p.proj true)]

/-- The points whose two projections belong to a given open interval form a connected set. -/
theorem isPreconnected_overInterval (a b : ℝ) : IsPreconnected (overInterval a b) := by
  apply isPreconnected_iff_preconnectedSpace.mpr
  apply preconnectedSpace_of_closure_inter_closure
  intro U V hU hV hUn hVn
  let s := overInterval a b
  have ho := (isOpen_overInterval a b).isOpenEmbedding_subtypeVal.isOpenMap
  obtain ⟨p, hp⟩ := hUn
  obtain ⟨p', hp'⟩ := hVn
  obtain ⟨ε, hε, heU⟩ := ho _ hU p.val (mem_image_of_mem _ hp)
  obtain ⟨δ, hδ, hdV⟩ := ho _ hV p'.val (mem_image_of_mem _ hp')
  let α := p.val.proj false
  let β := p'.val.proj false
  have haα : a < α := p.property.1
  have hbα : α < b := p.val.proj_false_le_proj_true.trans_lt p.property.2
  have haβ : a < β := p'.property.1
  have hbβ : β < b := p'.val.proj_false_le_proj_true.trans_lt p'.property.2
  let r := min (min ε δ) (min (min α β - a) (b - max α β))
  have hr : 0 < r := lt_min (lt_min hε hδ)
    (lt_min (sub_pos.mpr (lt_min haα haβ)) (sub_pos.mpr (max_lt hbα hbβ)))
  obtain ⟨q, hq₀, hq₁⟩ := exists_proj_near (min_le_max (a := α) (b := β)) hr
  have hqs : q ∈ s := by
    obtain ⟨hl, _⟩ := abs_lt.mp hq₀
    obtain ⟨_, hu⟩ := abs_lt.mp hq₁
    constructor
    · linarith [(min_le_right _ _ : r ≤ _).trans (min_le_left _ _)]
    · linarith [(min_le_right _ _ : r ≤ _).trans (min_le_right _ _)]
  refine ⟨⟨q, hqs⟩, ?_⟩
  have hru : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrv : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  rw [mem_inter_iff, closure_subtype, closure_subtype]
  rcases le_total α β with h | h
  · rw [min_eq_left h] at hq₀
    rw [max_eq_right h] at hq₁
    exact ⟨closure_mono heU (mem_closure_nhd (hq₀.trans_le hru)),
      closure_mono hdV (mem_closure_nhd (hq₁.trans_le hrv))⟩
  · rw [min_eq_right h] at hq₀
    rw [max_eq_left h] at hq₁
    exact ⟨closure_mono heU (mem_closure_nhd (hq₁.trans_le hru)),
      closure_mono hdV (mem_closure_nhd (hq₀.trans_le hrv))⟩

/-- The regions over two disjoint intervals obstruct biconnectedness. -/
theorem not_biconnected : ¬ BiconnectedSpace IrrationalSlope := by
  intro _
  have hd : Disjoint (overInterval 0 3) (overInterval 3 6) := by
    apply Set.disjoint_left.mpr
    intro p h₁ h₂
    exact (p.proj_false_le_proj_true.trans_lt h₁.2).not_gt h₂.1
  have hsub := BiconnectedSpace.subsingleton_or_subsingleton
    (isPreconnected_overInterval 0 3) (isPreconnected_overInterval 3 6) hd
  have haxis {a b : ℝ} {q : ℚ} (h₁ : a < q) (h₂ : (q : ℝ) < b) :
      mk q 0 le_rfl ∈ overInterval a b := by
    change a < (mk q 0 le_rfl).proj false ∧ (mk q 0 le_rfl).proj true < b
    simpa only [proj, x_mk, y_mk, Rat.cast_zero, zero_div, sub_zero, add_zero] using And.intro h₁ h₂
  rcases hsub with h | h
  · have he := congrArg x (h (haxis (q := 1) (by norm_num) (by norm_num))
      (haxis (q := 2) (by norm_num) (by norm_num)))
    norm_num at he
  · have he := congrArg x (h (haxis (q := 4) (by norm_num) (by norm_num))
      (haxis (q := 5) (by norm_num) (by norm_num)))
    norm_num at he

end TopologyByExample.IrrationalSlope

end
end _Consolidated_008

-- Source: TopologyByExample.Theorems.PolishCdhDispersion
section _Consolidated_009

/-!
# Countable dense homogeneity and countable dispersion sets

A countable dispersion set can be moved off any closed set with empty interior
in a separable countable dense homogeneous space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace

namespace TopologyByExample.PolishSpaces

variable {X : Type*} [TopologicalSpace X] [SeparableSpace X] [CountableDenseHomogeneousSpace X]
  [HasCountableDispersionSet X]

/-- Every closed set with empty interior in a separable countable dense homogeneous
space with a countable dispersion set is totally disconnected. -/
theorem totallyDisconnected_of_isClosed_interior_eq_empty {K : Set X} (hK : IsClosed K)
    (hKi : interior K = ∅) : IsTotallyDisconnected K := by
  obtain ⟨S, hc, hd⟩ := SeparableSpace.exists_countable_dense (α := X)
  obtain ⟨D, hDc, hDt⟩ := HasCountableDispersionSet.exists_set (X := X)
  have hKd : Dense Kᶜ := by rw [dense_iff_closure_eq, closure_compl, hKi, compl_empty]
  obtain ⟨e, he⟩ := CountableDenseHomogeneousSpace.out (D ∪ S) (S ∩ Kᶜ)
    (hDc.union hc) (hd.mono subset_union_right) (hc.mono inter_subset_left)
    (hd.inter_of_isOpen_right hKd hK.isOpen_compl)
  have ht := e.isEmbedding.isTotallyDisconnected_image.mpr hDt
  intro t htk
  refine ht t fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  intro h
  have hx' : x ∈ S ∩ Kᶜ := by
    rw [← he]
    exact ⟨e.symm x, Or.inl h, e.apply_symm_apply x⟩
  exact hx'.2 (htk hx)

/-- In a nowhere locally compact separable Hausdorff CDH space, a countable dispersion
set forces punctiformity. -/
theorem punctiform_of_cdh_countableDispersionSet [T2Space X] [NowhereLocallyCompactSpace X] :
    PunctiformSpace X where
  out K hK hconn := totallyDisconnected_of_isClosed_interior_eq_empty hK.isClosed
    (NowhereLocallyCompactSpace.out K hK) K Subset.rfl hconn

end TopologyByExample.PolishSpaces

end
end _Consolidated_009

-- Source: TopologyByExample.Theorems.PolishCdhPunctiform
section _Consolidated_010

/-!
# Orbits of Polish CDH spaces with countable dispersion sets

The clopen orbits of a Polish countable dense homogeneous space inherit any
countable dispersion set by restriction. An orbit containing a nondegenerate
continuum must then be locally connected.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.PolishSpaces

open CdhLocallyCompact

variable {X : Type*} [TopologicalSpace X]

/-- A countable dispersion set restricts to each subspace. -/
theorem hasCountableDispersionSet_subspace [HasCountableDispersionSet X] (S : Set X) :
    HasCountableDispersionSet S := by
  obtain ⟨D, hd, ht⟩ := HasCountableDispersionSet.exists_set (X := X)
  refine ⟨Subtype.val ⁻¹' D, hd.preimage Subtype.val_injective, fun t hsub hc x hx y hy ↦ ?_⟩
  exact Subtype.ext (ht _ (image_subset_iff.mpr hsub)
    (hc.image Subtype.val continuous_subtypeVal.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

/-- In a totally path disconnected Polish CDH space a countable dispersion set
forces punctiformity. -/
theorem punctiform_of_polish_cdh_cds_tpd [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [CountableDenseHomogeneousSpace X] [HasCountableDispersionSet X]
    [TotallyPathDisconnectedSpace X] : PunctiformSpace X := by
  let _ := upgradeIsCompletelyMetrizable X
  refine ⟨fun K hk hc x hx y hy ↦ ?_⟩
  obtain ⟨ho, hhom, _⟩ := (CdhOrbits.decomposition X).2 x
  have hsub := hc.subset_isClopen ho ⟨x, hx, mem_orbit_self x⟩
  have hp : PunctiformSpace (orbit x) := by
    by_contra hn
    have : IsCompletelyMetrizableSpace (orbit x) := ho.isClosed.isCompletelyMetrizableSpace
    have := hasCountableDispersionSet_subspace (orbit x)
    have : TotallyPathDisconnectedSpace (orbit x) :=
      TotallyPathDisconnectedSpace.of_injective Subtype.val_injective continuous_subtypeVal
    have := locallyConnected_of_homogeneous_cds_not_punctiform hn
    have : DiscreteTopology (orbit x) :=
      locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete
    exact hn totallyDisconnected_punctiform
  let T := (Subtype.val : orbit x → X) ⁻¹' K
  have he : Subtype.val '' T = K := image_preimage_eq_of_subset (by
    rwa [Subtype.range_val])
  have htk : IsCompact T := IsInducing.subtypeVal.isCompact_iff.mpr (he.symm ▸ hk)
  have htc : IsPreconnected T := IsInducing.subtypeVal.isPreconnected_image.mp (he.symm ▸ hc)
  exact congrArg Subtype.val (hp.out T htk htc (x := ⟨x, hsub hx⟩) hx (y := ⟨y, hsub hy⟩) hy)

/-- A locally connected Polish CDH space with a countable dispersion set is locally compact. -/
theorem locallyCompact_of_polish_cdh_cds_locallyConnected [IsCompletelyMetrizableSpace X]
    [SeparableSpace X] [CountableDenseHomogeneousSpace X] [HasCountableDispersionSet X]
    [LocallyConnectedSpace X] : LocallyCompactSpace X := by
  let _ := upgradeIsCompletelyMetrizable X
  have : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨ho, hhom, hcdh⟩ := (CdhOrbits.decomposition X).2 x
    have : LocallyCompactSpace (orbit x) := by
      by_contra hn
      have := homogeneous_t2_not_locallyCompact_nowhereLocallyCompact hn
      have := hasCountableDispersionSet_subspace (orbit x)
      have : PunctiformSpace (orbit x) := punctiform_of_cdh_countableDispersionSet
      have : TotallyPathDisconnectedSpace (orbit x) := punctiform_totallyPathDisconnected
      have : IsCompletelyMetrizableSpace (orbit x) := ho.isClosed.isCompletelyMetrizableSpace
      have := ho.isOpen.locallyConnectedSpace
      have : DiscreteTopology (orbit x) :=
        locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete
      exact hn inferInstance
    obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds (⟨x, mem_orbit_self x⟩ : orbit x)
    exact ⟨Subtype.val '' K, hk.image continuous_subtypeVal,
      ho.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx⟩
  infer_instance

end TopologyByExample.PolishSpaces

end
end _Consolidated_010

-- Source: TopologyByExample.Theorems.PolishLocalCut
section _Consolidated_011

/-!
# Local cut points from a countable dispersion set

Deleting the dispersion set disconnects an open component. The closures of the
two sides meet in a nonempty countable closed set. An isolated point of this
intersection separates a sufficiently small connected open neighbourhood.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample.PolishSpaces

variable {X : Type*} [TopologicalSpace X]

private theorem dense_compl_of_countable_nlc [T1Space X] [BaireSpace X]
    [NowhereLocallyCompactSpace X] {D : Set X} (hd : D.Countable) : Dense Dᶜ := by
  have := hd.to_subtype
  have h : Dense (⋂ x : D, ({x.val} : Set X)ᶜ) := by
    refine dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) fun x ↦ ?_
    rw [← interior_eq_empty_iff_dense_compl]
    exact NowhereLocallyCompactSpace.out _ isCompact_singleton
  refine h.mono fun x hx hxd ↦ ?_
  have hm : x ∈ ({x} : Set X)ᶜ := mem_iInter.mp hx (⟨x, hxd⟩ : D)
  exact hm rfl

private theorem isolate_on_countable_closed [IsCompletelyMetrizableSpace X]
    {B : Set X} (hb : IsClosed B) (hc : B.Countable) (hne : B.Nonempty) :
    ∃ x ∈ B, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ B ⊆ {x} := by
  have := hc.to_subtype
  have := hne.to_subtype
  have := hb.isCompletelyMetrizableSpace
  have h : HasIsolatedPoint B :=
    hasIsolatedPoint_of_countable_of_not_isMeagre_univ not_isMeagre_univ_of_baireSpace
  obtain ⟨x, hx⟩ := h.exists_isOpen_singleton
  obtain ⟨W, ho, he⟩ := isOpen_induced_iff.mp hx
  refine ⟨x, x.property, W, ho, ?_, ?_⟩
  · exact show x ∈ Subtype.val ⁻¹' W from he.symm ▸ mem_singleton x
  · rintro y ⟨hy, hyB⟩
    have hz : (⟨y, hyB⟩ : B) ∈ Subtype.val ⁻¹' W := hy
    rw [he] at hz
    exact congrArg Subtype.val (mem_singleton_iff.mp hz)

/-- A nonempty locally connected, completely metrizable, nowhere locally compact
space with a countable dispersion set has a local cut point. -/
theorem exists_local_cut_of_cds [IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X]
    [HasCountableDispersionSet X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    ∃ (V : Set X) (x : X), IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ ¬ IsPreconnected (V \ {x}) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨D, hd, ht⟩ := HasCountableDispersionSet.exists_set (X := X)
  let U := connectedComponent p
  have hu : IsClopen U := isClopen_connectedComponent
  have hp : p ∈ U := mem_connectedComponent
  let E := U ∩ Dᶜ
  have he : U ⊆ closure E := (dense_compl_of_countable_nlc hd).open_subset_closure_inter hu.isOpen
  have hn : ¬ IsPreconnected E := by
    intro h
    have hsub : U.Subsingleton := fun _ ha _ hb ↦
      (ht E inter_subset_right h).closure (he ha) (he hb)
    exact (NowhereLocallyCompactSpace.out U hsub.isCompact ▸
      (hu.isOpen.interior_eq.symm ▸ hp : p ∈ interior U) : p ∈ (∅ : Set X))
  simp only [isPreconnected_closed_iff, not_forall] at hn
  obtain ⟨A, C, ha, hc, hac, hpa, hpc, hdis⟩ := hn
  let P := E ∩ A
  let Q := E ∩ C
  have hcov : U ⊆ closure P ∪ closure Q := by
    rw [← closure_union]
    refine he.trans (closure_mono fun x hx ↦ ?_)
    exact (hac hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
  let B := U ∩ (closure P ∩ closure Q)
  have hne : B.Nonempty := by
    have hconn : IsPreconnected U := isPreconnected_connectedComponent
    apply isPreconnected_closed_iff.mp hconn
      _ _ isClosed_closure isClosed_closure hcov
    · obtain ⟨a, he', ha'⟩ := hpa
      exact ⟨a, he'.1, subset_closure ⟨he', ha'⟩⟩
    · obtain ⟨c, he', hc'⟩ := hpc
      exact ⟨c, he'.1, subset_closure ⟨he', hc'⟩⟩
  have hb : IsClosed B := hu.isClosed.inter (isClosed_closure.inter isClosed_closure)
  have hsubD : B ⊆ D := by
    refine fun x hx ↦ by_contra fun h ↦ hdis ⟨x, ⟨hx.1, h⟩, ?_, ?_⟩
    · exact closure_minimal (show P ⊆ A from inter_subset_right) ha hx.2.1
    · exact closure_minimal (show Q ⊆ C from inter_subset_right) hc hx.2.2
  obtain ⟨x, hx, W, hw, hxw, hwB⟩ := isolate_on_countable_closed hb (hd.mono hsubD) hne
  obtain ⟨V, hv, ho, hxv, hconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X› x
      (W ∩ U) ((hw.inter hu.isOpen).mem_nhds ⟨hxw, hx.1⟩)
  refine ⟨V, x, ho, hconn, hxv, fun h ↦ ?_⟩
  have hmeet {R : Set X} (hr : R ⊆ E) (hxr : x ∈ closure R) :
      ((V \ {x}) ∩ closure R).Nonempty := by
    obtain ⟨y, hyv, hyr⟩ := mem_closure_iff.mp hxr V ho hxv
    refine ⟨y, ⟨hyv, ?_⟩, subset_closure hyr⟩
    rintro rfl
    exact (hr hyr).2 (hsubD hx)
  obtain ⟨y, hy, hp', hq'⟩ := isPreconnected_closed_iff.mp h _ _
    isClosed_closure isClosed_closure (fun y hy ↦ hcov (hv hy.1).2)
    (hmeet (show P ⊆ E from inter_subset_left) hx.2.1)
    (hmeet (show Q ⊆ E from inter_subset_left) hx.2.2)
  exact hy.2 (hwB ⟨(hv hy.1).1, (hv hy.1).2, hp', hq'⟩)

end TopologyByExample.PolishSpaces

end
end _Consolidated_011

-- Source: TopologyByExample.Theorems.PolishCutCover
section _Consolidated_012

/-!
# A countable path cover of local cut points

In each member of a countable basis, choose a path for every pair of points
of a fixed countable dense set that can be joined there. Every local cut point
lies on one of these paths.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.PolishSpaces

variable {X : Type*} [TopologicalSpace X]

private theorem meets_side [T1Space X] {V W A B : Set X} {x : X}
    (hv : IsPreconnected V) (hx : x ∈ V) (hw : IsOpen W) (hxw : x ∈ W)
    (ha : IsOpen A) (hb : IsOpen B) (hcov : V \ {x} ⊆ A ∪ B)
    (hne : ((V \ {x}) ∩ A).Nonempty) (hdis : ¬ ((V \ {x}) ∩ (A ∩ B)).Nonempty) :
    ((W \ {x}) ∩ A).Nonempty := by
  obtain ⟨a, ⟨hav, hax⟩, haa⟩ := hne
  have hsub : V ⊆ (A \ {x}) ∪ (B ∪ W) := by
    intro z hz
    by_cases he : z = x
    · exact Or.inr (Or.inr (he.symm ▸ hxw))
    rcases hcov ⟨hz, he⟩ with h | h
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr (Or.inl h)
  obtain ⟨z, hzv, ⟨hza, hzx⟩, hz⟩ := hv _ _ (ha.sdiff isClosed_singleton) (hb.union hw)
    hsub ⟨a, hav, haa, hax⟩ ⟨x, hx, Or.inr hxw⟩
  rcases hz with hzb | hzw
  · exact (hdis ⟨z, ⟨hzv, hzx⟩, hza, hzb⟩).elim
  · exact ⟨z, ⟨hzw, hzx⟩, hza⟩

/-- A locally connected Polish space in which every point disconnects some
connected open neighbourhood is σ-compact. -/
theorem sigmaCompact_of_locallyConnected_localCut [IsCompletelyMetrizableSpace X]
    [SeparableSpace X] [LocallyConnectedSpace X]
    (hcut : ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧
      ¬ IsPreconnected (V \ {x})) : SigmaCompactSpace X := by
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense X
  let := upgradeIsCompletelyMetrizable X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨B, hb, _, hbase⟩ := exists_countable_basis X
  have := hd.to_subtype
  have := hb.to_subtype
  let I := {i : B × D × D // JoinedIn i.1.val i.2.1.val i.2.2.val}
  let K (i : I) : Set X := range i.property.somePath
  have hcomp := isSigmaCompact_iUnion_of_isCompact K
    (fun i ↦ isCompact_range i.property.somePath.continuous)
  suffices hcover : (⋃ i, K i) = univ by
    exact isSigmaCompact_univ_iff.mp (hcover ▸ hcomp)
  apply eq_univ_of_forall
  intro x
  obtain ⟨V, hv, hconn, hx, hnot⟩ := hcut x
  unfold IsPreconnected at hnot
  push Not at hnot
  obtain ⟨A, C, ha, hc, hcov, hna, hnc, hdis⟩ := hnot
  rw [← not_nonempty_iff_eq_empty] at hdis
  obtain ⟨U, hu, hxu, huv⟩ := hbase.exists_subset_of_mem_open hx hv
  have hw := (hbase.isOpen hu).pathComponentIn x
  have hxw := mem_pathComponentIn_self hxu
  have hw' := hw.sdiff (isClosed_singleton (x := x))
  obtain ⟨a, had, ⟨haw, _⟩, haa⟩ := hdense.exists_mem_open (hw'.inter ha)
    (meets_side hconn hx hw hxw ha hc hcov hna hdis)
  obtain ⟨c, hcd, ⟨hcw, _⟩, hcc⟩ := hdense.exists_mem_open (hw'.inter hc)
    (meets_side hconn hx hw hxw hc ha (by rwa [union_comm]) hnc
      (by rwa [inter_comm C A]))
  have hj : JoinedIn U a c := (show JoinedIn U x a from haw).symm.trans hcw
  let i : I := ⟨(⟨U, hu⟩, ⟨a, had⟩, ⟨c, hcd⟩), hj⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change x ∈ range hj.somePath
  by_contra hmiss
  have hsub : range hj.somePath ⊆ V \ {x} := by
    rintro _ ⟨t, rfl⟩
    exact ⟨huv (hj.somePath_mem t), fun e ↦ hmiss ⟨t, e⟩⟩
  obtain ⟨z, hz, hzac⟩ := isPreconnected_range hj.somePath.continuous A C ha hc
    (hsub.trans hcov) ⟨a, ⟨0, hj.somePath.source⟩, haa⟩ ⟨c, ⟨1, hj.somePath.target⟩, hcc⟩
  exact hdis ⟨z, hsub hz, hzac⟩

end TopologyByExample.PolishSpaces

end
end _Consolidated_012

-- Source: TopologyByExample.Theorems.PolishHomogeneousCut
section _Consolidated_013

/-!
# Local compactness from local cuts

In a homogeneous locally connected Polish space with a countable dispersion set,
failure of local compactness would force every point to be a local cut point.
Then a countable family of paths would cover the space, contradicting Baire category.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.PolishSpaces

/-- A homogeneous locally connected Polish space with a countable dispersion set
is locally compact. -/
theorem locallyCompact_of_homogeneous_locallyConnected_cds {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SeparableSpace X] [LocallyConnectedSpace X]
    [HomogeneousSpace X] [HasCountableDispersionSet X] :
    LocallyCompactSpace X := by
  cases isEmpty_or_nonempty X with
  | inl h => infer_instance
  | inr h =>
    by_contra hn
    have _ : NowhereLocallyCompactSpace X :=
      homogeneous_not_weaklyLocallyCompact_nowhereLocallyCompact (fun _ ↦ hn inferInstance)
    obtain ⟨V, x, ho, hc, hx, hcut⟩ := exists_local_cut_of_cds (X := X)
    apply hn
    have _ : SigmaCompactSpace X := by
      apply sigmaCompact_of_locallyConnected_localCut
      intro y
      obtain ⟨e, rfl⟩ := HomogeneousSpace.out x y
      refine ⟨e '' V, e.isOpenMap _ ho, hc.isPreconnected.image _ e.continuous.continuousOn,
        mem_image_of_mem _ hx, fun hpre ↦ hcut ?_⟩
      rw [← image_singleton, ← Set.image_sdiff e.injective] at hpre
      simpa only [
          Homeomorph.isPreconnected_image] using hpre.image e.symm e.symm.continuous.continuousOn
    exact homogeneous_sigmaCompact_t2_baire_locallyCompact

end TopologyByExample.PolishSpaces

end
end _Consolidated_013

-- Source: TopologyByExample.Theorems.T0BiconnectedNoDispersionObstructions
section _Consolidated_014

/-!
# Finiteness and complete normality of T₀ non-T₁ dispersion-free biconnected spaces

This file proves that if a T₀, non-T₁, biconnected space without a dispersion point is either
locally connected or path connected, then it has at most three points and is therefore finite
and completely normal.

The core argument observes that a non-T₁ pair `a ≠ b` with `b ∈ closure {a}` makes `{a, b}` a
nondegenerate connected set, forcing `{a, b}ᶜ` to be totally disconnected. Either local
connectedness or path connectedness forces every point `x ∉ {a, b}` to be specialization-adjacent
to `a` or `b`. If there were two distinct points `c, d ∉ {a, b}`, biconnectedness would force
every `x ∉ {a, b}` to be adjacent only to one endpoint `p ∈ {a, b}`, making `Y = {p}ᶜ` connected
with at least three points while every `Y \ {y}` is totally disconnected — impossible by splitting
`Y \ {q}` into two separated sets and adjoining `q` to the side avoiding a third point.

## Main statements

* `TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_locallyConnected`
* `TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_locallyConnected`
* `TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_pathConnected`
* `TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_pathConnected`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace unitInterval

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Symmetric specialization adjacency: `x` and `y` are comparable in the specialization
preorder. -/
private def SpecAdj (x y : X) : Prop :=
  y ∈ closure ({x} : Set X) ∨ x ∈ closure ({y} : Set X)

omit [TopologicalSpace X] in
private theorem not_subsingleton_pair {u v : X} (h : u ≠ v) : ¬ ({u, v} : Set X).Subsingleton :=
  fun hs ↦ h (hs (mem_insert u {v}) (Or.inr (mem_singleton v)))

private theorem isPreconnected_pair_of_specAdj {x y : X} (h : SpecAdj x y) :
    IsPreconnected ({x, y} : Set X) := by
  rcases h with hxy | hyx
  · refine (isPreconnected_singleton (x := x)).subset_closure (by simp) ?_
    exact insert_subset (subset_closure (mem_singleton x)) (singleton_subset_iff.mpr hxy)
  · rw [pair_comm]
    refine (isPreconnected_singleton (x := y)).subset_closure (by simp) ?_
    exact insert_subset (subset_closure (mem_singleton y)) (singleton_subset_iff.mpr hyx)

/-- If `Y` is preconnected and `Y \ {q}` splits into two separated subsets `U` and `V` that are
relatively closed in `Y \ {q}`, then `insert q U` is preconnected. -/
private theorem isPreconnected_insert_of_separated_compl {Y U V : Set X} {q : X}
    (hY : IsPreconnected Y) (hq : q ∈ Y)
    (hUsub : U ⊆ Y \ {q}) (hVsub : V ⊆ Y \ {q})
    (hUcl : ∀ x ∈ Y \ {q}, x ∈ closure U → x ∈ U)
    (hVcl : ∀ x ∈ Y \ {q}, x ∈ closure V → x ∈ V)
    (hdis : Disjoint U V) (hcov : U ∪ V = Y \ {q}) :
    IsPreconnected (insert q U) := by
  intro A B hA hB hsub hA_ne hB_ne
  have hqAB : q ∈ A ∨ q ∈ B := hsub (mem_insert q U)
  have main : ∀ {A' B' : Set X}, IsOpen A' → IsOpen B' → insert q U ⊆ A' ∪ B' →
      q ∈ A' → ((insert q U) ∩ B').Nonempty → ((insert q U) ∩ (A' ∩ B')).Nonempty := by
    intro A' B' hA' hB' hsub' hqA' hB'_ne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclF : closure (U ∩ B') ∩ Y ⊆ U ∩ B' := by
      intro x ⟨hxcl, hxY⟩
      have hx_notA' : x ∉ A' := by
        intro hxA'
        obtain ⟨z, hzA', hzU, hzB'⟩ := mem_closure_iff.mp hxcl A' hA' hxA'
        exact (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨Or.inr hzU, hzA', hzB'⟩
      have hxq : x ≠ q := fun h ↦ hx_notA' (h ▸ hqA')
      have hxU : x ∈ U := hUcl x ⟨hxY, hxq⟩ (closure_mono inter_subset_left hxcl)
      have hxB' : x ∈ B' := (hsub' (Or.inr hxU)).resolve_left hx_notA'
      exact ⟨hxU, hxB'⟩
    let W1 : Set X := B' ∩ (closure V)ᶜ
    let W2 : Set X := (closure (U ∩ B'))ᶜ
    have hW1 : IsOpen W1 := hB'.inter isClosed_closure.isOpen_compl
    have hW2 : IsOpen W2 := isClosed_closure.isOpen_compl
    have hYcov : Y ⊆ W1 ∪ W2 := by
      intro x hxY
      by_cases hx : x ∈ closure (U ∩ B')
      · left
        have ⟨hxU, hxB'⟩ := hclF ⟨hx, hxY⟩
        refine ⟨hxB', fun hxVcl ↦ ?_⟩
        have hxV : x ∈ V := hVcl x (hUsub hxU) hxVcl
        exact Set.disjoint_left.mp hdis hxU hxV
      · exact Or.inr hx
    have hYW1 : (Y ∩ W1).Nonempty := by
      obtain ⟨z, hzins, hzB'⟩ := hB'_ne
      have hzq : z ≠ q := fun h ↦
        (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨hzins, h ▸ hqA', hzB'⟩
      have hzU : z ∈ U := by
        rcases hzins with rfl | hzU
        · exact (hzq rfl).elim
        · exact hzU
      have hzVcl : z ∉ closure V := fun hzVcl ↦
        Set.disjoint_left.mp hdis hzU (hVcl z (hUsub hzU) hzVcl)
      exact ⟨z, (hUsub hzU).1, hzB', hzVcl⟩
    have hYW2 : (Y ∩ W2).Nonempty := by
      refine ⟨q, hq, fun hqcl ↦ ?_⟩
      have ⟨hqU, _⟩ := hclF ⟨hqcl, hq⟩
      exact (hUsub hqU).2 rfl
    obtain ⟨w, hwY, ⟨hwB', hwVcl⟩, hw_notcl⟩ := hY W1 W2 hW1 hW2 hYcov hYW1 hYW2
    have hw_notUB' : w ∉ U ∩ B' := fun h ↦ hw_notcl (subset_closure h)
    have hw_notU : w ∉ U := fun h ↦ hw_notUB' ⟨h, hwB'⟩
    have hwq : w ≠ q := fun h ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp) w ⟨h ▸ mem_insert q U, h ▸ hqA', hwB'⟩
    have hwV : w ∈ V := by
      have : w ∈ U ∪ V := hcov.symm ▸ ⟨hwY, hwq⟩
      exact this.resolve_left hw_notU
    exact hwVcl (subset_closure hwV)
  rcases hqAB with hqA | hqB
  · exact main hA hB hsub hqA hB_ne
  · obtain ⟨w, hw, hwB, hwA⟩ := main hB hA (by simpa [union_comm] using hsub) hqB hA_ne
    exact ⟨w, hw, hwA, hwB⟩

/-- Core structural lemma: in a biconnected space without a dispersion point, if `a ≠ b` satisfy
`SpecAdj a b` and every `x ∉ {a, b}` satisfies `SpecAdj x a ∨ SpecAdj x b`, then `{a, b}ᶜ` has at
most one point (so `X` has at most three points). -/
private theorem compl_pair_subsingleton_of_forall_specAdj [BiconnectedSpace X]
    (hndisp : ¬ HasDispersionPoint X) {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b)
    (hall : ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b) :
    (({a, b} : Set X)ᶜ).Subsingleton := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    have hdis : Disjoint ({a, b} : Set X) s := disjoint_compl_right.mono_right hs_sub
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn hdis).resolve_left
      hab_notsub
  intro c hc d hd
  by_contra hcd
  have hno_cross : ∀ {u v : X}, u ∉ ({a, b} : Set X) → v ∉ ({a, b} : Set X) → u ≠ v →
      SpecAdj u a → SpecAdj v b → False := by
    intro u v hu hv huv hua hvb
    have hua_ne : u ≠ a := fun h ↦ hu (by simp [h])
    have hvb_ne : v ≠ b := fun h ↦ hv (by simp [h])
    have hdis : Disjoint ({u, a} : Set X) {v, b} := by
      rw [Set.disjoint_left]
      intro z hzu hzv
      rcases hzu with rfl | rfl <;> rcases hzv with heq | heq
      · exact huv heq
      · exact hu (by simp [heq])
      · exact hv (by simp [heq.symm])
      · exact hab heq
    exact (BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_pair_of_specAdj hua) (isPreconnected_pair_of_specAdj hvb) hdis).elim
      (not_subsingleton_pair hua_ne) (not_subsingleton_pair hvb_ne)
  have hstar : ∃ p q : X, ({p, q} : Set X) = {a, b} ∧ p ≠ q ∧
      ∀ x : X, x ∉ ({p, q} : Set X) → SpecAdj x p := by
    rcases hall c hc with hca_adj | hcb_adj
    · refine ⟨a, b, rfl, hab, fun x hx ↦ (hall x hx).resolve_right fun hxb_adj ↦ ?_⟩
      by_cases hxc : x = c
      · subst hxc
        rcases hall d hd with hda_adj | hdb_adj
        · exact hno_cross hd hc (Ne.symm hcd) hda_adj hxb_adj
        · exact hno_cross hc hd hcd hca_adj hdb_adj
      · exact hno_cross hc hx (Ne.symm hxc) hca_adj hxb_adj
    · refine ⟨b, a, pair_comm b a, hab.symm, fun x hx ↦ ?_⟩
      rw [pair_comm] at hx
      exact (hall x hx).resolve_left fun hxa_adj ↦ by
        by_cases hxc : x = c
        · subst hxc
          rcases hall d hd with hda_adj | hdb_adj
          · exact hno_cross hd hc (Ne.symm hcd) hda_adj hcb_adj
          · exact hno_cross hc hd hcd hxa_adj hdb_adj
        · exact hno_cross hx hc hxc hxa_adj hcb_adj
  obtain ⟨p, q, hpq_eq, hpq, hstar_p⟩ := hstar
  have htd_pq : IsTotallyDisconnected (({p, q} : Set X)ᶜ) := hpq_eq ▸ htd_ab
  have hcpq : c ∉ ({p, q} : Set X) := hpq_eq ▸ hc
  have hdpq : d ∉ ({p, q} : Set X) := hpq_eq ▸ hd
  have hcp : c ≠ p := fun h ↦ hcpq (by simp [h])
  have hcq : c ≠ q := fun h ↦ hcpq (by simp [h])
  have hdp : d ≠ p := fun h ↦ hdpq (by simp [h])
  have hdq : d ≠ q := fun h ↦ hdpq (by simp [h])
  have hnot_td_p : ¬ IsTotallyDisconnected ({p}ᶜ : Set X) := fun h ↦
    hndisp ⟨⟨p, h⟩⟩
  rw [IsTotallyDisconnected] at hnot_td_p
  push Not at hnot_td_p
  obtain ⟨C, hC_sub, hC_conn, hC_nontriv⟩ := hnot_td_p
  have hC_notsub : ¬ C.Subsingleton := hC_nontriv.not_subsingleton
  have hC_eq : C = {p}ᶜ := by
    apply Set.Subset.antisymm hC_sub
    intro x hx
    have hxp : x ≠ p := hx
    by_cases hxq : x = q
    · subst hxq
      by_contra hqC
      have hC_sub' : C ⊆ ({p, x} : Set X)ᶜ := by
        intro z hzC hzpq
        rcases hzpq with rfl | rfl
        · exact hC_sub hzC rfl
        · exact hqC hzC
      exact hC_notsub (htd_pq C hC_sub' hC_conn)
    · have hxpq : x ∉ ({p, q} : Set X) := by
        intro h
        rcases h with rfl | rfl
        · exact hxp rfl
        · exact hxq rfl
      by_contra hxC
      have hdis : Disjoint ({x, p} : Set X) C := by
        rw [Set.disjoint_left]
        intro z hzp hzC
        rcases hzp with rfl | rfl
        · exact hxC hzC
        · exact hC_sub hzC rfl
      exact (BiconnectedSpace.subsingleton_or_subsingleton
        (isPreconnected_pair_of_specAdj (hstar_p x hxpq)) hC_conn hdis).elim
        (not_subsingleton_pair hxp) hC_notsub
  have hY_conn : IsPreconnected ({p}ᶜ : Set X) := hC_eq ▸ hC_conn
  have htd_c : IsTotallyDisconnected (({p}ᶜ : Set X) \ {c}) := by
    intro s hs_sub hs_conn
    have hdis : Disjoint ({c, p} : Set X) s := by
      rw [Set.disjoint_left]
      intro z hzp hzs
      rcases hzp with rfl | rfl
      · exact (hs_sub hzs).2 rfl
      · exact (hs_sub hzs).1 rfl
    exact (BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_pair_of_specAdj (hstar_p c hcpq)) hs_conn hdis).resolve_left
      (not_subsingleton_pair hcp)
  have hYq_not_conn : ¬ IsPreconnected (({p}ᶜ : Set X) \ {q}) := by
    intro hconn
    have hsub : (({p}ᶜ : Set X) \ {q}) ⊆ ({p, q} : Set X)ᶜ := by
      intro z ⟨hzp, hzq⟩ hzpq
      rcases hzpq with rfl | rfl
      · exact hzp rfl
      · exact hzq rfl
    exact hcd (htd_pq _ hsub hconn ⟨hcp, hcq⟩ ⟨hdp, hdq⟩)
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hYq_not_conn
  push Not at hYq_not_conn
  obtain ⟨F₁, F₂, hF₁, hF₂, hcov, hFdis, hnotF₂, hnotF₁⟩ := hYq_not_conn
  let U : Set X := (({p}ᶜ : Set X) \ {q}) ∩ F₁
  let V : Set X := (({p}ᶜ : Set X) \ {q}) ∩ F₂
  have hUsub : U ⊆ ({p}ᶜ : Set X) \ {q} := inter_subset_left
  have hVsub : V ⊆ ({p}ᶜ : Set X) \ {q} := inter_subset_left
  have hUV_dis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z ⟨hz, hz₁⟩ ⟨_, hz₂⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hFdis) z ⟨hz, hz₁, hz₂⟩
  have hUV_cov : U ∪ V = ({p}ᶜ : Set X) \ {q} := by
    ext z
    simp only [U, V, mem_union, mem_inter_iff]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases hcov hz with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hUcl : ∀ x ∈ ({p}ᶜ : Set X) \ {q}, x ∈ closure U → x ∈ U := fun x hx hcl ↦
    ⟨hx, hF₁.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hVcl : ∀ x ∈ ({p}ᶜ : Set X) \ {q}, x ∈ closure V → x ∈ V := fun x hx hcl ↦
    ⟨hx, hF₂.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨z, hz, hz_not2⟩ := Set.not_subset.mp hnotF₁
    exact ⟨z, hz, (hcov hz).resolve_right hz_not2⟩
  have hV_ne : V.Nonempty := by
    obtain ⟨z, hz, hz_not1⟩ := Set.not_subset.mp hnotF₂
    exact ⟨z, hz, (hcov hz).resolve_left hz_not1⟩
  have hqY : q ∈ ({p}ᶜ : Set X) := hpq.symm
  have hcYq : c ∈ ({p}ᶜ : Set X) \ {q} := ⟨hcp, hcq⟩
  have hqU_conn : IsPreconnected (insert q U) :=
    isPreconnected_insert_of_separated_compl hY_conn hqY hUsub hVsub hUcl hVcl hUV_dis hUV_cov
  have hqV_conn : IsPreconnected (insert q V) :=
    isPreconnected_insert_of_separated_compl hY_conn hqY hVsub hUsub hVcl hUcl hUV_dis.symm
      ((union_comm V U).trans hUV_cov)
  have hcUV : c ∈ U ∨ c ∈ V := by
    rw [← mem_union, hUV_cov]
    exact hcYq
  rcases hcUV with hcU | hcV
  · obtain ⟨v, hvV⟩ := hV_ne
    have hsub_c : insert q V ⊆ ({p}ᶜ : Set X) \ {c} := by
      intro z hz
      rcases hz with rfl | hzV
      · exact ⟨hqY, hcq.symm⟩
      · exact ⟨(hVsub hzV).1, fun h ↦ Set.disjoint_left.mp hUV_dis hcU (h ▸ hzV)⟩
    have hvq : v = q := htd_c _ hsub_c hqV_conn (Or.inr hvV) (mem_insert q V)
    exact (hVsub hvV).2 hvq
  · obtain ⟨u, huU⟩ := hU_ne
    have hsub_c : insert q U ⊆ ({p}ᶜ : Set X) \ {c} := by
      intro z hz
      rcases hz with rfl | hzU
      · exact ⟨hqY, hcq.symm⟩
      · exact ⟨(hUsub hzU).1, fun h ↦ Set.disjoint_left.mp hUV_dis (h ▸ hzU) hcV⟩
    have huq : u = q := htd_c _ hsub_c hqU_conn (Or.inr huU) (mem_insert q U)
    exact (hUsub huU).2 huq

/-- A biconnected space with at most three points and no dispersion point is completely
normal (in fact every pair of points is specialization-comparable). -/
private theorem completelyNormalSpace_of_compl_pair_subsingleton
    [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) {a b : X}
    (hsub : (({a, b} : Set X)ᶜ).Subsingleton) : CompletelyNormalSpace X := by
  refine ⟨fun A B hAB hBA ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hxA⟩
  · exact separatedNhds_iff_disjoint.mp
      ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hyB⟩
  · exact separatedNhds_iff_disjoint.mp
      ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty _⟩
  exfalso
  have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp hAB (h ▸ subset_closure hxA) hyB
  have hnot_yx : y ∉ closure ({x} : Set X) := fun h ↦
    Set.disjoint_left.mp hAB (closure_mono (singleton_subset_iff.mpr hxA) h) hyB
  have hnot_xy : x ∉ closure ({y} : Set X) := fun h ↦
    Set.disjoint_left.mp hBA hxA (closure_mono (singleton_subset_iff.mpr hyB) h)
  have htd_xy : IsTotallyDisconnected ({x, y} : Set X) := by
    intro s hs_sub hs_conn u hu v hv
    by_contra huv
    have hs_eq : s = {x, y} := by
      apply Set.Subset.antisymm hs_sub
      rcases hs_sub hu with hux | huy <;> rcases hs_sub hv with hvx | hvy
      · exact (huv (hux.trans hvx.symm)).elim
      · rw [← hux, ← hvy]
        exact insert_subset hu (singleton_subset_iff.mpr hv)
      · rw [← huy, ← hvx, pair_comm]
        exact insert_subset hu (singleton_subset_iff.mpr hv)
      · exact (huv (huy.trans hvy.symm)).elim
    rw [hs_eq] at hs_conn
    have hdis := hs_conn (closure ({y} : Set X))ᶜ (closure ({x} : Set X))ᶜ
      isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
      (by
        intro z hz
        rcases hz with rfl | rfl
        · exact Or.inl hnot_xy
        · exact Or.inr hnot_yx)
      ⟨x, by simp, hnot_xy⟩ ⟨y, by simp, hnot_yx⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hdis
    rcases hz with rfl | rfl
    · exact hz2 (subset_closure (mem_singleton z))
    · exact hz1 (subset_closure (mem_singleton z))
  have hcompl_sub : (({x, y} : Set X)ᶜ).Subsingleton := by
    have hfin_three : ∃ c : X, (univ : Set X) ⊆ {a, b, c} := by
      by_cases hne : (({a, b} : Set X)ᶜ).Nonempty
      · obtain ⟨c, hc⟩ := hne
        refine ⟨c, fun z _ ↦ ?_⟩
        by_cases hzab : z ∈ ({a, b} : Set X)
        · rcases hzab with rfl | rfl <;> simp
        · exact Or.inr (Or.inr (hsub hzab hc))
      · refine ⟨a, fun z _ ↦ ?_⟩
        by_contra hz
        exact hne ⟨z, fun h ↦ by rcases h with rfl | rfl <;> exact hz (by simp)⟩
    obtain ⟨c, hc_cov⟩ := hfin_three
    intro u hu v hv
    have hu3 : u = a ∨ u = b ∨ u = c := hc_cov (mem_univ u)
    have hv3 : v = a ∨ v = b ∨ v = c := hc_cov (mem_univ v)
    have hx3 : x = a ∨ x = b ∨ x = c := hc_cov (mem_univ x)
    have hy3 : y = a ∨ y = b ∨ y = c := hc_cov (mem_univ y)
    have hux : u ≠ x := fun h ↦ hu (by simp [h])
    have huy : u ≠ y := fun h ↦ hu (by simp [h])
    have hvx : v ≠ x := fun h ↦ hv (by simp [h])
    have hvy : v ≠ y := fun h ↦ hv (by simp [h])
    grind
  by_cases hne : (({x, y} : Set X)ᶜ).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hEq : ({z}ᶜ : Set X) = {x, y} := by
      ext w
      simp only [mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · intro hwz
        by_contra hwxy
        exact hwz (hcompl_sub hwxy hz)
      · rintro (rfl | rfl) h
        · exact hz (by simp [h])
        · exact hz (by simp [h])
    exact hndisp ⟨⟨z, hEq ▸ htd_xy⟩⟩
  · have hEq : ({x}ᶜ : Set X) = {y} := by
      ext w
      simp only [mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hwx
        by_contra hwy
        exact hne ⟨w, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
      · rintro rfl
        exact hxy.symm
    exact hndisp ⟨⟨x, hEq ▸ isTotallyDisconnected_singleton⟩⟩

omit [TopologicalSpace X] in
private theorem finite_of_compl_pair_subsingleton {a b : X}
    (hsub : (({a, b} : Set X)ᶜ).Subsingleton) : Finite X := by
  have huniv : (univ : Set X).Finite := by
    have hEq : (univ : Set X) = {a, b} ∪ ({a, b} : Set X)ᶜ := (union_compl_self _).symm
    rw [hEq]
    exact ((finite_singleton b).insert a).union hsub.finite
  exact Set.finite_univ_iff.mp huniv

private theorem exists_non_t1_pair (hnt1 : ¬ T1Space X) :
    ∃ a b : X, a ≠ b ∧ b ∈ closure ({a} : Set X) := by
  by_contra h
  push Not at h
  apply hnt1
  refine ⟨fun a ↦ ?_⟩
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro b hb
  by_contra hba
  exact h a b (Ne.symm hba) hb

private theorem forall_specAdj_of_locallyConnected [BiconnectedSpace X]
    [LocallyConnectedSpace X] {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b) :
    ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn
      (disjoint_compl_right.mono_right hs_sub)).resolve_left hab_notsub
  intro x hx
  by_cases hxa : x ∈ closure ({a} : Set X)
  · exact Or.inl (Or.inr hxa)
  by_cases hxb : x ∈ closure ({b} : Set X)
  · exact Or.inr (Or.inr hxb)
  let V : Set X := (closure ({a} : Set X) ∪ closure ({b} : Set X))ᶜ
  have hV_open : IsOpen V := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hxV : x ∈ V := fun h ↦ h.elim hxa hxb
  have hV_sub : V ⊆ ({a, b} : Set X)ᶜ := by
    intro z hz hzab
    rcases hzab with rfl | rfl
    · exact hz (Or.inl (subset_closure (mem_singleton z)))
    · exact hz (Or.inr (subset_closure (mem_singleton z)))
  have hcomp_eq : connectedComponentIn V x = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact htd_ab _ ((connectedComponentIn_subset V x).trans hV_sub)
        isPreconnected_connectedComponentIn hy (mem_connectedComponentIn hxV)
    · exact singleton_subset_iff.mpr (mem_connectedComponentIn hxV)
  have hx_open : IsOpen ({x} : Set X) := hcomp_eq ▸ hV_open.connectedComponentIn
  have hx_not_closed : ¬ IsClosed ({x} : Set X) := by
    intro hx_closed
    have huniv : ({x} : Set X) = univ :=
      IsClopen.eq_univ ⟨hx_closed, hx_open⟩ (singleton_nonempty x)
    have ha_mem : a ∈ ({x} : Set X) := huniv.symm ▸ mem_univ a
    exact hx (by simp [mem_singleton_iff.mp ha_mem])
  have hnot_sub : ¬ closure ({x} : Set X) ⊆ {x} := fun h ↦
    hx_not_closed (closure_eq_iff_isClosed.mp (Set.Subset.antisymm h subset_closure))
  obtain ⟨y, hy_cl, hyx⟩ := Set.not_subset.mp hnot_sub
  have hy_ab : y ∈ ({a, b} : Set X) := by
    by_contra hy_not
    have hpair_sub : ({x, y} : Set X) ⊆ ({a, b} : Set X)ᶜ := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy_not
    have hpair_conn : IsPreconnected ({x, y} : Set X) :=
      isPreconnected_pair_of_specAdj (Or.inl hy_cl)
    exact hyx (htd_ab _ hpair_sub hpair_conn (by simp) (by simp))
  rcases hy_ab with rfl | rfl
  · exact Or.inl (Or.inl hy_cl)
  · exact Or.inr (Or.inl hy_cl)

private theorem forall_specAdj_of_pathPreconnected [BiconnectedSpace X]
    [PathPreconnectedSpace X] {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b) :
    ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn
      (disjoint_compl_right.mono_right hs_sub)).resolve_left hab_notsub
  intro x hx
  obtain ⟨γ⟩ := PathPreconnectedSpace.joined x a
  let S : Set ℝ := Subtype.val '' {t : I | γ t ∈ ({a, b} : Set X)}
  have hS_ne : S.Nonempty := ⟨(1 : I).val, ⟨1, by simp [γ.target], rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.property.1⟩
  let t₀r : ℝ := sInf S
  have ht₀_mem : t₀r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact le_csInf hS_ne (by rintro _ ⟨t, -, rfl⟩; exact t.property.1)
    · exact csInf_le hS_bdd ⟨1, by simp [γ.target], rfl⟩
  let t₀ : I := ⟨t₀r, ht₀_mem⟩
  have hconst_lt : ∀ t : I, t.val < t₀r → γ t = x := by
    intro t ht
    have hpre : IsPreconnected (γ '' Iio t₀) :=
      isPreconnected_Iio.image γ γ.continuous.continuousOn
    have hsub : γ '' Iio t₀ ⊆ ({a, b} : Set X)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩ hu_ab
      have hu' : u.val < t₀r := hu
      have hle : t₀r ≤ u.val := csInf_le hS_bdd ⟨u, hu_ab, rfl⟩
      linarith
    have h0_lt : (0 : I) < t₀ := lt_of_le_of_lt t.property.1 ht
    exact htd_ab _ hsub hpre ⟨t, ht, rfl⟩ ⟨0, h0_lt, γ.source⟩
  by_cases ht₀_ab : γ t₀ ∈ ({a, b} : Set X)
  · have ht₀_pos : 0 < t₀r := by
      by_contra hle
      have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) t₀.property.1)
      have : x ∈ ({a, b} : Set X) := by
        simpa only [mem_insert_iff, mem_singleton_iff, h0, γ.source] using ht₀_ab
      exact hx this
    have hcl : γ t₀ ∈ closure ({x} : Set X) := by
      rw [mem_closure_iff]
      intro U hU hγU
      have hopen : IsOpen (γ ⁻¹' U) := hU.preimage γ.continuous
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨ε, hε, hball⟩ := hopen t₀ hγU
      let s_val : ℝ := max 0 (t₀r - ε / 2)
      have hs_mem : s_val ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (by linarith [t₀.property.2])
      let s : I := ⟨s_val, hs_mem⟩
      have hs_lt : s.val < t₀r := max_lt ht₀_pos (by linarith)
      have hs_dist : dist s t₀ < ε := by
        change |s_val - t₀r| < ε
        rw [abs_of_neg (by linarith)]
        have : t₀r - ε / 2 ≤ s_val := le_max_right _ _
        linarith
      exact ⟨γ s, hball hs_dist, hconst_lt s hs_lt⟩
    rcases ht₀_ab with ha | hb
    · exact Or.inl (Or.inl (ha ▸ hcl))
    · exact Or.inr (Or.inl (hb ▸ hcl))
  · have hγt₀_eq : γ t₀ = x := by
      by_cases ht₀_pos : 0 < t₀r
      · have hpre : IsPreconnected (γ '' Iic t₀) :=
          isPreconnected_Iic.image γ γ.continuous.continuousOn
        have hsub : γ '' Iic t₀ ⊆ ({a, b} : Set X)ᶜ := by
          rintro _ ⟨u, hu, rfl⟩ hu_ab
          have hu' : u.val ≤ t₀r := hu
          rcases lt_or_eq_of_le hu' with hlt | heq
          · exact hx (hconst_lt u hlt ▸ hu_ab)
          · have : u = t₀ := Subtype.ext heq
            exact ht₀_ab (this ▸ hu_ab)
        exact htd_ab _ hsub hpre ⟨t₀, le_rfl, rfl⟩ ⟨0, t₀.property.1, γ.source⟩
      · have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp ht₀_pos) t₀.property.1)
        simp only [h0, Path.source]
    have hcl : x ∈ closure ({a, b} : Set X) := by
      rw [mem_closure_iff]
      intro U hU hxU
      have hopen : IsOpen (γ ⁻¹' U) := hU.preimage γ.continuous
      rw [Metric.isOpen_iff] at hopen
      have ht₀U : t₀ ∈ γ ⁻¹' U := by
        change γ t₀ ∈ U
        rwa [hγt₀_eq]
      obtain ⟨ε, hε, hball⟩ := hopen t₀ ht₀U
      obtain ⟨r, ⟨t, ht_ab, rfl⟩, hrt⟩ := Real.lt_sInf_add_pos hS_ne hε
      have hle : t₀r ≤ t.val := csInf_le hS_bdd ⟨t, ht_ab, rfl⟩
      have hdist : dist t t₀ < ε := by
        change |t.val - t₀r| < ε
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact ⟨γ t, hball hdist, ht_ab⟩
    have hcl' : x ∈ closure ({a} : Set X) ∪ closure ({b} : Set X) := by
      rw [← closure_union, singleton_union]
      exact hcl
    rcases hcl' with hxa | hxb
    · exact Or.inl (Or.inr hxa)
    · exact Or.inr (Or.inr hxb)

/-! ### Main theorems -/

/-- Every non-T₁, biconnected, locally connected space without a dispersion point is finite. -/
theorem finite_of_not_t1_biconnected_not_dispersion_locallyConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [LocallyConnectedSpace X] : Finite X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact finite_of_compl_pair_subsingleton
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_locallyConnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, locally connected space without a dispersion point is
completely normal. -/
theorem completelyNormalSpace_of_not_t1_biconnected_not_dispersion_locallyConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [LocallyConnectedSpace X] : CompletelyNormalSpace X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact completelyNormalSpace_of_compl_pair_subsingleton hndisp
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_locallyConnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, path-connected space without a dispersion point is finite. -/
theorem finite_of_not_t1_biconnected_not_dispersion_pathConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [PathPreconnectedSpace X] : Finite X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact finite_of_compl_pair_subsingleton
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_pathPreconnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, path-connected space without a dispersion point is
completely normal. -/
theorem completelyNormalSpace_of_not_t1_biconnected_not_dispersion_pathConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [PathPreconnectedSpace X] : CompletelyNormalSpace X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact completelyNormalSpace_of_compl_pair_subsingleton hndisp
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_pathPreconnected hab (Or.inl hcl)))

end TopologyByExample

end
end _Consolidated_014
