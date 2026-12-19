/-
Copyright (c) 2026 David R. MacIver, Evgenii Pavlov, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Evgenii Pavlov, Lucas Wiman
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Fintype
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Topology.Connected.Basic
import TopologyByExample.Theorems.BiconnectedObstructions
import TopologyByExample.Theorems.CdhPairsStabilizers
import TopologyByExample.Theorems.CutPoints
import TopologyByExample.Theorems.SeparableCdhOrbits
public import TopologyByExample.OpenProblems.Opit1SetTheoretic
public import TopologyByExample.Spaces.TinyBundle019
public import TopologyByExample.Theorems.Consolidated.GeneralLayer013
public import TopologyByExample.Theorems.Consolidated.GeneralLayer026
public import TopologyByExample.Theorems.Consolidated.GeneralLayer030
public import TopologyByExample.Theorems.Consolidated.GeneralLayer032
public import TopologyByExample.Theorems.CountablyParacompactCwh
public import TopologyByExample.Theorems.FirstCountableNormalCwhSingular
public import TopologyByExample.Theorems.SparseTwin001
public import TopologyByExample.Theorems.SpecialAronszajnCountablyParacompact
public import TopologyByExample.Theorems.TorontoTraces
import TopologyByExample.Theorems.DowkerAlephTwo.Space
import TopologyByExample.Theorems.Filters.IdempotentHomogeneousFilter
public import TopologyByExample.OpenProblems.Resolved.Helpers.MaMetaLindelof

/-!
# Consolidated module `TopologyByExample.OpenProblems.Resolved.Opit1SetTheoretic`

Consolidated from 20 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: FleissnerAlephOneCwh.lean
section _Consolidated_001

/-!
# Fleissner's theorem: normal first-countable spaces are `ℵ₁`-collectionwise Hausdorff under `♢`
for stationary systems

Under Fleissner's `♢` for stationary systems, in a normal, `T₁`, first-countable space every closed
discrete set of size at most `ℵ₁` is separated by pairwise disjoint open sets
(`CompactHausdorff.diamondStat_normal_t1_firstCountable_aleph_one_separated`). This proves the
statement of TBE-OP-3688 in a model of that principle, certified by
`TopologyByExample.Forcing.diamondForStationarySystemsIndependentOfZFC`. Together with the Niemytzki
plane over a `Q`-set of size `ℵ₁` (`NiemytzkiQSet.not_op3688`), the statement is independent.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.FleissnerAlephOneCwh

open TopologyByExample.OrdinalCombinatorics

/-- TBE-OP-3688: under `♢` for stationary systems, normal first-countable `T₁` spaces are
`ℵ₁`-collectionwise Hausdorff. -/
theorem op3688 (h : DiamondForStationarySystems) :
    Opit1SetTheoretic.WatsonDiamondAllStationaryNormalFcAlephOneCwh := by
  intro X _ _ _ _ D hDc hDd hD
  exact CompactHausdorff.diamondStat_normal_t1_firstCountable_aleph_one_separated h hDc hDd hD

end TopologyByExample.OpenProblems.Solutions.FleissnerAlephOneCwh

end
end _Consolidated_001

-- Source: FleissnerSeparableCountablyParacompact.lean
section _Consolidated_002

/-!
# Fleissner: under `CH`, separable countably paracompact spaces are collectionwise Hausdorff

By Fleissner's lemma a closed discrete subset of a separable countably paracompact space has
cardinality less than `𝔠`, so under the continuum hypothesis it is countable, and a countable
closed discrete set in a Hausdorff countably paracompact space is separated by pairwise disjoint
open sets (`CountablyParacompactSpace.exists_pairwise_disjoint_of_separableSpace_of_ch`).
This proves the statement of TBE-OP-1700 under `CH`, certified by
`TopologyByExample.Forcing.chIndependentOfZFC`; first countability is not needed. Together with
the Niemytzki plane over a `Q`-set of size `ℵ₁` (`NiemytzkiQSet.not_op1700`), the statement is
independent.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.FleissnerSeparableCountablyParacompact

/-- TBE-OP-1700: under `CH`, separable first-countable countably paracompact Hausdorff spaces are
collectionwise Hausdorff. -/
theorem op1700 (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Opit1SetTheoretic.TallSeparableCountablyParacompactCwn := by
  intro X _ _ _ _ _ D hDc hDd
  have := hDd.to_subtype
  exact CountablyParacompactSpace.exists_pairwise_disjoint_of_separableSpace_of_ch hCH hDc

end TopologyByExample.OpenProblems.Solutions.FleissnerSeparableCountablyParacompact

end
end _Consolidated_002

-- Source: FleissnerSpecialAronszajnMa.lean
section _Consolidated_003

/-!
# Fleissner: under `MA(ℵ₁)` some special Aronszajn tree is countably paracompact

Fleissner showed that under `MA(ℵ₁)` every Aronszajn tree is normal in the tree topology. The main
library proves this for special trees, which are moreover perfectly normal and hence countably
paracompact (`SpecialAronszajn.IsSpecialTree.countablyParacompactSpace_of_martinsAxiom`), and
applies it to the special walk tree `SpecialWalk.WalkTree`. This refutes the statement of
TBE-OP-2576 in a model of `MA(ℵ₁)`, certified by
`TopologyByExample.Forcing.martinAxiomAleph1IndependentOfZFC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.FleissnerSpecialAronszajnMa

open SpecialWalk

/-- TBE-OP-2576, negated under `MA(ℵ₁)`: the special walk tree is countably paracompact. -/
theorem not_op2576 (hMA : SetTheory.MartinsAxiomKappa (Cardinal.aleph 1)) :
    ¬ Opit1SetTheoretic.WatsonSpecialAronszajnTreeNotCountablyParacompact := fun hQ ↦
  hQ WalkTree WalkTree.ht (fun _ _ h ↦ WalkTree.isSpecialTree.ht_lt h)
    WalkTree.isSpecialTree.exists_pred WalkTree.lin
    (fun α ↦ ⟨WalkTree.isSpecialTree.countable_level α, WalkTree.nonempty_level α⟩)
    WalkTree.exists_antichains WalkTree.isTreeTopology
    (WalkTree.countablyParacompactSpace_of_martinsAxiom hMA)

end TopologyByExample.OpenProblems.Solutions.FleissnerSpecialAronszajnMa

end
end _Consolidated_003

-- Source: PositiveEmbedding.lean
section _Consolidated_004

/-!
# TBE-OP-0738. A homogeneous idempotent filter

The closing remark of G. Gruenhage and J. T. Moore, *Countable Toronto spaces*,
Fund. Math. 163 (2000), credits J. Steprāns with a ZFC solution in an unpublished note.
The independent argument given here lives in
`TopologyByExample.Theorems.Filters.IdempotentHomogeneousFilter`; this file applies it to the
catalogue statement.

This file was written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
-/

namespace TopologyByExample.OpenProblems.Solutions.PositiveEmbedding

/-- TBE-OP-0738. The dual of the ideal generated by the finite sets and the
matrix rule is free, idempotent and homogeneous. -/
public theorem op0738 : Opit1SetTheoretic.StepransIdempotentHomogeneousFilter :=
  IdempotentHomogeneousFilter.exists_filter

end TopologyByExample.OpenProblems.Solutions.PositiveEmbedding

end _Consolidated_004

-- Source: TbeOp2122.lean
section _Consolidated_005

/-!
# Every connected Hausdorff CDH space is 2-homogeneous

Formalizes J. van Mill's theorem from *On countable dense and n-homogeneity* (2013)
for unordered pairs.

1. **CDH implies wCDH**. Closing a countable set under images by representatives of
   finite partial homeomorphisms yields the required pointwise stabilizer action.
2. **Stabilizer orbits are clopen in `Fᶜ`**: consequently every connected subset of `Fᶜ` lies
   in a single orbit of the pointwise stabilizer of `F`, and in particular `X` is homogeneous.
3. **Components of `{p}ᶜ` are open and have connected closure `C ∪ {p}`**: via Kuratowski's
   lemma (if `C` is a component of `{p}ᶜ` then `Cᶜ` is connected) and wCDH.
4. **`{p}ᶜ` has at most two components**: otherwise wCDH yields a self-homeomorphism fixing
   representatives of three components while moving `p` into one of them, yielding a connected
   set meeting two clopen pieces of `{p}ᶜ`.
5. **2-homogeneity**: combining homogeneity, stabilizer transitivity on components, and the
   bound of at most two components of each punctured space gives `h '' {a₁, a₂} = {b₁, b₂}`.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
The stabilizer arguments were refactored by Codex (OpenAI's AI model) working under
the direction of David R. MacIver.
-/

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2122

open Set Topology TopologicalSpace
open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.Opit1SetTheoretic
open TopologyByExample.CdhStabilizer

/-! ### Step 3: Kuratowski's lemma and components of punctured spaces -/

section PuncturedComponents

variable {X : Type} [TopologicalSpace X]

/-- In a `T₁` space, `C ∪ {p}` is closed for every connected component `C` of `{p}ᶜ`. -/
private theorem isClosed_connectedComponentIn_union_singleton [T1Space X] (p : X) {x : X}
    (hx : x ∈ ({p}ᶜ : Set X)) :
    IsClosed (connectedComponentIn ({p}ᶜ : Set X) x ∪ {p}) := by
  have hcl_sub : IsClosed (connectedComponent (⟨x, hx⟩ : ({p}ᶜ : Set X))) :=
    isClosed_connectedComponent
  rw [isClosed_induced_iff] at hcl_sub
  obtain ⟨K, hKc, hKeq⟩ := hcl_sub
  have heq : connectedComponentIn ({p}ᶜ : Set X) x ∪ {p} = K ∪ {p} := by
    rw [connectedComponentIn_eq_image hx, ← hKeq]
    ext z
    simp only [mem_union, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
    constructor
    · rintro (⟨y, -, hyK, rfl⟩ | rfl)
      · exact Or.inl hyK
      · exact Or.inr rfl
    · rintro (hzK | rfl)
      · by_cases hzp : z = p
        · exact Or.inr hzp
        · exact Or.inl ⟨z, hzp, hzK, rfl⟩
      · exact Or.inr rfl
  rw [heq]
  exact hKc.union isClosed_singleton

variable [T2Space X] [ConnectedSpace X] [Nontrivial X]

/-- Every connected component of `{p}ᶜ` in a connected Hausdorff CDH space is open. -/
private theorem isOpen_connectedComponentIn_compl_singleton
    (hCDH : IsCountablyDenseHomogeneous X) (p : X) {x : X} (hx : x ∈ ({p}ᶜ : Set X)) :
    IsOpen (connectedComponentIn ({p}ᶜ : Set X) x) := by
  classical
  have : SeparableSpace X := hCDH.1
  have : CountableDenseHomogeneousSpace X := ⟨hCDH.2⟩
  have : HomogeneousSpace X := SeparableCdhOrbits.homogeneousSpace
  by_cases hconn : IsPreconnected ({p}ᶜ : Set X)
  · have heq : connectedComponentIn ({p}ᶜ : Set X) x = ({p}ᶜ : Set X) :=
      Subset.antisymm (connectedComponentIn_subset _ _)
        (hconn.subset_connectedComponentIn hx Subset.rfl)
    rw [heq]
    exact isClosed_singleton.isOpen_compl
  · have : HasCutPoint X := { exists_point := ⟨p, hconn⟩ }
    have : CutPointSpace X := HasCutPoint.cutPointSpace
    have hnt : (connectedComponentIn ({p}ᶜ : Set X) x).Nontrivial := by
      by_contra hn
      have he := (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem (mem_connectedComponentIn hx)
      have hc := isPreconnected_compl_connectedComponentIn_compl
        (isPreconnected_singleton (x := p)) hx
      rw [he] at hc
      exact CutPointSpace.cut x hc
    simpa only [Finset.coe_singleton] using
      isOpen_connectedComponentIn_of_nontrivial ({p} : Finset X) (x := x)
        (by simpa only [Finset.coe_singleton] using hnt)

/-- For every connected component `C` of `{p}ᶜ`, `closure C = C ∪ {p}`. -/
private theorem closure_connectedComponentIn_compl_singleton
    (hCDH : IsCountablyDenseHomogeneous X) (p : X) {x : X} (hx : x ∈ ({p}ᶜ : Set X)) :
    closure (connectedComponentIn ({p}ᶜ : Set X) x) =
      connectedComponentIn ({p}ᶜ : Set X) x ∪ {p} := by
  let C : Set X := connectedComponentIn ({p}ᶜ : Set X) x
  have hsub : closure C ⊆ C ∪ {p} :=
    closure_minimal subset_union_left (isClosed_connectedComponentIn_union_singleton p hx)
  refine Subset.antisymm hsub (union_subset subset_closure (singleton_subset_iff.mpr ?_))
  by_contra hp_ncl
  have hCcl : IsClosed C := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun z hz => ?_) subset_closure
    rcases hsub hz with hzC | rfl
    · exact hzC
    · exact (hp_ncl hz).elim
  have hCclopen : IsClopen C := ⟨hCcl, isOpen_connectedComponentIn_compl_singleton hCDH p hx⟩
  have hCuniv : C = univ :=
    (isClopen_iff.mp hCclopen).resolve_left (Set.Nonempty.ne_empty ⟨x, mem_connectedComponentIn hx⟩)
  have hpC : p ∈ C := by rw [hCuniv]; trivial
  exact connectedComponentIn_subset _ _ hpC rfl

/-- For every connected component `C` of `{p}ᶜ`, `C ∪ {p}` is preconnected. -/
private theorem isPreconnected_connectedComponentIn_union_singleton
    (hCDH : IsCountablyDenseHomogeneous X) (p : X) {x : X} (hx : x ∈ ({p}ᶜ : Set X)) :
    IsPreconnected (connectedComponentIn ({p}ᶜ : Set X) x ∪ {p}) := by
  rw [← closure_connectedComponentIn_compl_singleton hCDH p hx]
  exact isPreconnected_connectedComponentIn.closure

end PuncturedComponents

/-! ### Step 4: `{p}ᶜ` has at most two connected components -/

section AtMostTwoComponents

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nontrivial X]

private theorem connectedComponentIn_compl_singleton_eq_or
    (hCDH : IsCountablyDenseHomogeneous X) (p : X) {u v w : X}
    (hu : u ∈ ({p}ᶜ : Set X)) (hv : v ∈ ({p}ᶜ : Set X)) (hw : w ∈ ({p}ᶜ : Set X)) :
    connectedComponentIn ({p}ᶜ : Set X) u = connectedComponentIn ({p}ᶜ : Set X) v ∨
    connectedComponentIn ({p}ᶜ : Set X) u = connectedComponentIn ({p}ᶜ : Set X) w ∨
    connectedComponentIn ({p}ᶜ : Set X) v = connectedComponentIn ({p}ᶜ : Set X) w := by
  classical
  have : SeparableSpace X := hCDH.1
  have : CountableDenseHomogeneousSpace X := ⟨hCDH.2⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨huv, huw, hvw⟩ := hnot
  let Cu : Set X := connectedComponentIn ({p}ᶜ : Set X) u
  let Cv : Set X := connectedComponentIn ({p}ᶜ : Set X) v
  let Cw : Set X := connectedComponentIn ({p}ᶜ : Set X) w
  let W : Set X := ({p}ᶜ : Set X) \ (Cu ∪ Cv)
  have hCu_o : IsOpen Cu := isOpen_connectedComponentIn_compl_singleton hCDH p hu
  have hCv_o : IsOpen Cv := isOpen_connectedComponentIn_compl_singleton hCDH p hv
  have hdisj_uv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact huv ((connectedComponentIn_eq hzu).trans (connectedComponentIn_eq hzv).symm)
  have hdisj_uw : Disjoint Cu Cw := by
    rw [Set.disjoint_left]
    intro z hzu hzw
    exact huw ((connectedComponentIn_eq hzu).trans (connectedComponentIn_eq hzw).symm)
  have hdisj_vw : Disjoint Cv Cw := by
    rw [Set.disjoint_left]
    intro z hzv hzw
    exact hvw ((connectedComponentIn_eq hzv).trans (connectedComponentIn_eq hzw).symm)
  have hW_o : IsOpen W := by
    have hWeq : W = ⋃ z ∈ W, connectedComponentIn ({p}ᶜ : Set X) z := by
      ext z
      constructor
      · intro hzW
        exact mem_biUnion hzW (mem_connectedComponentIn hzW.1)
      · intro hz
        rw [mem_iUnion₂] at hz
        obtain ⟨y, hyW, hzy⟩ := hz
        refine ⟨connectedComponentIn_subset _ _ hzy, ?_⟩
        rintro (hzCu | hzCv)
        · have hyCu : y ∈ Cu := by
            have heq : Cu = connectedComponentIn ({p}ᶜ : Set X) y :=
              (connectedComponentIn_eq hzCu).trans (connectedComponentIn_eq hzy).symm
            rw [heq]
            exact mem_connectedComponentIn hyW.1
          exact hyW.2 (Or.inl hyCu)
        · have hyCv : y ∈ Cv := by
            have heq : Cv = connectedComponentIn ({p}ᶜ : Set X) y :=
              (connectedComponentIn_eq hzCv).trans (connectedComponentIn_eq hzy).symm
            rw [heq]
            exact mem_connectedComponentIn hyW.1
          exact hyW.2 (Or.inr hyCv)
    rw [hWeq]
    exact isOpen_biUnion fun z hz => isOpen_connectedComponentIn_compl_singleton hCDH p hz.1
  have hCw_sub_W : Cw ⊆ W := fun z hz =>
    ⟨connectedComponentIn_subset _ _ hz, fun h => h.elim
      (fun hzu => Set.disjoint_left.mp hdisj_uw hzu hz)
      (fun hzv => Set.disjoint_left.mp hdisj_vw hzv hz)⟩
  have hcov : ({p}ᶜ : Set X) = Cu ∪ Cv ∪ W := by
    ext z
    simp only [W, mem_union, mem_sdiff]
    constructor
    · intro hz
      by_cases h : z ∈ Cu ∪ Cv
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    · rintro ((h | h) | ⟨hz, -⟩)
      · exact connectedComponentIn_subset _ _ h
      · exact connectedComponentIn_subset _ _ h
      · exact hz
  -- Apply wCDH with `F = {u, v, w}` to move `p` off itself.
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have hp_uvw : p ∈ (({u, v, w} : Finset X) : Set X)ᶜ := by
    simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hu rfl
    · exact hv rfl
    · exact hw rfl
  obtain ⟨f, hffix, hfimg⟩ := exists_homeomorph_fixing_finset_subset {u, v, w}
    (E := D \ {p}) (countable_singleton p) (singleton_subset_iff.mpr hp_uvw)
    (hDc.mono sdiff_subset) (hDd.sdiff_singleton p)
  have hfp_ne : f p ≠ p := (hfimg (mem_image_of_mem _ (mem_singleton p))).2
  have hfsp_ne : f.symm p ≠ p := fun h => hfp_ne (f.symm.injective (by rw [f.symm_apply_apply, h]))
  -- Helper: given a fixed point `z ∈ {u, v, w}` whose component `Cz ⊆ A` avoids `f.symm p`,
  -- and an open piece `B` disjoint from `A` with `f p ∈ B` and `({p}ᶜ \ B)` open, get `False`.
  have hcontra : ∀ (z : X) (hz : z ∈ ({p}ᶜ : Set X)) (A B R : Set X),
      f z = z → connectedComponentIn ({p}ᶜ : Set X) z ⊆ A →
      IsOpen B → IsOpen R → Disjoint B R → ({p}ᶜ : Set X) ⊆ B ∪ R →
      A ⊆ R → f p ∈ B → f.symm p ∉ A → False := by
    intro z hz A B R hfz hCzA hBo hRo hdisjBR hcovBR hAR hfpB hfspA
    let Cz : Set X := connectedComponentIn ({p}ᶜ : Set X) z
    have hfCz_sub : f '' Cz ⊆ ({p}ᶜ : Set X) := by
      rintro _ ⟨y, hyCz, rfl⟩ hfy
      have hyeq : y = f.symm p := f.injective (by rw [f.apply_symm_apply]; exact hfy)
      exact hfspA (hCzA (hyeq ▸ hyCz))
    have hfCz_pre : IsPreconnected (f '' Cz) :=
      isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
    have hp_cl : p ∈ closure Cz := by
      rw [closure_connectedComponentIn_compl_singleton hCDH p hz]
      exact Or.inr rfl
    have hfp_cl : f p ∈ closure (f '' Cz) :=
      image_closure_subset_closure_image f.continuous ⟨p, hp_cl, rfl⟩
    obtain ⟨q, hqB, hqfCz⟩ := mem_closure_iff.mp hfp_cl B hBo hfpB
    have hneB : (f '' Cz ∩ B).Nonempty := ⟨q, hqfCz, hqB⟩
    have hneR : (f '' Cz ∩ R).Nonempty :=
      ⟨z, ⟨z, mem_connectedComponentIn hz, hfz⟩, hAR (hCzA (mem_connectedComponentIn hz))⟩
    obtain ⟨r, -, hrB, hrR⟩ := hfCz_pre B R hBo hRo (hfCz_sub.trans hcovBR) hneB hneR
    exact Set.disjoint_left.mp hdisjBR hrB hrR
  have hfu : f u = u := hffix u (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or])
  have hfv : f v = v := hffix v (by simp)
  have hfw : f w = w := hffix w (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hdisj_uW : Disjoint Cu W := Set.disjoint_left.mpr fun z hzu hzW => hzW.2 (Or.inl hzu)
  have hdisj_vW : Disjoint Cv W := Set.disjoint_left.mpr fun z hzv hzW => hzW.2 (Or.inr hzv)
  have hcov_u : ({p}ᶜ : Set X) ⊆ Cu ∪ (Cv ∪ W) := by
    rw [hcov]
    rintro x ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcov_v : ({p}ᶜ : Set X) ⊆ Cv ∪ (Cu ∪ W) := by
    rw [hcov]
    rintro x ((h | h) | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hcov_W : ({p}ᶜ : Set X) ⊆ W ∪ (Cu ∪ Cv) := by
    rw [hcov]
    rintro x (h | h)
    · exact Or.inr h
    · exact Or.inl h
  have hfp_in : f p ∈ Cu ∪ Cv ∪ W := hcov ▸ hfp_ne
  have hfsp_in : f.symm p ∈ Cu ∪ Cv ∪ W := hcov ▸ hfsp_ne
  -- Case split on which of `Cu, Cv, W` contains `f p` and `f.symm p`.
  rcases hfp_in with (hfp_u | hfp_v) | hfp_W
  · rcases hfsp_in with (hfsp_u | hfsp_v) | hfsp_W
    · exact hcontra v hv Cv Cu (Cv ∪ W) hfv Subset.rfl hCu_o (hCv_o.union hW_o)
        (hdisj_uv.union_right hdisj_uW) hcov_u subset_union_left
        hfp_u (fun h => Set.disjoint_left.mp hdisj_uv hfsp_u h)
    · exact hcontra w hw W Cu (Cv ∪ W) hfw hCw_sub_W hCu_o (hCv_o.union hW_o)
        (hdisj_uv.union_right hdisj_uW) hcov_u subset_union_right
        hfp_u (fun h => Set.disjoint_left.mp hdisj_vW hfsp_v h)
    · exact hcontra v hv Cv Cu (Cv ∪ W) hfv Subset.rfl hCu_o (hCv_o.union hW_o)
        (hdisj_uv.union_right hdisj_uW) hcov_u subset_union_left
        hfp_u (fun h => Set.disjoint_left.mp hdisj_vW h hfsp_W)
  · rcases hfsp_in with (hfsp_u | hfsp_v) | hfsp_W
    · exact hcontra w hw W Cv (Cu ∪ W) hfw hCw_sub_W hCv_o (hCu_o.union hW_o)
        (hdisj_uv.symm.union_right hdisj_vW) hcov_v subset_union_right
        hfp_v (fun h => Set.disjoint_left.mp hdisj_uW hfsp_u h)
    · exact hcontra u hu Cu Cv (Cu ∪ W) hfu Subset.rfl hCv_o (hCu_o.union hW_o)
        (hdisj_uv.symm.union_right hdisj_vW) hcov_v subset_union_left
        hfp_v (fun h => Set.disjoint_left.mp hdisj_uv h hfsp_v)
    · exact hcontra u hu Cu Cv (Cu ∪ W) hfu Subset.rfl hCv_o (hCu_o.union hW_o)
        (hdisj_uv.symm.union_right hdisj_vW) hcov_v subset_union_left
        hfp_v (fun h => Set.disjoint_left.mp hdisj_uW h hfsp_W)
  · rcases hfsp_in with (hfsp_u | hfsp_v) | hfsp_W
    · exact hcontra v hv Cv W (Cu ∪ Cv) hfv Subset.rfl hW_o (hCu_o.union hCv_o)
        (hdisj_uW.symm.union_right hdisj_vW.symm) hcov_W subset_union_right
        hfp_W (fun h => Set.disjoint_left.mp hdisj_uv hfsp_u h)
    · exact hcontra u hu Cu W (Cu ∪ Cv) hfu Subset.rfl hW_o (hCu_o.union hCv_o)
        (hdisj_uW.symm.union_right hdisj_vW.symm) hcov_W subset_union_left
        hfp_W (fun h => Set.disjoint_left.mp hdisj_uv h hfsp_v)
    · exact hcontra u hu Cu W (Cu ∪ Cv) hfu Subset.rfl hW_o (hCu_o.union hCv_o)
        (hdisj_uW.symm.union_right hdisj_vW.symm) hcov_W subset_union_left
        hfp_W (fun h => Set.disjoint_left.mp hdisj_uW h hfsp_W)

end AtMostTwoComponents

/-! ### Step 5: 2-homogeneity and main theorem -/

/-- Every connected Hausdorff countably dense homogeneous space is 2-homogeneous on unordered
pairs. -/
public theorem proved :
    ∀ (X : Type) [TopologicalSpace X],
      T2Space X → ConnectedSpace X → IsCountablyDenseHomogeneous X →
      ∀ a₁ a₂ b₁ b₂ : X, a₁ ≠ a₂ → b₁ ≠ b₂ →
        ∃ h : X ≃ₜ X, h '' ({a₁, a₂} : Set X) = ({b₁, b₂} : Set X) := by
  intro X _ hT2 hConn hCDH a₁ a₂ b₁ b₂ ha hb
  classical
  have : Nontrivial X := ⟨⟨a₁, a₂, ha⟩⟩
  have : SeparableSpace X := hCDH.1
  have : CountableDenseHomogeneousSpace X := ⟨hCDH.2⟩
  have : HomogeneousSpace X := SeparableCdhOrbits.homogeneousSpace
  -- First send `a₁` to `b₁` via homogeneity.
  obtain ⟨h₁, hh₁⟩ := HomogeneousSpace.out a₁ b₁
  set c : X := h₁ a₂
  have hc_ne_b₁ : c ≠ b₁ := fun h => ha (h₁.injective (h.trans hh₁.symm)).symm
  -- It suffices to find `k : X ≃ₜ X` with `k '' {b₁, c} = {b₁, b₂}`.
  suffices hk : ∃ k : X ≃ₜ X, k '' ({b₁, c} : Set X) = ({b₁, b₂} : Set X) by
    obtain ⟨k, hk⟩ := hk
    refine ⟨h₁.trans k, ?_⟩
    have hcomp : (h₁.trans k) '' ({a₁, a₂} : Set X) = k '' (h₁ '' ({a₁, a₂} : Set X)) := by
      ext z
      simp only [mem_image, Homeomorph.trans_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨h₁ w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    have hh₁img : h₁ '' ({a₁, a₂} : Set X) = ({b₁, c} : Set X) := by
      simp only [image_insert_eq, hh₁, image_singleton, c]
    rw [hcomp, hh₁img, hk]
  let Kc : Set X := connectedComponentIn ({b₁}ᶜ : Set X) c
  let K₂ : Set X := connectedComponentIn ({b₁}ᶜ : Set X) b₂
  have hc_in : c ∈ ({b₁}ᶜ : Set X) := hc_ne_b₁
  have hb₂_in : b₂ ∈ ({b₁}ᶜ : Set X) := hb.symm
  by_cases hsame : Kc = K₂
  · -- Case A: `c` and `b₂` lie in the same component of `{b₁}ᶜ`.
    have hb₂_Kc : b₂ ∈ Kc := hsame ▸ mem_connectedComponentIn hb₂_in
    obtain ⟨g, hgfix, hgc⟩ := exists_homeomorph_fixing_of_mem_preconnected {b₁}
      isPreconnected_connectedComponentIn
      (by simpa using connectedComponentIn_subset ({b₁}ᶜ : Set X) c)
      (mem_connectedComponentIn hc_in) hb₂_Kc
    refine ⟨g, ?_⟩
    have hgb₁ : g b₁ = b₁ := hgfix b₁ (by simp only [Finset.mem_singleton])
    simp only [image_insert_eq, hgb₁, image_singleton, hgc]
  · -- Case B: `Kc` and `K₂` are the two distinct components of `{b₁}ᶜ`.
    have hdisj_K : Disjoint Kc K₂ := by
      rw [Set.disjoint_left]
      intro z hzc hz₂
      exact hsame ((connectedComponentIn_eq hzc).trans (connectedComponentIn_eq hz₂).symm)
    have hcov_b₁ : ({b₁}ᶜ : Set X) = Kc ∪ K₂ := by
      ext z
      constructor
      · intro hz
        rcases connectedComponentIn_compl_singleton_eq_or hCDH b₁ hc_in hb₂_in hz with
          h1 | h2 | h3
        · exact (hsame h1).elim
        · exact Or.inl (by dsimp only [Kc]; rw [h2]; exact mem_connectedComponentIn hz)
        · exact Or.inr (by dsimp only [K₂]; rw [h3]; exact mem_connectedComponentIn hz)
      · rintro (hzc | hz₂)
        · exact connectedComponentIn_subset _ _ hzc
        · exact connectedComponentIn_subset _ _ hz₂
    -- `{b₁}ᶜ` is disconnected, so by homogeneity `{c}ᶜ` is also disconnected.
    have hb₁_disc : ¬ IsPreconnected ({b₁}ᶜ : Set X) := by
      intro hpre
      have hKc_o : IsOpen Kc := isOpen_connectedComponentIn_compl_singleton hCDH b₁ hc_in
      have hK₂_o : IsOpen K₂ := isOpen_connectedComponentIn_compl_singleton hCDH b₁ hb₂_in
      obtain ⟨z, -, hzc, hz₂⟩ := hpre Kc K₂ hKc_o hK₂_o (by rw [hcov_b₁])
        ⟨c, hc_in, mem_connectedComponentIn hc_in⟩ ⟨b₂, hb₂_in, mem_connectedComponentIn hb₂_in⟩
      exact Set.disjoint_left.mp hdisj_K hzc hz₂
    have hc_disc : ¬ IsPreconnected ({c}ᶜ : Set X) := by
      intro hpre
      obtain ⟨g, hgb₁⟩ := HomogeneousSpace.out b₁ c
      apply hb₁_disc
      have himg : g.symm '' ({c}ᶜ : Set X) = ({b₁}ᶜ : Set X) := by
        ext z
        simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨w, hwc, rfl⟩ hzb₁
          exact hwc (by rw [← hgb₁, ← hzb₁, g.apply_symm_apply])
        · intro hzb₁
          exact ⟨g z, fun hgz => hzb₁ (g.injective (hgz.trans hgb₁.symm)), g.symm_apply_apply z⟩
      rw [← himg]
      exact hpre.image g.symm g.symm.continuous.continuousOn
    have hb₁_in_c : b₁ ∈ ({c}ᶜ : Set X) := hc_ne_b₁.symm
    let P : Set X := connectedComponentIn ({c}ᶜ : Set X) b₁
    have hs_ex : ∃ s ∈ ({c}ᶜ : Set X), s ∉ P := by
      by_contra hnot
      push Not at hnot
      have hPeq : P = ({c}ᶜ : Set X) :=
        Subset.antisymm (connectedComponentIn_subset _ _) hnot
      exact hc_disc (hPeq ▸ isPreconnected_connectedComponentIn)
    obtain ⟨s, hs_in_c, hs_notP⟩ := hs_ex
    let Q : Set X := connectedComponentIn ({c}ᶜ : Set X) s
    have hPQ_ne : P ≠ Q := fun h => hs_notP (h ▸ mem_connectedComponentIn hs_in_c)
    have hdisj_PQ : Disjoint P Q := by
      rw [Set.disjoint_left]
      intro z hzP hzQ
      exact hPQ_ne ((connectedComponentIn_eq hzP).trans (connectedComponentIn_eq hzQ).symm)
    have hcov_c : ({c}ᶜ : Set X) = P ∪ Q := by
      ext z
      constructor
      · intro hz
        rcases connectedComponentIn_compl_singleton_eq_or hCDH c hb₁_in_c hs_in_c hz with
          h1 | h2 | h3
        · exact (hPQ_ne h1).elim
        · exact Or.inl (by dsimp only [P]; rw [h2]; exact mem_connectedComponentIn hz)
        · exact Or.inr (by dsimp only [Q]; rw [h3]; exact mem_connectedComponentIn hz)
      · rintro (hzP | hzQ)
        · exact connectedComponentIn_subset _ _ hzP
        · exact connectedComponentIn_subset _ _ hzQ
    have hb₁_ne_s : b₁ ≠ s := fun h => hs_notP (h ▸ mem_connectedComponentIn hb₁_in_c)
    -- Subclaim 5a: `c` and `b₁` lie in the same component `B` of `{s}ᶜ`.
    let B : Set X := connectedComponentIn ({s}ᶜ : Set X) b₁
    have hc_in_B : c ∈ B := by
      by_contra hc_notB
      have hBs_pre : IsPreconnected (B ∪ {s}) :=
        isPreconnected_connectedComponentIn_union_singleton hCDH s hb₁_ne_s
      have hBs_sub : B ∪ {s} ⊆ P ∪ Q := by
        rw [← hcov_c]
        rintro z (hzB | rfl) hzc
        · exact hc_notB (hzc ▸ hzB)
        · exact hs_in_c hzc
      have hPo : IsOpen P := isOpen_connectedComponentIn_compl_singleton hCDH c hb₁_in_c
      have hQo : IsOpen Q := isOpen_connectedComponentIn_compl_singleton hCDH c hs_in_c
      obtain ⟨z, -, hzP, hzQ⟩ := hBs_pre P Q hPo hQo hBs_sub
        ⟨b₁, Or.inl (mem_connectedComponentIn hb₁_ne_s), mem_connectedComponentIn hb₁_in_c⟩
        ⟨s, Or.inr rfl, mem_connectedComponentIn hs_in_c⟩
      exact Set.disjoint_left.mp hdisj_PQ hzP hzQ
    -- Subclaim 5b: pick `f` fixing `s` with `f c = b₁`.
    obtain ⟨f, hffix, hfc⟩ := exists_homeomorph_fixing_of_mem_preconnected {s}
      isPreconnected_connectedComponentIn
      (by simpa using connectedComponentIn_subset ({s}ᶜ : Set X) b₁)
      hc_in_B (mem_connectedComponentIn hb₁_ne_s)
    have hfs : f s = s := hffix s (by simp only [Finset.mem_singleton])
    -- Subclaim 5c: `s ∈ Kc` (since `Q ∪ {c}` is connected and avoids `b₁`).
    have hs_in_Kc : s ∈ Kc := by
      have hQc_pre : IsPreconnected (Q ∪ {c}) :=
        isPreconnected_connectedComponentIn_union_singleton hCDH c hs_in_c
      have hQc_sub : Q ∪ {c} ⊆ ({b₁}ᶜ : Set X) := by
        rintro z (hzQ | rfl) hzb₁
        · exact Set.disjoint_left.mp hdisj_PQ (hzb₁ ▸ mem_connectedComponentIn hb₁_in_c) hzQ
        · exact hc_ne_b₁ hzb₁
      exact hQc_pre.subset_connectedComponentIn (Or.inr rfl) hQc_sub
        (Or.inl (mem_connectedComponentIn hs_in_c))
    -- Subclaim 5d: `f b₁ ∈ K₂`.
    have hfQ_sub_Kc : f '' Q ⊆ Kc := by
      have hKc_s : Kc = connectedComponentIn ({b₁}ᶜ : Set X) s := connectedComponentIn_eq hs_in_Kc
      rw [hKc_s]
      have hpre : IsPreconnected (f '' Q) :=
        isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
      refine hpre.subset_connectedComponentIn ⟨s, mem_connectedComponentIn hs_in_c, hfs⟩ ?_
      rintro _ ⟨z, hzQ, rfl⟩ hfz
      exact connectedComponentIn_subset _ _ hzQ (f.injective (hfz.trans hfc.symm))
    have hfb₁_in_b₁c : f b₁ ∈ ({b₁}ᶜ : Set X) := fun h =>
      hc_ne_b₁ (f.injective (hfc.trans h.symm))
    have hfb₁_in_K₂ : f b₁ ∈ K₂ := by
      have hmem : f b₁ ∈ Kc ∪ K₂ := hcov_b₁ ▸ hfb₁_in_b₁c
      rcases hmem with hfb₁_Kc | hfb₁_K₂
      · exfalso
        have hfP_sub_Kc : f '' P ⊆ Kc := by
          have hKc_fb₁ : Kc = connectedComponentIn ({b₁}ᶜ : Set X) (f b₁) :=
            connectedComponentIn_eq hfb₁_Kc
          rw [hKc_fb₁]
          have hpre : IsPreconnected (f '' P) :=
            isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
          refine hpre.subset_connectedComponentIn ⟨b₁, mem_connectedComponentIn hb₁_in_c, rfl⟩ ?_
          rintro _ ⟨z, hzP, rfl⟩ hfz
          exact connectedComponentIn_subset _ _ hzP (f.injective (hfz.trans hfc.symm))
        have hb₂_Kc : b₂ ∈ Kc := by
          have hfs_b₂ : f.symm b₂ ∈ ({c}ᶜ : Set X) := fun h =>
            hb.symm (by rw [← hfc, ← h, f.apply_symm_apply])
          have hfs_PQ : f.symm b₂ ∈ P ∪ Q := hcov_c ▸ hfs_b₂
          rcases hfs_PQ with hP | hQ
          · exact hfP_sub_Kc ⟨f.symm b₂, hP, f.apply_symm_apply b₂⟩
          · exact hfQ_sub_Kc ⟨f.symm b₂, hQ, f.apply_symm_apply b₂⟩
        exact Set.disjoint_left.mp hdisj_K hb₂_Kc (mem_connectedComponentIn hb₂_in)
      · exact hfb₁_K₂
    -- Subclaim 5e: pick `g` fixing `b₁` with `g (f b₁) = b₂`.
    obtain ⟨g, hgfix, hgfb₁⟩ := exists_homeomorph_fixing_of_mem_preconnected {b₁}
      isPreconnected_connectedComponentIn
      (by simpa using connectedComponentIn_subset ({b₁}ᶜ : Set X) b₂)
      hfb₁_in_K₂ (mem_connectedComponentIn hb₂_in)
    have hgb₁ : g b₁ = b₁ := hgfix b₁ (by simp only [Finset.mem_singleton])
    refine ⟨f.trans g, ?_⟩
    ext z
    simp only [image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff,
      Homeomorph.trans_apply, hfc, hgb₁, hgfb₁]
    tauto

end TopologyByExample.OpenProblems.Solutions.TbeOp2122

end _Consolidated_005

-- Source: TbeOp2572.lean
section _Consolidated_006

/-!
# Two homeomorphic `T₁`-complementary compact Hausdorff topologies

Problem TBE-OP-2572 (Watson, *Open Problems in Topology*, Problem 93) asks whether an infinite
set can carry two homeomorphic compact Hausdorff topologies that are `T₁`-complementary: the
topology generated by their union is discrete, and the sets open in both are exactly the empty set
and the cofinite sets. It can, by a theorem of Shakhmatov and Tkachenko (Fund. Math. 175 (2002),
Corollary 3.8), whose example is the Alexandroff duplicate of `ω* = βℕ ∖ ℕ`. We follow that
example with a simplified choice of the second topology.

Let `K` be the space of free ultrafilters on `ℕ` and `X` its Alexandroff duplicate, in which the
outer points `(y, true)` are isolated and the inner points `(y, false)` have the neighbourhoods
`(W × Bool) ∖ {(y, true)}`. For a bijection `ψ` of `K`, the bijection `swap ψ` of `X` sends the
inner point over `y` to the outer point over `y`, and the outer point over `y` to the inner point
over `ψ y`; the second topology is the duplicate topology transported by `swap ψ`. Then `swap ψ`
is a homeomorphism, and the join of the two topologies is discrete, because the outer points are
isolated in the first and the inner points in the second.

The bijection `ψ` is chosen so that for every injective sequence `s` in `K`, every basic set
`{u | A ∈ u}` with `A` infinite and every point `y`, some `v ≠ y` in the basic set has `ψ v` among
the accumulation points of `s`. There are `2 ^ 𝔠 = #K` such requirements, and each has `2 ^ 𝔠`
candidates for `v` and for `ψ v` (ultrafilter limits along a disjointly supported subsequence give
`2 ^ 𝔠` accumulation points), so two systems of distinct representatives, with a reserve copy of `K`
keeping both complements of size `2 ^ 𝔠`, give a partial bijection that extends to all of `K`.

If a set `F` is closed in both topologies, infinite and not everything, then either it contains
every inner point, so that its image under `swap ψ` is a closed set containing the dense outer layer
and `F` is everything; or it misses an inner point over `y`, so that it misses everything over a
basic set around `y` except one point. Its image `G` contains an injective sequence in one layer,
and the requirement gives `v` over that basic set with the inner point over `ψ v` in the closure of
the sequence, hence in `G`; so the outer point over `v` lies in `F`, a contradiction.

## Main results

* `exists_psi`: the bijection of the base space.
* `finite_or_eq_univ`: sets closed in both topologies are finite or everything.
* `proved`: the problem's statement.

## References

* D. Shakhmatov and M. Tkachenko, *A compact Hausdorff topology that is a `T₁`-complement of
  itself*, Fund. Math. 175 (2002), 163–173.

Corollary 3.8 (p. 171), Lemmas 2.2 and 2.3 and Theorem 3.1 of Shakhmatov and Tkachenko, with
their proofs, and Watson's Problem 93 (p. 65) were read directly.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/
@[expose] public noncomputable section

open Cardinal Set Filter Function Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2572

open NovakUltrafilterEmbedding

/-- The base space: the free ultrafilters on `ℕ`. -/
abbrev K : Type := StoneCechRemainder

/-- The Alexandroff duplicate of the base space. -/
abbrev X : Type := AlexandroffDuplicate K

/-- The base space has `2 ^ 𝔠` points. -/
theorem card_K : #K = 2 ^ 𝔠 := StoneCechRemainder.cardinality

/-- The base space is infinite, as a cardinal bound. -/
theorem aleph0_le_card_K : ℵ₀ ≤ #K :=
  card_K ▸ (aleph0_lt_continuum.trans (cantor _)).le

/-- The base space is infinite. -/
instance : Infinite K := infinite_iff.2 aleph0_le_card_K

/-- The points of `K` accumulating along a sequence: every member of the ultrafilter is met by
infinitely many terms. -/
def acc (s : ℕ → K) : Set K := {w | ∀ B ∈ w.val, {n | B ∈ (s n).val}.Infinite}

/-- A set belonging to a free ultrafilter is infinite. -/
theorem infinite_of_mem (u : K) {A : Set ℕ} (h : A ∈ u.val) : A.Infinite :=
  fun hf ↦ StoneCechRemainder.notMem_of_finite u hf h

/-- An injective sequence in `K` has at least `#K` accumulation points. -/
theorem card_le_acc {s : ℕ → K} (hs : Injective s) : #K ≤ #(acc s) := by
  have hS : (range fun n ↦ (s n).val).Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp hs)
  obtain ⟨p, A, hpS, hpA, hA⟩ := NovakDisjointSupports.exists_disjoint_supports hS
  choose σ hσ using hpS
  replace hσ : ∀ a, (s (σ a)).val = p a := hσ
  have hp : Injective p := by
    intro a b hab
    by_contra hne
    have he := inter_mem (hpA a) (hab ▸ hpA b)
    rw [(hA hne).eq_bot] at he
    exact empty_notMem (p a).toFilter he
  have hσi : Injective σ := fun a b h ↦ hp (by rw [← hσ a, ← hσ b, h])
  have hfree (u : K) : extension p u.val ∉ range (pure : ℕ → Ultrafilter ℕ) := by
    rintro ⟨m, hm⟩
    have h1 : ({m} : Set ℕ) ∈ extension p u.val := hm ▸ Ultrafilter.mem_pure.2 rfl
    rw [mem_extension] at h1
    have h2 : {a | ({m} : Set ℕ) ∈ p a} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [← hσ a]
      exact StoneCechRemainder.notMem_of_finite _ (finite_singleton m)
    rw [h2] at h1
    exact empty_notMem u.val.toFilter h1
  have hacc (u : K) : (⟨extension p u.val, hfree u⟩ : K) ∈ acc s := by
    intro B hB
    have hJ : {a | B ∈ p a}.Infinite := infinite_of_mem u hB
    refine (hJ.image hσi.injOn).mono ?_
    rintro _ ⟨a, ha, rfl⟩
    change B ∈ (s (σ a)).val
    exact (hσ a).symm ▸ ha
  refine mk_le_of_injective (f := fun u : K ↦ (⟨⟨extension p u.val, hfree u⟩, hacc u⟩ : acc s))
    fun u v h ↦ Subtype.val_injective (extension_injective p A hA hpA ?_)
  have := congrArg (fun w : acc s ↦ w.val.val) h
  exact this

/-- A basic set of an infinite subset of `ℕ` has at least `#K` points, even after removing one. -/
theorem card_le_basicSet {A : Set ℕ} (hA : A.Infinite) (y : K) :
    #K ≤ #(StoneCechRemainder.basicSet A \ {y} : Set K) := by
  let e : ℕ ↪ A := hA.natEmbedding
  let p : ℕ → Ultrafilter ℕ := fun n ↦ pure (e n : ℕ)
  have hdisj : Pairwise (fun a b ↦ Disjoint ({(e a : ℕ)} : Set ℕ) {(e b : ℕ)}) := by
    intro a b hab
    simpa only [disjoint_singleton_left, mem_singleton_iff,
        imp_false] using fun h ↦ hab (e.injective (Subtype.val_injective h))
  have hpA : ∀ n, ({(e n : ℕ)} : Set ℕ) ∈ p n := fun n ↦ Ultrafilter.mem_pure.2 rfl
  have hfree (u : K) : extension p u.val ∉ range (pure : ℕ → Ultrafilter ℕ) := by
    rintro ⟨m, hm⟩
    have h1 : ({m} : Set ℕ) ∈ extension p u.val := hm ▸ Ultrafilter.mem_pure.2 rfl
    rw [mem_extension] at h1
    refine StoneCechRemainder.notMem_of_finite u ?_ h1
    refine Set.Subsingleton.finite fun a ha b hb ↦ e.injective (Subtype.val_injective ?_)
    have ha' : (e a : ℕ) = m := Ultrafilter.mem_pure.1 ha
    have hb' : (e b : ℕ) = m := Ultrafilter.mem_pure.1 hb
    rw [ha', hb']
  have hmem (u : K) : (⟨extension p u.val, hfree u⟩ : K) ∈ StoneCechRemainder.basicSet A := by
    change A ∈ extension p u.val
    rw [mem_extension]
    exact mem_of_superset univ_mem fun n _ ↦ Ultrafilter.mem_pure.2 (e n).property
  have hinj : Injective fun u : K ↦
      (⟨⟨extension p u.val, hfree u⟩, hmem u⟩ : StoneCechRemainder.basicSet A) :=
    fun u v h ↦ Subtype.val_injective (extension_injective p _ hdisj hpA
      (congrArg (fun w : StoneCechRemainder.basicSet A ↦ w.val.val) h))
  have hle := mk_le_of_injective hinj
  have hinf : (StoneCechRemainder.basicSet A).Infinite :=
    infinite_coe_iff.1 (infinite_iff.2 (aleph0_le_card_K.trans hle))
  rw [mk_sdiff_eq_left hinf]
  · exact hle
  · rw [mk_singleton]
    exact one_lt_aleph0.trans_le (aleph0_le_card_K.trans hle)

/-- A system of distinct representatives: at most `#K` sets, each with at least `#K` points, have
pairwise distinct representatives. -/
theorem exists_injective_mem {ι : Type} (A : ι → Set K) (hι : #ι ≤ #K)
    (hA : ∀ i, #K ≤ #(A i)) : ∃ x : ι → K, Injective x ∧ ∀ i, x i ∈ A i := by
  classical
  obtain ⟨j⟩ : Nonempty (ι ↪ NovakRecursion.Index #K) := by
    rw [← Cardinal.le_def, Cardinal.mk_ord_toType]
    exact hι
  let C : NovakRecursion.Index #K → Set K := fun a ↦
    if h : ∃ i, j i = a then A h.choose else univ
  have hC : ∀ a, #K ≤ #(C a) := by
    intro a
    by_cases h : ∃ i, j i = a
    · simp only [C, dite_eq_left h]
      exact hA _
    · simp only [C, dite_eq_right h, mk_univ, le_refl]
  refine ⟨fun i ↦ NovakRecursion.points #K aleph0_le_card_K id C hC (j i),
    (NovakRecursion.points_injective _ _ _ _ _).comp j.injective, fun i ↦ ?_⟩
  have h := (NovakRecursion.points_spec #K aleph0_le_card_K id C hC (j i)).1
  have hex : ∃ i', j i' = j i := ⟨i, rfl⟩
  have hch : hex.choose = i := j.injective hex.choose_spec
  have hCj : C (j i) = A i := by
    simp only [C, dite_eq_left hex, hch]
  exact hCj ▸ h

/-- The requirements: a sequence, a subset of `ℕ` and a point. -/
abbrev Q : Type := (ℕ → K) × Set ℕ × K

/-- There are at most `#K` requirements. -/
theorem card_Q_le : #Q ≤ #K := by
  have h1 : #(ℕ → K) = #K := by
    rw [mk_arrow, mk_nat, card_K, lift_id, lift_id, ← power_mul, continuum_mul_aleph0]
  have h2 : #(Set ℕ) ≤ #K := by
    rw [mk_set, mk_nat, two_power_aleph0, card_K]
    exact (cantor _).le
  simp only [Q, mk_prod, lift_id]
  calc #(ℕ → K) * (#(Set ℕ) * #K) ≤ #K * (#K * #K) := by gcongr; exact h1.le
    _ = #K := by rw [mul_eq_self aleph0_le_card_K, mul_eq_self aleph0_le_card_K]

/-- The requirements together with a reserve copy of `K` still number at most `#K`. -/
theorem card_index_le : #(Q ⊕ K) ≤ #K := by
  rw [mk_sum, lift_id, lift_id]
  calc #Q + #K ≤ #K + #K := by gcongr; exact card_Q_le
    _ = #K := add_eq_self aleph0_le_card_K

/-- The key bijection of the base space: every basic set (minus a point) meets, in some point
`v`, the preimage of the accumulation points of any injective sequence. -/
theorem exists_psi : ∃ ψ : K ≃ K, ∀ s : ℕ → K, Injective s → ∀ A : Set ℕ, A.Infinite →
    ∀ y : K, ∃ v ∈ StoneCechRemainder.basicSet A, v ≠ y ∧ ψ v ∈ acc s := by
  classical
  let availV : Q ⊕ K → Set K := fun i ↦ match i with
    | .inl q => if q.2.1.Infinite then StoneCechRemainder.basicSet q.2.1 \ {q.2.2} else univ
    | .inr _ => univ
  let availW : Q ⊕ K → Set K := fun i ↦ match i with
    | .inl q => if Injective q.1 then acc q.1 else univ
    | .inr _ => univ
  have hV : ∀ i, #K ≤ #(availV i) := by
    rintro (q | k)
    · by_cases h : q.2.1.Infinite
      · simp only [availV, ite_eq_left h]
        exact card_le_basicSet h _
      · simp only [availV, ite_eq_right h, mk_univ, le_refl]
    · simp only [availV, mk_univ, le_refl]
  have hW : ∀ i, #K ≤ #(availW i) := by
    rintro (q | k)
    · by_cases h : Injective q.1
      · simp only [availW, ite_eq_left h]
        exact card_le_acc h
      · simp only [availW, ite_eq_right h, mk_univ, le_refl]
    · simp only [availW, mk_univ, le_refl]
  obtain ⟨x, hx, hxV⟩ := exists_injective_mem availV card_index_le hV
  obtain ⟨z, hz, hzW⟩ := exists_injective_mem availW card_index_le hW
  let S : Set K := range (x ∘ Sum.inl)
  let e : Q ≃ S := Equiv.ofInjective _ (hx.comp Sum.inl_injective)
  let f : S ↪ K := ⟨fun a ↦ z (.inl (e.symm a)), fun a b h ↦
    e.symm.injective (Sum.inl_injective (hz h))⟩
  have hSc : #(Sᶜ : Set K) = #K := by
    refine le_antisymm (mk_set_le _) (mk_le_of_injective
      (f := fun k : K ↦ (⟨x (.inr k), ?_⟩ : (Sᶜ : Set K))) ?_)
    · rintro ⟨q, hq⟩
      exact Sum.inl_ne_inr (hx hq)
    · intro k l h
      exact Sum.inr_injective (hx (congrArg Subtype.val h))
  have hfc : #((range f)ᶜ : Set K) = #K := by
    refine le_antisymm (mk_set_le _) (mk_le_of_injective
      (f := fun k : K ↦ (⟨z (.inr k), ?_⟩ : ((range f)ᶜ : Set K))) ?_)
    · rintro ⟨a, ha⟩
      exact Sum.inl_ne_inr (hz ha)
    · intro k l h
      exact Sum.inr_injective (hz (congrArg Subtype.val h))
  obtain ⟨ψ, hψ⟩ := Cardinal.extend_function f (Cardinal.eq.1 (hSc.trans hfc.symm))
  refine ⟨ψ, fun s hs A hA y ↦ ?_⟩
  let q : Q := (s, A, y)
  have h1 : x (.inl q) ∈ StoneCechRemainder.basicSet A \ {y} := by
    have := hxV (.inl q)
    simpa only [availV, q, ite_eq_left hA] using this
  have h2 : z (.inl q) ∈ acc s := by
    have := hzW (.inl q)
    simpa only [availW, q, ite_eq_left hs] using this
  refine ⟨x (.inl q), h1.1, h1.2, ?_⟩
  have h3 := hψ (e q)
  have he : ((e q : S) : K) = x (.inl q) := rfl
  rw [he] at h3
  rw [h3]
  change z (.inl (e.symm (e q))) ∈ acc s
  rw [e.symm_apply_apply]
  exact h2

open AlexandroffDuplicate (outer fst mem_nhds_inner_iff outer_inj isOpen_singleton_outer)

/-- Every basic set of an infinite subset of `ℕ` has a point other than a given one. -/
theorem exists_mem_basicSet_ne {A : Set ℕ} (hA : A.Infinite) (y : K) :
    ∃ z ∈ StoneCechRemainder.basicSet A, z ≠ y := by
  have hne : (StoneCechRemainder.basicSet A \ {y}).Nonempty := by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
    exact fun h0 ↦ mk_ne_zero K (nonpos_iff_eq_zero.1 (h0 ▸ card_le_basicSet hA y))
  obtain ⟨z, hz, hzy⟩ := hne
  exact ⟨z, hz, hzy⟩

/-- A neighbourhood of an inner point contains everything over a basic set, except one outer
point. -/
theorem exists_basicSet_of_mem_nhds {y : K} {s : Set X}
    (hs : s ∈ 𝓝 (AlexandroffDuplicate.inner y)) :
    ∃ A : Set ℕ, A ∈ y.val ∧
      ∀ q : X, fst q ∈ StoneCechRemainder.basicSet A → q ≠ outer y → q ∈ s := by
  obtain ⟨W, hW, hWs⟩ := mem_nhds_inner_iff.1 hs
  obtain ⟨_, ⟨A, rfl⟩, hyA, hAW⟩ :=
    StoneCechRemainder.isTopologicalBasis_basic.mem_nhds_iff.1 hW
  exact ⟨A, hyA, fun q hq hqy ↦ hWs q (hAW hq) hqy⟩

/-- A closed subset of the duplicate containing every outer point is everything. -/
theorem eq_univ_of_outer_subset {G : Set X} (hG : IsClosed G) (h : ∀ y, outer y ∈ G) :
    G = Set.univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  induction p using AlexandroffDuplicate.induction with
  | outer y => exact h y
  | inner y =>
    by_contra hy
    obtain ⟨A, hyA, hAs⟩ := exists_basicSet_of_mem_nhds (hG.isOpen_compl.mem_nhds hy)
    obtain ⟨z, hz, hzy⟩ := exists_mem_basicSet_ne (infinite_of_mem y hyA) y
    exact hAs (outer z) hz (fun he ↦ hzy (outer_inj.1 he)) (h z)

/-- An inner point accumulating along a sequence in one layer of a closed set lies in it. -/
theorem inner_mem_of_acc {G : Set X} (hG : IsClosed G) {s : ℕ → K} (hs : Injective s)
    {b : Bool} (hsG : ∀ n, ((s n, b) : K × Bool) ∈ G) {w : K} (hw : w ∈ acc s) :
    AlexandroffDuplicate.inner w ∈ G := by
  by_contra hc
  obtain ⟨A, hwA, hAs⟩ := exists_basicSet_of_mem_nhds (hG.isOpen_compl.mem_nhds hc)
  have hbad : {n | ((s n, b) : K × Bool) = outer w}.Finite := by
    refine Set.Subsingleton.finite fun m hm n hn ↦ hs ?_
    have := hm.trans hn.symm
    exact congrArg Prod.fst this
  obtain ⟨n, hn, hnb⟩ := ((hw A hwA).sdiff hbad).nonempty
  exact hAs (s n, b) hn hnb (hsG n)

/-- The layer-swapping bijection of the duplicate built from a bijection `ψ` of the base: inner
points go to the outer point above them, outer points to the inner point over their image. -/
def swapAux (ψ : K ≃ K) : K × Bool ≃ K × Bool where
  toFun p := if p.2 then (ψ p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (ψ.symm p.1, true)
  left_inv := by rintro ⟨y, (_ | _)⟩ <;> simp
  right_inv := by rintro ⟨y, (_ | _)⟩ <;> simp

/-- The layer-swapping bijection, as a map of the duplicate. -/
def swap (ψ : K ≃ K) : X ≃ X := swapAux ψ

/-- `swap ψ` sends an inner point to the outer point above it. -/
@[simp] theorem swap_inner (ψ : K ≃ K) (y : K) :
    swap ψ (AlexandroffDuplicate.inner y) = outer y := rfl

/-- `swap ψ` sends the outer point over `y` to the inner point over `ψ y`. -/
@[simp] theorem swap_outer (ψ : K ≃ K) (y : K) :
    swap ψ (outer y) = AlexandroffDuplicate.inner (ψ y) := rfl

/-- The main step: if `ψ` has the property of `exists_psi`, a set closed both in the duplicate
topology and in its transport by `swap ψ` is finite or everything. -/
theorem finite_or_eq_univ {ψ : K ≃ K} (hψ : ∀ s : ℕ → K, Injective s → ∀ A : Set ℕ,
    A.Infinite → ∀ y : K, ∃ v ∈ StoneCechRemainder.basicSet A, v ≠ y ∧ ψ v ∈ acc s)
    {G : Set X} (hG : IsClosed G) (hF : IsClosed (swap ψ ⁻¹' G : Set X))
    (hinf : (swap ψ ⁻¹' G : Set X).Infinite) : (swap ψ ⁻¹' G : Set X) = Set.univ := by
  by_contra hne
  by_cases hall : ∀ y, AlexandroffDuplicate.inner y ∈ (swap ψ ⁻¹' G : Set X)
  · exact hne (by rw [eq_univ_of_outer_subset hG hall, preimage_univ])
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  obtain ⟨A, hyA, hAs⟩ := exists_basicSet_of_mem_nhds (hF.isOpen_compl.mem_nhds hy)
  have hGinf : G.Infinite := fun hfin ↦ hinf (hfin.preimage (swap ψ).injective.injOn)
  obtain ⟨b, hb⟩ : ∃ b : Bool, {z : K | ((z, b) : K × Bool) ∈ G}.Infinite := by
    by_contra hfin
    push Not at hfin
    refine hGinf ((finite_iUnion fun b ↦ (hfin b).image fun z ↦ ((z, b) : K × Bool)).subset ?_)
    rintro ⟨z, c⟩ hz
    exact mem_iUnion.2 ⟨c, z, hz, rfl⟩
  let s : ℕ → K := fun n ↦ (hb.natEmbedding _ n : K)
  have hs : Injective s := Subtype.val_injective.comp (hb.natEmbedding _).injective
  have hsG : ∀ n, ((s n, b) : K × Bool) ∈ G := fun n ↦ (hb.natEmbedding _ n).property
  obtain ⟨v, hvA, hvy, hvs⟩ := hψ s hs A (infinite_of_mem y hyA) y
  have hG' : AlexandroffDuplicate.inner (ψ v) ∈ G := inner_mem_of_acc hG hs hsG hvs
  refine hAs (outer v) hvA (fun he ↦ hvy (outer_inj.1 he)) ?_
  change swap ψ (outer v) ∈ G
  rw [swap_outer]
  exact hG'

/-- The second topology: the duplicate topology transported by `swap ψ`. -/
abbrev tau' (ψ : K ≃ K) : TopologicalSpace X := TopologicalSpace.induced (swap ψ) inferInstance

/-- `swap ψ` is a homeomorphism from the transported topology to the duplicate topology; we
record its inverse, from the duplicate topology to the transported one. -/
def homeo (ψ : K ≃ K) : @Homeomorph X X _ (tau' ψ) :=
  @Homeomorph.mk X X _ (tau' ψ) (swap ψ).symm
    (continuous_induced_rng.2 (by
      have : (swap ψ ∘ (swap ψ).symm) = id := funext (swap ψ).apply_symm_apply
      change Continuous (swap ψ ∘ (swap ψ).symm)
      rw [this]
      exact continuous_id))
    continuous_induced_dom

/-- **TBE-OP-2572** holds: the Alexandroff duplicate of `ω*` carries two homeomorphic compact
Hausdorff topologies, its own and its transport by `swap ψ`, that are `T₁`-complementary. -/
theorem proved :
    OpenProblems.Opit1SetTheoretic.WatsonHomeomorphicCompactHausdorffT1Complementary := by
  obtain ⟨ψ, hψ⟩ := exists_psi
  have hT2' : @T2Space X (tau' ψ) := @Homeomorph.t2Space X X _ (tau' ψ) _ (homeo ψ)
  refine ⟨X, inferInstance, tau' ψ, Infinite.of_injective AlexandroffDuplicate.inner
    (fun a b hab ↦ AlexandroffDuplicate.inner_inj.1 hab), inferInstance, inferInstance,
    @Homeomorph.compactSpace X X _ (tau' ψ) _ (homeo ψ), hT2', ⟨homeo ψ⟩, ?_,
    fun U ↦ ⟨fun ⟨hU, hU'⟩ ↦ ?_, ?_⟩⟩
  · refine @discreteTopology_iff_isOpen_singleton X (_ ⊓ tau' ψ) |>.2 fun p ↦ ?_
    induction p using AlexandroffDuplicate.induction with
    | outer y => exact TopologicalSpace.le_def.1 inf_le_left _ (isOpen_singleton_outer y)
    | inner y =>
      refine TopologicalSpace.le_def.1 inf_le_right _ ?_
      have he : ({AlexandroffDuplicate.inner y} : Set X) = swap ψ ⁻¹' {outer y} := by
        ext p
        simp only [mem_singleton_iff, mem_preimage]
        rw [← swap_inner ψ y]
        exact (swap ψ).injective.eq_iff.symm
      rw [he]
      exact isOpen_induced (isOpen_singleton_outer y)
  · by_contra hc
    rw [not_or] at hc
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU'
    have hF : (swap ψ ⁻¹' Oᶜ : Set X) = Uᶜ := by rw [preimage_compl]; exact congrArg _ hOU
    have := finite_or_eq_univ hψ hO.isClosed_compl (hF ▸ hU.isClosed_compl) (hF ▸ hc.2)
    rw [hF, compl_univ_iff] at this
    exact hc.1 this
  · rintro (rfl | hfin)
    · exact ⟨isOpen_empty, @isOpen_empty X (tau' ψ)⟩
    · refine ⟨?_, ?_⟩
      · rw [← isClosed_compl_iff]
        exact hfin.isClosed
      · rw [← @isClosed_compl_iff X (tau' ψ)]
        exact @Set.Finite.isClosed X (tau' ψ) _ _ hfin

end TopologyByExample.OpenProblems.Solutions.TbeOp2572

end
end _Consolidated_006

-- Source: TbeOp3408.lean
section _Consolidated_007

/-!
# TBE-OP-3408: every countable graph is an induced subgraph of the complementation graph

Watson (in *Open Problems in Topology*, eds. van Mill and Reed, 1990, Chapter 4, §12,
Problem 101, printed p. 67, read directly) asks whether the graph on the topologies on the
integers, with an edge between two topologies exactly when they are complementary in the lattice
of topologies, contains a copy of every countable graph. The answer is yes, even for induced copies
(`TopologyByExample.OpenProblems.Solutions.TbeOp3408.proved`). Mathlib orders topologies the other
way round (`⊥` is the discrete topology and `⊓` the classical join), but the pair of conditions
`t ⊓ s = ⊥` and `t ⊔ s = ⊤` is symmetric under this reversal, so it is exactly complementarity.

For a subgroup `H` of an abelian group `W`, the *coset topology* `cosetTopology H` has as open
sets the unions of cosets of `H`. If `H ∩ K = 0` and `H + K = W`, the coset topologies of `H` and
`K` are complementary (`isCompl_of`); if `H ∩ K ≠ 0` they are not (`not_inf_eq_bot`). Given a
countable graph with vertex set `V`, an injection `e : V → ℚ` and the index set `J` consisting of
one distinguished coordinate and one coordinate for each ordered pair of distinct non-adjacent
vertices, each vertex `v` gets a subgroup `H v` of `J →₀ ℚ × ℚ`: at each coordinate, the line
through the origin with slope `e v`, except that at the coordinate of a pair `(a, b)` the vertex
`b` gets the slope `e a`. Adjacent vertices then have different slopes everywhere, and
non-adjacent ones share a line at their own coordinate. The topologies are moved to `ℕ` along a
bijection.

The construction was proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by the
agents and by Lean; no published source recording this answer was found. The argument is
elementary for the question as printed. Not claimed as new (it may well be known); not checked by
a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Function Set Topology

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3408

section Coset

variable {W : Type*} [AddCommGroup W]

/-- The topology whose open sets are the unions of cosets of the subgroup `H`. -/
@[instance_reducible]
def cosetTopology (H : AddSubgroup W) : TopologicalSpace W where
  IsOpen U := ∀ w ∈ U, ∀ h ∈ H, w + h ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht w hw h hh := ⟨hs w hw.1 h hh, ht w hw.2 h hh⟩
  isOpen_sUnion S hS w hw h hh := by
    obtain ⟨s, hs, hws⟩ := hw
    exact ⟨s, hs, hS s hs w hws h hh⟩

/-- The coset topology of a smaller subgroup is finer. -/
theorem cosetTopology_le {H K : AddSubgroup W} (hKH : K ≤ H) :
    cosetTopology K ≤ cosetTopology H :=
  TopologicalSpace.le_def.2 fun _ hU w hw h hh ↦ hU w hw h (hKH hh)

/-- A coset topology is discrete only for the trivial subgroup. -/
theorem eq_zero_of_cosetTopology_eq_bot {H : AddSubgroup W} (hH : cosetTopology H = ⊥)
    {h : W} (hh : h ∈ H) : h = 0 := by
  have : IsOpen[cosetTopology H] ({0} : Set W) := by
    rw [hH]; exact @isOpen_discrete W (⊥ : TopologicalSpace W) (discreteTopology_bot W) {0}
  simpa only [zero_add, mem_singleton_iff] using this 0 rfl h hh

/-- A subgroup is determined by its coset topology. -/
theorem cosetTopology_injective : Injective (cosetTopology (W := W)) := by
  have key : ∀ H K : AddSubgroup W, cosetTopology H = cosetTopology K → K ≤ H := by
    intro H K hHK k hk
    have hopen : IsOpen[cosetTopology K] (H : Set W) := by
      rw [← hHK]; exact fun w hw h hh ↦ H.add_mem hw hh
    simpa only [zero_add, SetLike.mem_coe] using hopen 0 H.zero_mem k hk
  exact fun H K hHK ↦ le_antisymm (key K H hHK.symm) (key H K hHK)

/-- Complementary subgroups give complementary coset topologies. -/
theorem isCompl_of {H K : AddSubgroup W} (hi : ∀ w ∈ H, w ∈ K → w = 0)
    (hs : ∀ w, ∃ a ∈ H, ∃ b ∈ K, w = a + b) :
    cosetTopology H ⊓ cosetTopology K = ⊥ ∧ cosetTopology H ⊔ cosetTopology K = ⊤ := by
  refine ⟨eq_bot_of_singletons_open fun w ↦ ?_, le_antisymm le_top ?_⟩
  · have hH : IsOpen[cosetTopology H] {x | x - w ∈ H} := fun x hx h hh ↦ by
      simpa only [mem_ofPred_eq, add_sub_right_comm] using H.add_mem hx hh
    have hK : IsOpen[cosetTopology K] {x | x - w ∈ K} := fun x hx h hh ↦ by
      simpa only [mem_ofPred_eq, add_sub_right_comm] using K.add_mem hx hh
    have hHK := @IsOpen.inter W (cosetTopology H ⊓ cosetTopology K) _ _
      (TopologicalSpace.le_def.1
        (inf_le_left : cosetTopology H ⊓ cosetTopology K ≤ cosetTopology H) _ hH)
      (TopologicalSpace.le_def.1
        (inf_le_right : cosetTopology H ⊓ cosetTopology K ≤ cosetTopology K) _ hK)
    convert hHK using 1
    ext x
    simp only [mem_singleton_iff, mem_inter_iff]
    exact ⟨fun h ↦ by simp [h], fun h ↦ sub_eq_zero.1 (hi _ h.1 h.2)⟩
  · refine TopologicalSpace.le_def.2 fun U hU ↦ (TopologicalSpace.isOpen_top_iff U).2 ?_
    rw [isOpen_sup] at hU
    rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    refine Or.inr (eq_univ_of_forall fun y ↦ ?_)
    obtain ⟨a, ha, b, hb, hab⟩ := hs (y - x)
    have := hU.2 _ (hU.1 x hx a ha) b hb
    rwa [add_assoc, ← hab, add_sub_cancel] at this

/-- Subgroups meeting in a nonzero element give coset topologies that are not complementary. -/
theorem not_inf_eq_bot {H K : AddSubgroup W} {w : W} (hw : w ≠ 0) (hH : w ∈ H) (hK : w ∈ K) :
    ¬ cosetTopology H ⊓ cosetTopology K = ⊥ := fun h ↦ by
  have hle : cosetTopology (H ⊓ K) ≤ cosetTopology H ⊓ cosetTopology K :=
    le_inf (cosetTopology_le inf_le_left) (cosetTopology_le inf_le_right)
  rw [h, le_bot_iff] at hle
  exact hw (eq_zero_of_cosetTopology_eq_bot hle ⟨hH, hK⟩)

end Coset

section Transport

/-- Moving topologies along an equivalence is an order isomorphism of the lattices of
topologies. -/
def transport {α β : Type*} (σ : α ≃ β) : TopologicalSpace α ≃o TopologicalSpace β where
  toFun t := t.coinduced σ
  invFun t := t.coinduced σ.symm
  left_inv t := by
    change (t.coinduced σ).coinduced σ.symm = t
    rw [coinduced_compose, σ.symm_comp_self, coinduced_id]
  right_inv t := by
    change (t.coinduced σ.symm).coinduced σ = t
    rw [coinduced_compose, σ.self_comp_symm, coinduced_id]
  map_rel_iff' {s t} := by
    refine ⟨fun h ↦ ?_, fun h ↦ coinduced_mono h⟩
    have := coinduced_mono (f := σ.symm) h
    simp only [Equiv.coe_fn_mk, coinduced_compose, σ.symm_comp_self, coinduced_id] at this
    exact this

end Transport

section Graph

variable {V : Type} (E : V → V → Prop)

/-- The coordinates: one distinguished coordinate, and one for each ordered pair of distinct
non-adjacent vertices. -/
abbrev Coord := Option {p : V × V // p.1 ≠ p.2 ∧ ¬ E p.1 p.2}

open Classical in
/-- The slope given to the vertex `v` at a coordinate. -/
noncomputable def slope (e : V → ℚ) (v : V) : Coord E → ℚ
  | none => e v
  | some p => if v = p.val.snd then e p.val.fst else e v

/-- The subgroup of `Coord E →₀ ℚ × ℚ` of the vertex `v`: at every coordinate, the line through
the origin with the slope of `v`. -/
def lineSubgroup (e : V → ℚ) (v : V) : AddSubgroup (Coord E →₀ ℚ × ℚ) where
  carrier := {w | ∀ j, (w j).2 = slope E e v j * (w j).1}
  add_mem' {a b} ha hb j := by simp only [Finsupp.coe_add, Pi.add_apply, Prod.snd_add, ha j, hb j,
      Prod.fst_add, mul_add]
  zero_mem' j := by simp only [Finsupp.coe_zero, Pi.zero_apply, Prod.snd_zero, Prod.fst_zero,
      mul_zero]
  neg_mem' {a} ha j := by simp only [Finsupp.coe_neg, Pi.neg_apply, Prod.snd_neg, ha j,
      Prod.fst_neg, mul_neg]

variable {E}

/-- A point of the line of `v` at a single coordinate lies in the subgroup of `v`. -/
theorem single_mem_lineSubgroup {e : V → ℚ} {v : V} {j : Coord E} {x : ℚ} :
    Finsupp.single j (x, slope E e v j * x) ∈ lineSubgroup E e v := by
  intro i
  rcases eq_or_ne j i with rfl | h
  · simp only [Finsupp.single_eq_same]
  · simp only [ne_eq, h, not_false_eq_true, Finsupp.single_eq_of_ne', Prod.snd_zero, Prod.fst_zero,
      mul_zero]

/-- Adjacent vertices have different slopes at every coordinate. -/
theorem slope_ne {e : V → ℚ} (he : Injective e) (hs : ∀ u v, E u v → E v u) {u v : V}
    (huv : E u v) (hne : u ≠ v) (j : Coord E) : slope E e u j ≠ slope E e v j := by
  rcases j with _ | ⟨⟨a, b⟩, hab, hn⟩
  · exact he.ne hne
  simp only [slope]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hne
  · intro h; subst h1; exact hn (he h ▸ hs _ _ huv)
  · intro h; subst h2; exact hn (he h.symm ▸ huv)
  · exact he.ne hne

/-- Vertices with different slopes everywhere have subgroups meeting only in `0`. -/
theorem inter_eq_zero {e : V → ℚ} {u v : V} (hsl : ∀ j, slope E e u j ≠ slope E e v j)
    {w : Coord E →₀ ℚ × ℚ} (hu : w ∈ lineSubgroup E e u) (hv : w ∈ lineSubgroup E e v) :
    w = 0 := by
  ext j
  · have h := (hu j).symm.trans (hv j)
    rw [← sub_eq_zero, ← sub_mul, mul_eq_zero] at h
    exact h.resolve_left (sub_ne_zero.2 (hsl j))
  · have h := (hu j).symm.trans (hv j)
    rw [← sub_eq_zero, ← sub_mul, mul_eq_zero] at h
    simp only [hu j, h.resolve_left (sub_ne_zero.2 (hsl j)), mul_zero, Finsupp.coe_zero,
        Pi.zero_apply, Prod.snd_zero]

/-- Vertices with different slopes everywhere have subgroups spanning the whole group. -/
theorem mem_sup {e : V → ℚ} {u v : V} (hsl : ∀ j, slope E e u j ≠ slope E e v j)
    (w : Coord E →₀ ℚ × ℚ) : w ∈ lineSubgroup E e u ⊔ lineSubgroup E e v := by
  induction w using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single j p =>
    obtain ⟨x, y⟩ := p
    set r := slope E e u j
    set s := slope E e v j
    have hrs : r - s ≠ 0 := sub_ne_zero.2 (hsl j)
    set α := (y - s * x) / (r - s)
    have hsplit : Finsupp.single j (x, y) =
        Finsupp.single j (α, r * α) + Finsupp.single j (x - α, s * (x - α)) := by
      rw [← Finsupp.single_add]
      congr 1
      have hα : (r - s) * α = y - s * x := mul_div_cancel₀ _ hrs
      ext
      · simp only [Prod.mk_add_mk, add_sub_cancel]
      · change y = r * α + s * (x - α)
        linear_combination -hα
    rw [hsplit]
    exact add_mem (AddSubgroup.mem_sup_left single_mem_lineSubgroup)
      (AddSubgroup.mem_sup_right single_mem_lineSubgroup)

end Graph

open TopologyByExample.OpenProblems.Opit1SetTheoretic

/-- **TBE-OP-3408** (Watson, Problem 101), answered positively: every countable simple graph is
an induced subgraph of the graph of topologies on `ℕ` with complementary topologies adjacent. -/
theorem proved : WatsonComplementationGraphUniversalCountable := by
  intro V E hV hirr hsymm
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat V
  set e : V → ℚ := fun v ↦ (n v : ℚ)
  have he : Injective e := fun a b h ↦ hn (Nat.cast_injective (R := ℚ) h)
  let : Encodable (Coord E →₀ ℚ × ℚ) := Encodable.ofCountable _
  let := Denumerable.ofEncodableOfInfinite (Coord E →₀ ℚ × ℚ)
  set T := transport (Denumerable.eqv (Coord E →₀ ℚ × ℚ))
  set τ : V → TopologicalSpace (Coord E →₀ ℚ × ℚ) := fun v ↦ cosetTopology (lineSubgroup E e v)
  have hbase (v : V) : Finsupp.single none (1, e v) ∈ lineSubgroup E e v := by
    have := single_mem_lineSubgroup (E := E) (e := e) (v := v) (j := none) (x := 1)
    simpa only [ne_eq, slope, mul_one] using this
  refine ⟨fun v ↦ T (τ v), fun u v huv ↦ ?_, fun u v ↦ ?_⟩
  · by_contra hne
    have h := cosetTopology_injective (T.injective huv) ▸ hbase u
    have := h none
    simp only [ne_eq, Finsupp.single_eq_same, slope, mul_one] at this
    exact hne (he (by linarith))
  rw [← T.map_inf, ← T.map_sup, ← T.map_bot, ← T.map_top, T.injective.eq_iff,
    T.injective.eq_iff]
  constructor
  · intro huv
    have hne : u ≠ v := fun h ↦ hirr u (h ▸ huv)
    have hsl := slope_ne he hsymm huv hne
    refine isCompl_of (fun w hu hv ↦ inter_eq_zero hsl hu hv) fun w ↦ ?_
    exact AddSubgroup.mem_sup.1 (mem_sup hsl w) |>.imp fun a ⟨ha, b, hb, h⟩ ↦ ⟨ha, b, hb, h.symm⟩
  · rintro ⟨hinf, -⟩
    by_contra huv
    by_cases hne : u = v
    · subst hne
      exact not_inf_eq_bot (w := Finsupp.single none (1, e u)) (by simp) (hbase u) (hbase u) hinf
    · set j : Coord E := some ⟨(u, v), hne, huv⟩
      have hj : slope E e v j * 1 = slope E e u j * 1 := by simp only [slope, ↓reduceIte, mul_one,
          hne, j]
      refine not_inf_eq_bot (w := Finsupp.single j (1, slope E e u j * 1)) (by simp)
        single_mem_lineSubgroup ?_ hinf
      rw [← hj]
      exact single_mem_lineSubgroup

end TopologyByExample.OpenProblems.Solutions.TbeOp3408

end
end _Consolidated_007

-- Source: TbeOp3677.lean
section _Consolidated_008

/-!
# Resolution of TBE-OP-3677 (Reed's Problem 5.2 on pseudocompact Moore extensions)

Applies Theorem 2.4 of P. Simon and G. Tironi, *First countable extensions of regular spaces*,
Proc. Amer. Math. Soc. 132 (2004), no. 9, 2783–2792 (formalized in
`TopologyByExample.Theorems.SimonTironiMooreExtension`) to prove
`ReedLocallyCompactSeparableMooreDenseInPseudocompactMoore`: every locally compact, separable
Moore space embeds densely in a pseudocompact Moore space.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open TopologyByExample.OpenProblems.Opit1SetTheoretic
open TopologyByExample.SimonTironiMoore

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3677

/-- Every locally compact, separable Moore space embeds densely into a pseudocompact Moore space
(Simon–Tironi 2004, Theorem 2.4; resolves Reed's Problem 5.2, `TBE-OP-3677`). -/
theorem proved : ReedLocallyCompactSeparableMooreDenseInPseudocompactMoore := by
  intro X _ ⟨hreg, ht1, 𝒢, hcov, hdev⟩ hlc hsep
  obtain ⟨Y, instY, e, hregY, ht1Y, ⟨ℋ, hcovY, hdevY⟩, hpseudoY, hemb, hdense⟩ :=
    exists_pseudocompact_moore_extension X 𝒢 hcov hdev
  exact ⟨Y, instY, e, ⟨hregY, ht1Y, ℋ, hcovY, hdevY⟩, hpseudoY, hemb, hdense⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp3677

end
end _Consolidated_008

-- Source: Toronto.lean
section _Consolidated_009

/-!
# An ω-Toronto space

We formalize Gruenhage and Moore, *Countable Toronto spaces*, Fund. Math. 163
(2000), 143–162, §§2–3, especially Theorems 2.10 and 3.1
and Corollary 3.2. We use a direct decomposition of subspaces into sums,
with the singleton at level zero.

The space is the disjoint sum of spaces of increasing finite rank. At each
successor level we take copies of the preceding level indexed by ω^ω and
add an apex. A neighborhood of the apex must contain whole branches except
on a set of indices of smaller order type. This condition survives repeating
and reordering indices as in `reindex`.

Each finite level absorbs countably many lower pieces. To see what happens
in an arbitrary subspace, decompose its traces on the branches first.
At the apex choose the greatest height for which the corresponding pieces
meet a set of branches of full order type. Reindex those pieces and use
absorption to group the lower ones with them. This recovers a whole level.
The remaining pieces split off as a disjoint sum. Thus every subspace of
rank ω is a sum of pieces of unbounded finite heights, and any two such
sums absorb each other.

Written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
-/

open Set Function Topology TopologicalSpace
open Ordinal hiding univ
open scoped Ordinal Cardinal

namespace TopologyByExample.OpenProblems.Solutions.Toronto

/-! ## The index ideal -/

private noncomputable abbrev θ := (ω ^ ω : Ordinal.{0})
private abbrev J := θ.ToType
private def Small (s : Set J) := typeLT s < θ

private theorem ltθ : ω < θ := by
  simpa only [opow_one] using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0

private theorem mul_ltθ {a b : Ordinal.{0}} (ha : a < θ) (hb : b < θ) :
    a * b < θ := by
  have hm := isPrincipal_mul_omega0_opow_opow (1 : Ordinal.{0})
  rw [opow_one] at hm
  exact hm ha hb

private instance : Countable J := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  exact (card_opow_le _ _).trans (by simp only [card_omega0, max_self, Std.le_refl])

private theorem ord_le {X Y : Type} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] (e : X → Y) (he : StrictMono e) :
    typeLT X ≤ typeLT Y :=
  (show ((· < ·) : X → X → Prop) ↪r ((· < ·) : Y → Y → Prop) from
    ⟨⟨e, he.injective⟩, he.lt_iff_lt⟩).ordinal_type_le

private theorem Small.subset {s t : Set J} (ht : Small t) (hst : s ⊆ t) : Small s :=
  (ord_le (Set.inclusion hst) fun _ _ h => h).trans_lt ht

private theorem large : ¬ Small univ := by
  intro h
  exact lt_irrefl θ <| (type_toType θ).symm.le.trans_lt <|
    (ord_le (fun x : J => (⟨x, mem_univ x⟩ : (univ : Set J))) fun _ _ h => h).trans_lt h

private theorem small_singleton (j : J) : Small {j} := by
  apply lt_of_le_of_lt _ ltθ
  rw [← type_nat_lt]
  exact ord_le (fun _ => 0) fun x y h => (h.ne (Subsingleton.elim x y)).elim

private theorem small_empty : Small ∅ := by
  obtain ⟨f⟩ := type_le_iff.mp (type_nat_lt.trans_le (ltθ.le.trans (type_toType θ).symm.le))
  exact (small_singleton (f 0)).subset (empty_subset _)

/-- Round a point up to the next point of s, using top past the end. -/
private theorem round_up (s : Set J) :
    ∃ p : J → WithTop s, Monotone p ∧ ∀ x y, x < y → x ∈ s → p x < p y := by
  have pick (x : J) : ∃ z : WithTop s, ∀ a : s, z ≤ a ↔ x ≤ a.val := by
    by_cases h : ∃ a : s, x ≤ a.val
    · obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min {b : s | x ≤ b.val} h
      exact ⟨a, fun b => WithTop.coe_le_coe.trans
        ⟨fun hab => le_trans ha hab, fun hb => le_of_not_gt (hmin b hb)⟩⟩
    · exact ⟨⊤, fun a => iff_of_false (not_le_of_gt (WithTop.coe_lt_top a))
        (fun ha => h ⟨a, ha⟩)⟩
  choose p hp using pick
  refine ⟨p, fun x y h => ?_, fun x y h hx => ?_⟩
  · generalize he : p y = z
    cases z with
    | top => exact le_top
    | coe a => exact (hp _ _).mpr (h.trans ((hp _ a).mp he.le))
  · let a : s := ⟨x, hx⟩
    exact lt_of_le_of_lt ((hp x a).mpr le_rfl)
      (lt_of_not_ge fun hy => h.not_ge ((hp y a).mp hy))

private theorem Small.union {s t : Set J} (hs : Small s) (ht : Small t) :
    Small (s ∪ t) := by
  obtain ⟨p, hp, hp'⟩ := round_up s
  obtain ⟨q, _, hq'⟩ := round_up t
  let e (x : ↥(s ∪ t)) := toLex (p x.val, q x.val)
  have he : StrictMono e := by
    intro x y h
    apply Prod.Lex.lt_iff.mpr
    rcases (hp (show x.val ≤ y.val from h.le)).eq_or_lt with he|hl
    · right
      exact ⟨he, hq' _ _ h (x.property.resolve_left fun hx => (hp' _ _ h hx).ne he)⟩
    · exact .inl hl
  apply lt_of_le_of_lt (ord_le e he)
  rw [type_lt_prod_lex, type_lt_withTop, type_lt_withTop, ← Order.succ_eq_add_one,
    ← Order.succ_eq_add_one]
  have h := isSuccLimit_opow one_lt_omega0 (isSuccLimit_omega0.{0})
  exact mul_ltθ (h.succ_lt ht) (h.succ_lt hs)

private theorem compare_types {I : Type} [LinearOrder I] [WellFoundedLT I]
    (p : I → J) (u : I → ℕ) (he : StrictMono fun i => toLex (p i, u i)) :
    typeLT (range p) ≤ typeLT I ∧ typeLT I ≤ ω * typeLT (range p) := by
  constructor
  · have aux (a : range p) : ∃ i, p i = a.val := a.property
    choose s hs using aux
    apply ord_le s
    intro a b h
    apply he.lt_iff_lt.mp
    apply Prod.Lex.lt_iff.mpr
    exact Or.inl (show p (s a) < p (s b) by rw [hs, hs]; exact h)
  · let f (i : I) := toLex (rangeFactorization p i, u i)
    have hf : StrictMono f := by
      intro i j h
      rcases Prod.Lex.lt_iff.mp (he h) with h' | ⟨h', hu⟩
      · exact Prod.Lex.left _ _ h'
      · exact Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext h', hu⟩)
    simpa only [ge_iff_le, type_lt_prod_lex, type_nat_lt] using ord_le f hf

/-- Repeating each index countably often preserves the ideal. -/
private theorem reindex {I : Type} [Countable I] (π : I → J) (h : ¬ Small (range π)) :
    ∃ b : J ≃ I, ∀ s : Set I, Small (b ⁻¹' s) ↔ Small (π '' s) := by
  obtain ⟨v, hv⟩ := Countable.exists_injective_nat I
  let e (i : I) := toLex (π i, v i)
  have he : Injective e := fun _ _ h => hv (congrArg (fun t => (ofLex t).2) h)
  let d := Equiv.ofInjective e he
  have eqt : typeLT J = typeLT (range e) := by
    have hp : range (fun z : range e => (ofLex z.val).1) = range π := by
      ext x
      constructor
      · rintro ⟨⟨_, i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨e i, i, rfl⟩, rfl⟩
    have hl := (compare_types (fun z : range e => (ofLex z.val).1)
      (fun z => (ofLex z.val).2) (fun _ _ h => h)).1
    rw [hp] at hl
    have hu := type_set_le (range e)
    rw [type_lt_prod_lex, type_nat_lt, type_toType] at hu
    have hw := mul_omega0_opow_opow (b := (1 : Ordinal.{0})) omega0_pos
    rw [opow_one] at hw
    rw [hw ltθ] at hu
    rw [type_toType]
    exact le_antisymm ((le_of_not_gt h).trans hl) hu
  obtain ⟨g⟩ := type_eq.mp eqt
  let b : J ≃ I := g.toEquiv.trans d.symm
  have hm : StrictMono (e ∘ b) := by
    intro x y hxy
    have heq (x : J) : e (b x) = (g x).val := congrArg Subtype.val (d.apply_symm_apply (g x))
    simp only [comp_apply, heq]
    exact g.map_rel_iff.mpr hxy
  refine ⟨b, fun s => ?_⟩
  let p (x : ↥(b ⁻¹' s)) := π (b x.val)
  have hp : range p = π '' s := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨b z.val, z.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨b.symm i, show b (b.symm i) ∈ s by simpa⟩, congrArg π (b.apply_symm_apply i)⟩
  have hs := compare_types p (fun x => v (b x.val)) (fun _ _ h => hm h)
  rw [hp] at hs
  exact ⟨fun h => hs.1.trans_lt h, fun h => hs.2.trans_lt (mul_ltθ ltθ h)⟩

/-! ## A fan with whole branches in the apex neighborhoods -/

private inductive Fan (X : Type) where
  | tip
  | arm (j : J) (x : X)

namespace Fan

variable {X : Type} [TopologicalSpace X]

private instance : TopologicalSpace (Fan X) where
  IsOpen U := (∀ j, IsOpen (arm j ⁻¹' U)) ∧
    (tip ∈ U → Small {j | ¬ range (arm j) ⊆ U})
  isOpen_univ := by
    refine ⟨by simp only [preimage_univ, isOpen_univ, implies_true], fun _ => small_empty.subset ?_⟩
    simp only [subset_univ, not_true_eq_false, ofPred_false, Std.le_refl]
  isOpen_inter U V hU hV := by
    refine ⟨fun j => (hU.1 j).inter (hV.1 j), fun h =>
      ((hU.2 h.1).union (hV.2 h.2)).subset ?_⟩
    intro j hj
    by_contra h
    exact hj (subset_inter (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2))
  isOpen_sUnion S hS := by
    constructor
    · intro j
      rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1 j
    · intro h
      obtain ⟨U, hU, ht⟩ := mem_sUnion.mp h
      exact ((hS U hU).2 ht).subset fun j hj hsub =>
        hj (hsub.trans (subset_sUnion_of_mem hU))

private theorem arm_open (j : J) : IsOpenEmbedding (arm (X := X) j) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr fun _ h => h.1 j
  · intro x y h
    cases h
    rfl
  · intro U hU
    refine ⟨fun i => ?_, by simp⟩
    by_cases h : i = j
    · subst i
      simpa [preimage_image_eq _ (show Injective (arm (X := X) j) by
        intro x y e; cases e; rfl)] using hU
    · have hz : arm i ⁻¹' (arm j '' U) = ∅ := by ext; simp only [mem_preimage, mem_image,
        arm.injEq, Ne.symm h, false_and, and_false, exists_false, mem_empty_iff_false]
      rw [hz]
      exact isOpen_empty

private theorem tip_nhds {U : Set (Fan X)} :
    U ∈ 𝓝 tip ↔ tip ∈ U ∧ Small {j | ¬ range (arm j) ⊆ U} := by
  constructor
  · intro h
    obtain ⟨V, hV, ho, ht⟩ := mem_nhds_iff.mp h
    exact ⟨hV ht, (ho.2 ht).subset fun j hj hsub => hj (hsub.trans hV)⟩
  · rintro ⟨ht, hs⟩
    let V := insert (tip : Fan X) (⋃ j : {i | range (arm i) ⊆ U}, range (arm j.val))
    have eq (i : J) (x : X) : arm i x ∈ V ↔ range (arm i) ⊆ U := by
      simp only [iUnion_coe_set, mem_ofPred_eq, mem_insert_iff, reduceCtorEq, mem_iUnion,
          mem_range, arm.injEq, exists_eq_right, exists_prop, false_or, V]
    refine mem_nhds_iff.mpr ⟨V, insert_subset ht (iUnion_subset fun j => j.property),
      ⟨fun i => ?_, fun _ => hs.subset ?_⟩, mem_insert _ _⟩
    · by_cases h : range (arm i) ⊆ U
      · rw [show arm i ⁻¹' V = univ from by ext; simp only [mem_preimage, eq, h, mem_univ]]
        exact isOpen_univ
      · rw [show arm i ⁻¹' V = ∅ from by ext; simp only [mem_preimage, eq, h, mem_empty_iff_false]]
        exact isOpen_empty
    · intro j hj hsub
      exact hj (fun _ ⟨x, hx⟩ => hx ▸ (eq j x).mpr hsub)

private instance [T2Space X] : T2Space (Fan X) := by
  have split (j : J) : IsOpen (range (arm (X := X) j))ᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro (_ | ⟨i, x⟩) hx
    · exact tip_nhds.mpr ⟨hx, (small_singleton j).subset fun i hi => by
        by_contra h
        exact hi (by rintro _ ⟨x, rfl⟩ ⟨y, e⟩; cases e; exact h rfl)⟩
    · have h : i ≠ j := by rintro rfl; exact hx ⟨x, rfl⟩
      apply Filter.mem_of_superset ((arm_open i).isOpen_range.mem_nhds (mem_range_self x))
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      cases e
      exact h rfl
  rw [t2Space_iff]
  rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
  · exact (h rfl).elim
  · exact ⟨_, _, split j, (arm_open j).isOpen_range, by simp, mem_range_self _, disjoint_compl_left⟩
  · exact ⟨_, _, (arm_open i).isOpen_range, split i, mem_range_self _, by simp,
      disjoint_compl_right⟩
  by_cases hij : i = j
  · subst i
    obtain ⟨U, V, hU, hV, hx, hy, hd⟩ :=
      t2_separation (show x ≠ y from fun e => h (congrArg _ e))
    exact ⟨_, _, (arm_open j).isOpenMap _ hU, (arm_open j).isOpenMap _ hV,
      mem_image_of_mem _ hx, mem_image_of_mem _ hy, disjoint_image_of_injective
        (arm_open j).injective hd⟩
  exact ⟨_, _, (arm_open i).isOpen_range, split i, mem_range_self _, by simp [hij],
    disjoint_compl_right⟩

end Fan

private def T : ℕ → Type
  | 0 => Unit
  | n + 1 => Fan (T n)

private instance top : (n : ℕ) → TopologicalSpace (T n)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | n + 1 => by
    letI := top n
    exact inferInstanceAs (TopologicalSpace (Fan (T n)))

private instance sep : (n : ℕ) → T2Space (T n)
  | 0 => inferInstanceAs (T2Space Unit)
  | n + 1 => by
    let := sep n
    exact inferInstanceAs (T2Space (Fan (T n)))

/-! ## Open pieces and gluing at a point -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {I : Type}

private structure Part (X : Type) [TopologicalSpace X] where
  ht : ℕ
  f : T ht → X
  oe : IsOpenEmbedding f

private def Part.car (a : Part X) : Set X := range a.f

private def Part.push (a : Part X) {g : X → Y} (hg : IsOpenEmbedding g) : Part Y :=
  ⟨a.ht, g ∘ a.f, hg.comp a.oe⟩

private theorem Part.car_push (a : Part X) {g : X → Y} (hg : IsOpenEmbedding g) :
    (a.push hg).car = g '' a.car := range_comp g a.f

private def Apart (a : I → Part X) := Pairwise (Disjoint on fun i => (a i).car)

private theorem Apart.unique {a : I → Part X} (h : Apart a) {i j : I}
    {x : X} (hi : x ∈ (a i).car) (hj : x ∈ (a j).car) : i = j := by
  by_contra hn
  exact disjoint_left.mp (h hn) hi hj

private theorem apart_of_unique {a : I → Part X}
    (h : ∀ ⦃i j : I⦄ ⦃x : X⦄, x ∈ (a i).car → x ∈ (a j).car → i = j) :
    Apart a :=
  fun _ _ hn => disjoint_left.mpr fun _ hi hj => hn (h hi hj)

/-- The topology is determined at the apex by the branches it may miss. -/
private def AtPoint (p : X) (a : I → Part X) (π : I → J) :=
  ∀ U : Set X, U ∈ 𝓝 p ↔ p ∈ U ∧ Small (π '' {i | ¬ (a i).car ⊆ U})

private theorem assemble {p : X} {k : ℕ} (a : J → Part X) (ha : Apart a)
    (hk : ∀ i, (a i).ht = k) (hp : ∀ i, p ∉ (a i).car) (hn : AtPoint p a id) :
    ∃ c : Part X, c.ht = k+1 ∧ c.car = insert p (⋃ i, (a i).car) := by
  have maps (i : J) : ∃ f : T k → X, IsOpenEmbedding f ∧ range f = (a i).car := by
    rw [← hk i]
    exact ⟨(a i).f, (a i).oe, rfl⟩
  choose f hf he using maps
  let g : Fan (T k) → X
    | .tip => p
    | .arm i x => f i x
  have mem (i : J) (x : T k) : f i x ∈ (a i).car := he i ▸ mem_range_self x
  have inj : Injective g := by
    rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
    · rfl
    · change p = f j y at h
      exact (hp j (h.symm ▸ mem j y)).elim
    · change f i x = p at h
      exact (hp i (h ▸ mem i x)).elim
    · change f i x = f j y at h
      have e := ha.unique (mem i x) (h.symm ▸ mem j y)
      subst j
      rw [(hf i).injective h]
  have hg (z) : Filter.map g (𝓝 z) = 𝓝 (g z) := by
    cases z with
    | tip =>
      ext U
      rw [Filter.mem_map, Fan.tip_nhds]
      change _ ↔ U ∈ 𝓝 p
      rw [hn, image_id]
      refine and_congr_right fun _ => ?_
      apply iff_of_eq
      congr 1
      ext j
      simp only [mem_ofPred_eq, ← he, range_subset_iff, mem_preimage]
      rfl
    | arm i x =>
      rw [← (Fan.arm_open i).map_nhds_eq, Filter.map_map]
      exact (hf i).map_nhds_eq x
  have ho : IsOpenEmbedding g := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (hg x).le) inj
    (.of_nhds_le fun x => (hg x).ge)
  refine ⟨⟨k+1, g, ho⟩, rfl, ?_⟩
  change range g = _
  ext x
  simp only [mem_range, mem_insert_iff, mem_iUnion, ← he]
  constructor
  · rintro ⟨(_ | ⟨j, y⟩), rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j, y, rfl⟩
  · rintro (rfl | ⟨i, y, rfl⟩)
    · exact ⟨.tip, rfl⟩
    · exact ⟨.arm i y, rfl⟩

/-- The highest pieces provide one distinguished piece for each new branch.
Lower pieces keep their old index. -/
private theorem assign [Countable I] (D : Set I) (π : I → J) (hD : ¬ Small (π '' D)) :
    ∃ (g : J → I) (m : I → J), (∀ j, g j ∈ D) ∧ (∀ j, m (g j) = j) ∧
      (∀ i ∈ D, g (m i) = i) ∧ ∀ S, Small (m '' S) ↔ Small (π '' S) := by
  classical
  let q (x : D) := π x.val
  have hq : range q = π '' D := by ext; simp only [mem_range, Subtype.exists, exists_prop,
      mem_image, q]
  obtain ⟨b, hb⟩ := reindex q (hq ▸ hD)
  let g (j : J) := (b j).val
  let m (i : I) := if hi : i ∈ D then b.symm ⟨i, hi⟩ else π i
  have mg (j) : m (g j) = j := by simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply, m, g]
  have gm (i) (h : i ∈ D) : g (m i) = i := by simp only [h, ↓reduceDIte, Equiv.apply_symm_apply, g,
      m]
  refine ⟨g, m, fun j => (b j).property, mg, gm, fun S => ?_⟩
  have h (s : Set I) : Small (m '' s) ↔ Small (π '' s) := by
    let t : Set D := Subtype.val ⁻¹' s
    have e : m '' s = b ⁻¹' t ∪ π '' (s \ D) := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hd : i ∈ D
        · exact Or.inl (show g (m i) ∈ s by rw [gm i hd]; exact hi)
        · exact Or.inr ⟨i, ⟨hi, hd⟩, by simp only [hd, ↓reduceDIte, m]⟩
      · rintro (hj | ⟨i, hi, rfl⟩)
        · exact ⟨g j, hj, mg j⟩
        · exact ⟨i, hi.1, by simp only [hi.2, ↓reduceDIte, m]⟩
    have e' : π '' s = q '' t ∪ π '' (s \ D) := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hd : i ∈ D
        · exact .inl ⟨⟨i, hd⟩, hi, rfl⟩
        · exact .inr ⟨i, ⟨hi, hd⟩, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨_, hi, rfl⟩
        · exact ⟨_, hi.1, rfl⟩
    have sun (u v : Set J) : Small (u ∪ v) ↔ Small u ∧ Small v :=
      ⟨fun h => ⟨h.subset subset_union_left, h.subset subset_union_right⟩,
        fun h => h.1.union h.2⟩
    rw [e, e', sun, sun, hb]
  exact h S

/-- A piece at level k can absorb any countable family of lower pieces. -/
private def Absorb (k : ℕ) := ∀ {Y : Type} [TopologicalSpace Y] {L : Type} [Countable L]
    (c : Part Y) (a : L → Part Y), c.ht = k → (∀ i, (a i).ht < k) → Apart a →
      (∀ i, Disjoint c.car (a i).car) →
      ∃ d : Part Y, d.ht = k ∧ d.car = c.car ∪ ⋃ i, (a i).car

private theorem glue [Countable I] {p : X} {k : ℕ} (ha : Absorb k)
    (a : I → Part X) (π : I → J) (hd : Apart a) (hp : ∀ i, p ∉ (a i).car)
    (hn : AtPoint p a π) (hb : ∀ i, (a i).ht ≤ k)
    (hk : ¬ Small (π '' {i | (a i).ht = k})) :
    ∃ c : Part X, c.ht = k+1 ∧ c.car = insert p (⋃ i, (a i).car) := by
  obtain ⟨g, m, hg, mg, gm, hs⟩ := assign _ π hk
  have one (j : J) : ∃ c : Part X, c.ht = k ∧ ∀ x, x ∈ c.car ↔
      ∃ i, m i = j ∧ x ∈ (a i).car := by
    let L := {i : I // m i = j ∧ i ≠ g j}
    have hl (i : L) : (a i.val).ht < k := (hb i.val).lt_of_ne fun he =>
      i.property.2 ((gm _ he).symm.trans (congrArg g i.property.1))
    obtain ⟨c, hc, he⟩ := ha (a (g j)) (fun i : L => a i.val) (hg j) hl
      (fun _ _ h => hd (fun e => h (Subtype.ext e))) (fun i => hd i.property.2.symm)
    refine ⟨c, hc, fun x => ?_⟩
    rw [he, mem_union, mem_iUnion]
    constructor
    · rintro (hx | ⟨i, hi⟩)
      · exact ⟨g j, mg j, hx⟩
      · exact ⟨i.val, i.property.1, hi⟩
    · rintro ⟨i, hi, hx⟩
      by_cases h : i = g j
      · exact .inl (h ▸ hx)
      · exact .inr ⟨⟨i, hi, h⟩, hx⟩
  choose c hc he using one
  have hd' : Apart c := by
    apply apart_of_unique
    intro i j x hx hy
    obtain ⟨u, hu, hxu⟩ := (he _ _).mp hx
    obtain ⟨v, hv, hxv⟩ := (he _ _).mp hy
    exact hu.symm.trans ((congrArg m (hd.unique hxu hxv)).trans hv)
  have hp' (j) : p ∉ (c j).car := by
    intro h
    obtain ⟨i, _, hi⟩ := (he _ _).mp h
    exact hp i hi
  have hn' : AtPoint p c id := by
    intro U
    have eq : {j | ¬ (c j).car ⊆ U} = m '' {i | ¬ (a i).car ⊆ U} := by
      ext j
      simp only [mem_ofPred_eq, not_subset, mem_image, he]
      grind
    rw [hn, image_id, eq, hs]
  have e : (⋃ i, (a i).car) = ⋃ j, (c j).car := by ext; simp only [mem_iUnion, he, ↓existsAndEq,
      true_and]
  rw [e]
  exact assemble c hd' hc hp' hn'

private theorem absorb (k : ℕ) : Absorb k := by
  induction k with
  | zero =>
    intro Y _ L _ c a hc h _ _
    refine ⟨c, hc, ?_⟩
    have : IsEmpty L := ⟨fun i => Nat.not_lt_zero _ (h i)⟩
    simp only [iUnion_of_empty, empty_subset, sup_of_le_left]
  | succ n ih =>
    intro Y _ L _ c a hc h hd hca
    obtain ⟨m, f, hf⟩ := c
    change m = n + 1 at hc
    subst m
    change Fan (T n) → Y at f
    change IsOpenEmbedding f at hf
    obtain ⟨j₀, _⟩ := not_forall.mp (show ¬∀ j : J, False from fun h =>
      large (small_empty.subset fun j _ => (h j).elim))
    let b (j : J) : Part Y := ⟨n, f ∘ Fan.arm j, hf.comp (Fan.arm_open j)⟩
    let c' : J ⊕ L → Part Y := Sum.elim b a
    let π : J ⊕ L → J := Sum.elim id (fun _ => j₀)
    have hb (j : J) : (b j).car ⊆ range f := by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    have hd' : Apart c' := by
      apply apart_of_unique
      rintro (j | i) (k | l) x hx hy
      · obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, hv⟩ := hy
        have e := hf.injective (show f (Fan.arm k v) = f (Fan.arm j u) from hv)
        cases e
        rfl
      · exact (disjoint_left.mp (hca l) (hb _ hx) hy).elim
      · exact (disjoint_left.mp (hca i) (hb _ hy) hx).elim
      · exact congrArg Sum.inr (hd.unique hx hy)
    have hp (i) : f Fan.tip ∉ (c' i).car := by
      cases i with
      | inl j =>
        rintro ⟨x, hx⟩
        have := hf.injective (show f (Fan.arm j x) = f Fan.tip from hx)
        cases this
      | inr i => exact fun hx => disjoint_left.mp (hca i) (mem_range_self _) hx
    have hn : AtPoint (f Fan.tip) c' π := by
      intro U
      rw [← hf.map_nhds_eq, Filter.mem_map, Fan.tip_nhds]
      apply and_congr_right
      intro _
      constructor
      · intro hU
        apply (hU.union (small_singleton j₀)).subset
        rintro _ ⟨j | i, hj, rfl⟩
        · left
          intro hsub
          apply hj
          rintro _ ⟨x, rfl⟩
          exact hsub (mem_range_self x)
        · exact .inr rfl
      · intro hU
        apply hU.subset
        intro j hj
        refine ⟨.inl j, ?_, rfl⟩
        intro hsub
        apply hj
        rintro _ ⟨x, rfl⟩
        exact hsub (mem_range_self x)
    have hmax : ¬ Small (π '' {i | (c' i).ht = n}) :=
      fun h => large (h.subset fun j _ => ⟨.inl j, rfl, rfl⟩)
    obtain ⟨d, hh, he⟩ := glue ih c' π hd' hp hn
      (by
        rintro (j | i)
        · exact le_rfl
        · exact Nat.le_of_lt_succ (h i)) hmax
    refine ⟨d, hh, he.trans ?_⟩
    change _ = range f ∪ _
    ext y
    simp only [mem_insert_iff, mem_iUnion, mem_union]
    constructor
    · rintro (rfl | ⟨j | i, hy⟩)
      · exact .inl (mem_range_self _)
      · exact .inl (hb _ hy)
      · exact .inr ⟨i, hy⟩
    · rintro (⟨(_ | ⟨j, x⟩), rfl⟩ | ⟨i, hy⟩)
      · exact .inl rfl
      · exact .inr ⟨.inl j, x, rfl⟩
      · exact .inr ⟨.inr i, hy⟩

/-! ## Decomposition of arbitrary subspaces -/

private theorem single {p : X} (h : {p} ∈ 𝓝 p) :
    ∃ c : Part X, c.ht = 0 ∧ c.car = {p} := by
  have ho : IsOpen ({p} : Set X) := isOpen_iff_mem_nhds.mpr (by rintro _ rfl; exact h)
  let f : Unit → X := fun _ => p
  have he : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
      (injective_of_subsingleton f)
    intro U _
    rcases U.eq_empty_or_nonempty with rfl|⟨z, hz⟩
    · simp only [image_empty, isOpen_empty]
    · rw [show f '' U = {p} from Subset.antisymm
        (image_subset_iff.mpr fun _ _ => rfl)
        (singleton_subset_iff.mpr ⟨z, hz, rfl⟩)]
      exact ho
  exact ⟨⟨0, f, he⟩, rfl, by change range f = _; simp only [range_const, f]⟩

/-- Collect a maximal-height positive family and everything below that height
into the piece containing the apex. The remaining pieces are left untouched. -/
private theorem collect {p : X} (n : ℕ) {I : Type} [Countable I] (a : I → Part X) (π : I → J)
    (hd : Apart a) (hp : ∀ i, p ∉ (a i).car) (hn : AtPoint p a π)
    (hb : ∀ i, (a i).ht < n) :
    ∃ (c : Part X) (s : Set I), c.ht ≤ n ∧ c.car = insert p (⋃ i ∈ s, (a i).car) := by
  induction n generalizing I with
  | zero =>
    have hem : IsEmpty I := ⟨fun i => Nat.not_lt_zero _ (hb i)⟩
    have hs : {p} ∈ 𝓝 p := (hn _).mpr ⟨rfl,
       small_empty.subset (by rintro _ ⟨i, _⟩; exact isEmptyElim i)⟩
    obtain ⟨c, e, h⟩ := single hs
    exact ⟨c, ∅, e.le, by simpa using h⟩
  | succ k ih =>
    by_cases h : Small (π '' {i | (a i).ht = k})
    · let L := {i : I // (a i).ht < k}
      let b (i : L) := a i.val
      have hn' : AtPoint p b (π ∘ Subtype.val) := by
        intro U
        rw [hn]
        apply and_congr_right
        intro _
        constructor
        · intro hu
          apply hu.subset
          rintro _ ⟨i, hi, rfl⟩
          exact ⟨_, hi, rfl⟩
        · intro hu
          apply (hu.union h).subset
          rintro _ ⟨i, hi, rfl⟩
          rcases (Nat.le_of_lt_succ (hb i)).eq_or_lt with hi'|hi'
          · exact .inr ⟨i, hi', rfl⟩
          · exact .inl ⟨⟨i, hi'⟩, hi, rfl⟩
      obtain ⟨c, s, hck, hc⟩ := ih b _
        (fun _ _ hne => hd fun e => hne (Subtype.ext e))
        (fun _ => hp _) hn' (fun i => i.property)
      refine ⟨c, Subtype.val '' s, Nat.le_succ_of_le hck, ?_⟩
      rw [hc, biUnion_image]
    · obtain ⟨c, ch, hc⟩ := glue (absorb k) a π hd hp hn
        (fun i => Nat.le_of_lt_succ (hb i)) h
      exact ⟨c, univ, ch.le, by simpa only [mem_univ, iUnion_true] using hc⟩

private def Whole (a : I → Part X) := Apart a ∧ ∀ x, ∃ i, x ∈ (a i).car

private def Split (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∃ (I : Type) (_ : Countable I) (a : I → Part X), Whole a ∧ ∀ i, (a i).ht ≤ n

private theorem with_apex [Countable I] {p : X} {n : ℕ} (a : I → Part X) (π : I → J)
    (hd : Apart a) (hp : ∀ i, p ∉ (a i).car) (hn : AtPoint p a π)
    (hb : ∀ i, (a i).ht < n) (hw : ∀ x, x ≠ p → ∃ i, x ∈ (a i).car) :
    Split X n := by
  obtain ⟨c, s, hc, he⟩ := collect n a π hd hp hn hb
  let D := {i : I // i ∉ s}
  let b : Option D → Part X
    | none => c
    | some i => a i.val
  have dh (i : D) {x} (hx : x ∈ c.car) (hy : x ∈ (a i.val).car) : False := by
    rw [he, mem_insert_iff, mem_iUnion₂] at hx
    rcases hx with rfl | ⟨u, hu, hx⟩
    · exact hp i.val hy
    exact i.property (hd.unique hx hy ▸ hu)
  refine ⟨Option D, inferInstance, b, ⟨?_, ?_⟩, ?_⟩
  · apply apart_of_unique
    rintro (_|i) (_|j) x hx hy
    · rfl
    · exact (dh j hx hy).elim
    · exact (dh i hy hx).elim
    · exact congrArg some (Subtype.ext (hd.unique hx hy))
  · intro x
    by_cases h : x = p
    · exact ⟨none, show x ∈ c.car by rw [he, h]; exact mem_insert _ _⟩
    obtain ⟨i, hi⟩ := hw x h
    by_cases h : i ∈ s
    · exact ⟨none, show x ∈ c.car by rw [he]; exact .inr (mem_iUnion₂.mpr ⟨i, h, hi⟩)⟩
    · exact ⟨some ⟨i, h⟩, hi⟩
  · rintro (_|i)
    · exact hc
    · exact (hb _).le

private theorem restrict_oe {f : X → Y} (hf : IsOpenEmbedding f) (s : Set Y) :
    IsOpenEmbedding (s.restrictPreimage f) := by
  rw [isOpenEmbedding_iff, range_restrictPreimage]
  exact ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    (hf.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => f x ∈ s))),
    hf.isOpen_range.preimage continuous_subtypeVal⟩

/-- Decompose the traces on a disjoint family of open summands, keeping
the original index of each piece. -/
private theorem traces [Countable I] (V : I → Type) [∀ i, TopologicalSpace (V i)]
    (f : ∀ i, V i → X) (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : ∀ ⦃i j⦄ ⦃x : V i⦄ ⦃y : V j⦄, f i x = f j y → i = j)
    (s : Set X) (n : I → ℕ) (hs : ∀ i, Split ↥(f i ⁻¹' s) (n i)) :
    ∃ (L : Type) (_ : Countable L) (a : L → Part s) (π : L → I),
      Apart a ∧ (∀ i, (a i).ht ≤ n (π i)) ∧
      ∀ (i : I) (x : s), x.val ∈ range (f i) ↔ ∃ j, π j = i ∧ x ∈ (a j).car := by
  choose B hB b hb using hs
  let L := Σ i, B i
  let a (z : L) := (b z.1 z.2).push (restrict_oe (hf z.1) s)
  have h (z : L) {x : s} (hx : x ∈ (a z).car) : x.val ∈ range (f z.1) := by
    obtain ⟨u, rfl⟩ := hx
    exact ⟨_, rfl⟩
  refine ⟨L, inferInstance, a, Sigma.fst, ?_, fun i => (hb i.1).2 i.2, fun i x => ?_⟩
  · apply apart_of_unique
    rintro ⟨i, u⟩ ⟨j, v⟩ x hx hy
    obtain ⟨t, ht⟩ := h _ hx
    obtain ⟨r, hr⟩ := h _ hy
    have he : i = j := hd (ht.trans hr.symm)
    subst j
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq⟩ := hy
    have he := (restrict_oe (hf i) s).injective hq
    exact congrArg (Sigma.mk i) ((hb i).1.1.unique (mem_range_self _)
      (show _ ∈ (b i v).car from ⟨q, he⟩))
  · constructor
    · intro hx
      have hx' : x ∈ range (s.restrictPreimage (f i)) := by
        rw [range_restrictPreimage]
        exact hx
      obtain ⟨t, rfl⟩ := hx'
      obtain ⟨j, z, rfl⟩ := (hb i).1.2 t
      exact ⟨⟨i, j⟩, rfl, z, rfl⟩
    · rintro ⟨j, rfl, hj⟩
      exact h _ hj

private theorem split_fan {n : ℕ} (s : Set (Fan (T n)))
    (hs : ∀ t : Set (T n), Split t n) : Split s (n + 1) := by
  obtain ⟨L, hL, a, π, hd, hb, he⟩ := traces (fun _ : J => T n)
    (fun j => Fan.arm j) Fan.arm_open (by intros; simp_all) s (fun _ => n) (fun _ => hs _)
  have hw (x : s) (hx : x.val ≠ Fan.tip) : ∃ i, x ∈ (a i).car := by
    obtain ⟨(_ | ⟨i, y⟩), h⟩ := x
    · exact (hx rfl).elim
    obtain ⟨j, _, hj⟩ := (he i ⟨Fan.arm i y, h⟩).mp (mem_range_self _)
    exact ⟨j, hj⟩
  by_cases h : Fan.tip ∈ s
  · let p : s := ⟨Fan.tip, h⟩
    have hp (i) : p ∉ (a i).car := by
      intro hi
      obtain ⟨x, hx⟩ := (he (π i) p).mpr ⟨i, rfl, hi⟩
      cases hx
    refine with_apex a π hd hp ?_ (fun i => Nat.lt_succ_of_le (hb i))
      (fun x hx => hw x (fun hx' => hx (Subtype.ext hx')))
    intro U
    rw [nhds_subtype, Filter.mem_comap]
    constructor
    · rintro ⟨V, hv, hu⟩
      obtain ⟨ht, h'⟩ := Fan.tip_nhds.mp hv
      refine ⟨hu ht, h'.subset ?_⟩
      rintro _ ⟨i, hi, rfl⟩ hsub
      exact hi (fun x hx => hu (hsub ((he _ x).mpr ⟨i, rfl, hx⟩)))
    · rintro ⟨ht, hu⟩
      refine ⟨sᶜ ∪ Subtype.val '' U, Fan.tip_nhds.mpr ⟨.inr ⟨p, ht, rfl⟩, hu.subset ?_⟩, ?_⟩
      · intro j hj
        by_contra hmiss
        apply hj
        intro z hz
        by_cases hzs : z ∈ s
        · obtain ⟨i, rfl, hi⟩ := (he j ⟨z, hzs⟩).mp hz
          exact Or.inr ⟨⟨z, hzs⟩, by
            by_contra hno; exact hmiss ⟨i, fun hs => hno (hs hi), rfl⟩, rfl⟩
        · exact .inl hzs
      · rintro x (hx | ⟨y, hy, hxy⟩)
        · exact (hx x.property).elim
        · exact Subtype.ext hxy ▸ hy
  · exact ⟨L, hL, a, ⟨hd, fun x => hw x (fun e => h (e ▸ x.property))⟩,
      fun i => Nat.le_succ_of_le (hb i)⟩

private theorem split (n : ℕ) (s : Set (T n)) : Split s n := by
  induction n with
  | zero =>
    change Set Unit at s
    change Split s 0
    have h (i : s) : {i} ∈ 𝓝 i := by simp only [nhds_discrete, Filter.mem_pure, mem_singleton_iff]
    choose a ha he using fun i : s => single (h i)
    exact ⟨s, inferInstance, a, ⟨fun _ _ hn => (hn (Subsingleton.elim _ _)).elim,
      fun x => ⟨x, by rw [he]; exact rfl⟩⟩, fun i => (ha i).le⟩
  | succ n ih => exact split_fan s ih

/-! ## Sums of unbounded height -/

private theorem whole_homeo (a : I → Part X) (ha : Whole a) (h : I → ℕ)
    (hh : ∀ i, (a i).ht = h i) : Nonempty ((Σ i, T (h i)) ≃ₜ X) := by
  have maps (i : I) : ∃ f : T (h i) → X, IsOpenEmbedding f ∧ range f = (a i).car := by
    rw [← hh i]
    exact ⟨(a i).f, (a i).oe, rfl⟩
  choose f hf he using maps
  let g (z : Σ i, T (h i)) := f z.1 z.2
  have bij : Bijective g := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have hi : i = j := ha.1.unique (show g ⟨i, x⟩ ∈ (a i).car from he i ▸ mem_range_self x)
        (show g ⟨i, x⟩ ∈ (a j).car from by rw [hxy, ← he]; exact mem_range_self _)
      subst j
      exact congrArg (Sigma.mk i) ((hf i).injective hxy)
    · intro x
      obtain ⟨i, hi⟩ := ha.2 x
      rw [← he] at hi
      obtain ⟨z, rfl⟩ := hi
      exact ⟨⟨i, z⟩, rfl⟩
  exact ⟨(Equiv.ofBijective g bij).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun i => (hf i).continuous)
    (isOpenMap_sigma.mpr fun i => (hf i).isOpenMap)⟩

private theorem absorb_sum {L : Type} [Countable L] (a : I → Part X) (ha : Whole a)
    (b : L → Part Y) (hb : Whole b) (hu : ∀ n, ∃ i, n < (a i).ht) :
    Nonempty (X ≃ₜ X ⊕ Y) := by
  choose m hm using fun u : L => hu (b u).ht
  let A (i) := (a i).push (IsOpenEmbedding.inl (Y := Y))
  let B (u) := (b u).push (IsOpenEmbedding.inr (X := X))
  have one (i : I) : ∃ c : Part (X ⊕ Y), c.ht = (a i).ht ∧
      (∀ x, Sum.inl x ∈ c.car ↔ x ∈ (a i).car) ∧
      (∀ y, Sum.inr y ∈ c.car ↔ ∃ u, m u = i ∧ y ∈ (b u).car) := by
    let R := {u : L // m u = i}
    have hB : Apart (fun u : R => B u.val) := by
      intro u v h
      exact disjoint_image_of_injective Sum.inr_injective
        (hb.1 (show u.val ≠ v.val from fun e => h (Subtype.ext e))) |>.mono
          (Part.car_push _ _).le (Part.car_push _ _).le
    have hd (u) : Disjoint (A i).car (B u).car := by
      exact disjoint_left.mpr (by rintro _ ⟨x, rfl⟩ ⟨y, e⟩; cases e)
    have hh (u : R) : (B u.val).ht < (a i).ht :=
      (hm u.val).trans_le (congrArg (fun t => (a t).ht) u.property).le
    obtain ⟨c, hc, he⟩ := absorb _ (A i) (fun u : R => B u.val) rfl hh hB
      (fun _ => hd _)
    refine ⟨c, hc, ?_, ?_⟩
    · intro x
      simp only [he, Part.car_push, mem_union, mem_image, Sum.inl.injEq, exists_eq_right,
          mem_iUnion, reduceCtorEq, and_false, exists_false, or_false, A, B]
    · intro y
      simp only [he, Part.car_push, mem_union, mem_image, reduceCtorEq, and_false, exists_false,
          mem_iUnion, Sum.inr.injEq, exists_eq_right, Subtype.exists, exists_prop, false_or, A, R,
          B]
  choose c hc hL hR using one
  have hw : Whole c := by
    constructor
    · apply apart_of_unique
      rintro i j (x|y) h₁ h₂
      · exact ha.1.unique ((hL _ _).mp h₁) ((hL _ _).mp h₂)
      · obtain ⟨u, hu, hy⟩ := (hR _ _).mp h₁
        obtain ⟨v, hv, hy'⟩ := (hR _ _).mp h₂
        exact hu.symm.trans ((congrArg m (hb.1.unique hy hy')).trans hv)
    · rintro (x|y)
      · obtain ⟨i, hi⟩ := ha.2 x
        exact ⟨i, (hL _ _).mpr hi⟩
      · obtain ⟨u, hy⟩ := hb.2 y
        exact ⟨m u, (hR _ _).mpr ⟨u, rfl, hy⟩⟩
  obtain ⟨e⟩ := whole_homeo a ha (fun i => (a i).ht) fun _ => rfl
  obtain ⟨f⟩ := whole_homeo c hw _ hc
  exact ⟨e.symm.trans f⟩

/-! ## Cantor–Bendixson derivatives -/

private def D (n : ℕ) (s : Set X) :=
  (fun S : Set X => {x ∈ S | x ∈ closure (S \ {x})})^[n] s

private theorem D_succ {n : ℕ} {s : Set X} {x : X} :
    x ∈ D (n + 1) s ↔ x ∈ D n s ∧ x ∈ closure (D n s \ {x}) := by
  simp only [D, iterate_succ_apply', mem_ofPred_eq]

private theorem D_mono (s : Set X) : Antitone (fun n => D n s) :=
  antitone_nat_of_succ_le fun _ _ h => (D_succ.mp h).1

private theorem D_mem {f : X → Y} (hf : IsOpenEmbedding f) (n : ℕ) (x : X) :
    f x ∈ D n univ ↔ x ∈ D n univ := by
  induction n generalizing x with
  | zero => exact iff_of_true (mem_univ _) (mem_univ _)
  | succ n ih =>
    rw [D_succ, D_succ, ih x, ← mem_preimage, hf.isOpenMap.preimage_closure_eq_closure_preimage
      hf.continuous]
    rw [show f ⁻¹' (D n univ \ {f x}) = D n univ \ {x} from by
      ext y; simp [ih, hf.injective.eq_iff]]

private theorem D_subtype (s : Set X) (n : ℕ) (x : X) :
    x ∈ D n s ↔ ∃ y : s, y.val = x ∧ y ∈ D n univ := by
  induction n generalizing x with
  | zero =>
    change x ∈ s ↔ ∃ y : s, y.val = x ∧ y ∈ univ
    simp only [mem_univ, and_true, Subtype.exists, exists_prop, exists_eq_right]
  | succ n ih =>
    have hd (y : s) :
        D n s \ {y.val} = Subtype.val '' (D n univ \ {y}) := by
      ext z
      rw [mem_sdiff, ih]
      simp only [mem_image, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨u, rfl, hu⟩, h⟩
        exact ⟨u, ⟨hu, fun e => h (congrArg Subtype.val e)⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h⟩, rfl⟩
        exact ⟨⟨u, rfl, hu⟩, fun e => h (Subtype.ext e)⟩
    rw [D_succ, ih]
    constructor
    · rintro ⟨⟨y, rfl, hy⟩, hc⟩
      refine ⟨y, rfl, D_succ.mpr ⟨hy, ?_⟩⟩
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← hd]
      exact hc
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨hy, hc⟩ := D_succ.mp hy
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← hd] at hc
      exact ⟨⟨y, rfl, hy⟩, hc⟩

private theorem rank_fan (n : ℕ) (h : (D n (univ : Set X)).Nonempty)
    (hz : D (n + 1) (univ : Set X) = ∅) :
    (D (n + 1) (univ : Set (Fan X))).Nonempty ∧ D (n + 2) (univ : Set (Fan X)) = ∅ := by
  obtain ⟨x, hx⟩ := h
  constructor
  · refine ⟨Fan.tip, ?_⟩
    suffices ∀ m ≤ n + 1, (Fan.tip : Fan X) ∈ D m univ from this _ le_rfl
    intro m
    induction m with
    | zero => exact fun _ => mem_univ _
    | succ m ih =>
      intro hm
      refine D_succ.mpr ⟨ih (Nat.le_of_succ_le hm), mem_closure_iff.mpr ?_⟩
      intro U hU ht
      have hs := (Fan.tip_nhds.mp (hU.mem_nhds ht)).2
      by_contra hno
      apply large
      apply hs.subset
      intro j _ hj
      exact hno ⟨Fan.arm j x, hj (mem_range_self _),
        (D_mem (Fan.arm_open j) m x).mpr (D_mono _ (Nat.le_of_succ_le_succ hm) hx),
        by simp only [mem_singleton_iff, reduceCtorEq, not_false_eq_true]⟩
  · have only_tip (z : Fan X) (h : z ∈ D (n + 1) univ) : z = Fan.tip := by
      cases z with
      | tip => rfl
      | arm j y =>
        have := (D_mem (Fan.arm_open j) (n + 1) y).mp h
        rw [hz] at this
        exact this.elim
    apply eq_empty_of_forall_notMem
    intro z h
    obtain ⟨hz, hc⟩ := D_succ.mp h
    have he : D (n + 1) univ \ {z} = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun y hy => hy.2 ((only_tip y hy.1).trans (only_tip z hz).symm)
    rw [he, closure_empty] at hc
    exact hc.elim

private theorem rank (n : ℕ) :
    (D n (univ : Set (T n))).Nonempty ∧ D (n + 1) (univ : Set (T n)) = ∅ := by
  induction n with
  | zero =>
    change (D 0 (univ : Set Unit)).Nonempty ∧ D 1 (univ : Set Unit) = ∅
    refine ⟨⟨(), mem_univ _⟩, eq_empty_of_forall_notMem fun x h => ?_⟩
    have hc := (D_succ.mp h).2
    simp only [D, isClosed_discrete, IsClosed.closure_eq, mem_sdiff, mem_singleton_iff,
        not_true_eq_false, and_false, ofPred_false, iterate_zero, id_eq, mem_univ] at hc
  | succ n ih => exact rank_fan n ih.1 ih.2

/-- Gruenhage and Moore's affirmative answer to Steprāns's Question 1.2. -/
public theorem op0530 : Opit1SetTheoretic.StepransOmegaTorontoSpace := by
  let X := Σ n, T n
  let a : ℕ → Part X := fun i => ⟨i, Sigma.mk i, .sigmaMk⟩
  have ha : Whole a := by
    constructor
    · apply apart_of_unique
      rintro i j _ ⟨x, rfl⟩ ⟨y, e⟩
      exact congrArg Sigma.fst e.symm
    · rintro ⟨i, x⟩
      exact ⟨i, x, rfl⟩
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨x, hx⟩ := (rank n).1
    exact ⟨⟨n, x⟩, (D_mem (a n).oe n x).mpr hx⟩
  · apply eq_empty_of_forall_notMem
    rintro ⟨i, x⟩ hx
    have h := (D_mem (a i).oe (i + 1) x).mp (mem_iInter.mp hx (i + 1))
    change x ∈ D (i + 1) (univ : Set (T i)) at h
    rw [(rank i).2] at h
    exact h.elim
  · intro s hs _
    obtain ⟨L, hL, b, π, hd, _, he⟩ := traces T (fun i => Sigma.mk i)
      (fun _ => .sigmaMk) (fun _ _ _ _ h => congrArg Sigma.fst h)
      s id (fun _ => split _ _)
    have hb : Whole b := by
      refine ⟨hd, fun x => ?_⟩
      obtain ⟨⟨i, y⟩, hy⟩ := x
      obtain ⟨j, _, hj⟩ := (he i ⟨⟨i, y⟩, hy⟩).mp (mem_range_self y)
      exact ⟨j, hj⟩
    have hu (n) : ∃ j, n < (b j).ht := by
      obtain ⟨x, hx⟩ := hs (n + 1)
      obtain ⟨y, _, hy⟩ := (D_subtype s (n + 1) x).mp hx
      obtain ⟨j, z, rfl⟩ := hb.2 y
      refine ⟨j, lt_of_not_ge fun h => ?_⟩
      have hz := D_mono _ (Nat.succ_le_succ h) ((D_mem (b j).oe (n + 1) z).mp hy)
      change z ∈ D ((b j).ht + 1) (univ : Set (T (b j).ht)) at hz
      rw [(rank (b j).ht).2] at hz
      exact hz.elim
    obtain ⟨e⟩ := absorb_sum a ha b hb (fun n => ⟨n + 1, Nat.lt_succ_self n⟩)
    obtain ⟨f⟩ := absorb_sum b hb a ha hu
    exact ⟨f.trans ((Homeomorph.sumComm _ _).trans e.symm)⟩

end TopologyByExample.OpenProblems.Solutions.Toronto

end _Consolidated_009

-- Source: TorontoGch.lean
section _Consolidated_010

/-!
# The negative side of three Toronto space questions under GCH

Under GCH, the traces of the neighbourhoods of a nonisolated point on the isolated points
force any two nonisolated points of a Toronto space to have intersecting neighbourhoods.
In a Hausdorff space this yields discreteness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

namespace TopologyByExample.OpenProblems.Solutions.TorontoGch

open Opit1SetTheoretic

/-- Under GCH there are no nondiscrete Hausdorff Toronto spaces, of any size. -/
theorem op0359 (h : Cardinals.GCH.{0}) : ¬ StepransAnyNonDiscreteHausdorffTorontoSpace := by
  rintro ⟨X, t, h₂, hn, he⟩
  let : TorontoSpace X := ⟨fun s ⟨e⟩ ↦
    (he s (Cardinal.mk_congr e.symm)).map Homeomorph.symm⟩
  exact hn (TorontoTraces.discrete h)

/-- The particular case of Hausdorff Toronto spaces of size ℵ₁. -/
theorem op0035 (h : Cardinals.GCH.{0}) : ¬ StepransTorontoSpaceAlephOne := by
  rintro ⟨X, t, h₂, hn, hk, he⟩
  exact op0359 h ⟨X, t, h₂, hn, fun s e ↦ he s (e.trans hk)⟩

/-- The regular T₁ version also fails under GCH. -/
theorem op1260 (h : Cardinals.GCH.{0}) : ¬ StepransRegularTorontoSpaceAlephOne := by
  rintro ⟨X, t, hr, ht, hn, hk, he⟩
  exact op0035 h ⟨X, t, inferInstance, hn, hk, he⟩

end TopologyByExample.OpenProblems.Solutions.TorontoGch

end
end _Consolidated_010

-- Source: VanDouwenLutzerPelantReedMoore.lean
section _Consolidated_011

/-!
# Van Douwen–Lutzer–Pelant–Reed: a Moore space that is not a small union of metrizable subspaces

Under the continuum hypothesis, a family of fewer than `𝔠` subsets is countable, so the countable
power of the Niemytzki plane (a separable first-countable Moore space with an uncountable discrete
subspace, its `x`-axis) is a Moore space that is not covered by fewer than `𝔠` metrizable
subspaces. This is Example 2.1 of van Douwen, Lutzer, Pelant and Reed, *On unions of metrizable
subspaces*, Canad. J. Math. 32 (1980). The main library proves it in ZFC for countable covers
(`TopologyByExample.MooreProduct.sUnion_ne_univ_of_metrizable_pi`); the cardinal `𝔠 = ℵ₁` is used
only to turn "fewer than `𝔠`" into "countable". The statement of TBE-OP-4074 is the plain one, and
this proves it in any model of the continuum hypothesis, certified by
`TopologyByExample.Forcing.chIndependentOfZFC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.VanDouwenLutzerPelantReedMoore

open Set Topology TopologicalSpace TopologyByExample.Niemytzki

/-- A regular `T₁` developable space is a Moore space in the sense of the open-problem
catalogue. -/
theorem isMooreSpace_of_developable {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    [T1Space Y] [Develop.Developable Y] : IsMooreSpace Y := by
  obtain ⟨V, hVo, hV⟩ := Develop.Developable.out (X := Y)
  refine ⟨inferInstance, inferInstance, fun n ↦ range (V n), fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (hVo n c).1
  · exact eq_univ_of_forall fun x ↦ ⟨V n x, ⟨x, rfl⟩, (hVo n x).2⟩
  · intro x U hU hx
    obtain ⟨n, hn⟩ := hV x U (hU.mem_nhds hx)
    refine ⟨n, ?_⟩
    rintro y ⟨W, ⟨⟨c, rfl⟩, hxW⟩, hyW⟩
    exact hn c hxW hyW

/-- TBE-OP-4074: under the continuum hypothesis, the countable power of the Niemytzki plane is a
Moore space that is not a union of fewer than `𝔠` metrizable subspaces. -/
theorem op4074 (h : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Opit1SetTheoretic.ReedMaNotChMooreNotUnionFewMetrizable := by
  refine ⟨ℕ → Niemytzki, inferInstance, ?_, ?_⟩
  · have : Develop.Developable Niemytzki := Develop.niemytzki
    have : Develop.Developable (ℕ → Niemytzki) := Develop.developable_pi_nat
    exact isMooreSpace_of_developable
  · rintro ⟨ℱ, hcard, hmet, hcov⟩
    have hcount : ℱ.Countable := by
      rw [h] at hcard
      exact Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 hcard)
    have hE : IsDiscrete (axis : Set Niemytzki) := discreteTopology_axis.isDiscrete
    have hEc : ¬ (axis : Set Niemytzki).Countable := fun hc ↦ by
      have := Cardinal.le_aleph0_iff_set_countable.2 hc
      rw [cardinal_axis] at this
      exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 this)
    exact MooreProduct.sUnion_ne_univ_of_metrizable_pi hE hEc hcount hmet hcov

end TopologyByExample.OpenProblems.Solutions.VanDouwenLutzerPelantReedMoore

end
end _Consolidated_011

-- Source: WatsonCountablyParacompactCwh.lean
section _Consolidated_012

/-!
# Watson: under `♢`, first-countable countably paracompact spaces are collectionwise Hausdorff

Watson (Trans. Amer. Math. Soc. 290 (1985), Theorem 1 with Lemmas 2(a) and 3) showed that `V = L`
makes first-countable countably paracompact spaces collectionwise Hausdorff, and that every
closed discrete set in such a space is then separated. The main library proves the two instances
needed here from Fleissner's `♢` for stationary systems
(`CountablyParacompactCwh.diamondStat_aleph_one_countablyParacompact_firstCountable_separated` and
`CountablyParacompactCwh.exists_disjoint_nonempty_open_family_of_closedDiscrete`), which is
certified by `TopologyByExample.Forcing.diamondForStationarySystemsIndependentOfZFC`. This file
applies them to TBE-OP-3689 (closed discrete sets of size `ℵ₁` are separated) and TBE-OP-4256
(extent at most cellularity).

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.WatsonCountablyParacompactCwh

open TopologyByExample.OrdinalCombinatorics Cardinal

/-- TBE-OP-3689: under `♢` for stationary systems, every closed discrete set of size at most `ℵ₁`
in a first-countable Hausdorff countably paracompact space is separated by disjoint open sets. -/
theorem op3689 (h : DiamondForStationarySystems) :
    Opit1SetTheoretic.WatsonDiamondStarCountablyParacompactFcAlephOneCwh := by
  intro X _ h2 hfc hcp D hDc hDd hD
  have := h2
  have := hfc
  have := hcp
  exact CountablyParacompactCwh.diamondStat_aleph_one_countablyParacompact_firstCountable_separated
    (h ℵ₁ Cardinal.aleph0_lt_aleph_one Cardinal.isRegular_aleph_one) hDc hDd hD

/-- TBE-OP-4256: under `♢` for stationary systems, `e(X) ≤ c(X)` (up to `ℵ₀`) for every
first-countable Hausdorff countably paracompact space. If the cellularity `μ` (at least `ℵ₀`) were
below the extent, a closed discrete set of the regular size `μ⁺` would give `μ⁺` disjoint nonempty
open sets, contradicting the bound `μ`. -/
theorem op4256 (h : DiamondForStationarySystems) :
    Opit1SetTheoretic.WatsonInjectiveContinuumCountablyParacompactFcExtentLeCellularity := by
  intro X _ h2 hfc hcp
  have := h2
  have := hfc
  have := hcp
  by_contra hlt
  rw [not_le] at hlt
  set μ : Cardinal.{0} := max ℵ₀ (topCellularity X) with hμdef
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  have hμext : μ < topExtent X := by
    rcases lt_max_iff.1 hlt with h1 | h1
    · exact absurd h1 (not_lt.2 hμ)
    · exact h1
  have hne : {κ : Cardinal.{0} | ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ #D = κ}.Nonempty :=
    ⟨_, ∅, isClosed_empty, (inferInstance : DiscreteTopology (∅ : Set X)).isDiscrete, rfl⟩
  obtain ⟨_, ⟨D, hDc, hDd, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hμext
  have hκinf : ℵ₀ < Order.succ μ := lt_of_le_of_lt hμ (Order.lt_succ μ)
  have hreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  obtain ⟨D', hD'D, hD'card⟩ := Cardinal.le_mk_iff_exists_subset.1 (Order.succ_le_of_lt hlt')
  obtain ⟨𝒰, h𝒰, h𝒰d, h𝒰card⟩ :=
    CountablyParacompactCwh.exists_disjoint_nonempty_open_family_of_closedDiscrete hκinf hreg
      (h _ hκinf hreg) (FirstCountableCwh.isClosed_of_subset_of_isDiscrete hDc hDd hD'D)
      (hDd.mono hD'D) hD'card
  have hbdd : BddAbove {κ : Cardinal.{0} | ∃ 𝒰 : Set (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ 𝒰.PairwiseDisjoint id ∧ #𝒰 = κ} := by
    refine ⟨#(Set X), ?_⟩
    rintro _ ⟨𝒰, -, -, rfl⟩
    exact Cardinal.mk_set_le 𝒰
  have hle : Order.succ μ ≤ topCellularity X :=
    h𝒰card ▸ le_csSup hbdd ⟨𝒰, h𝒰, h𝒰d, rfl⟩
  exact absurd (hle.trans (le_max_right _ _)) (not_le.2 (Order.lt_succ μ))

end TopologyByExample.OpenProblems.Solutions.WatsonCountablyParacompactCwh

end
end _Consolidated_012

-- Source: WatsonGchAlephOneCwhImpliesCwh.lean
section _Consolidated_013

/-!
# Under `♢` for stationary systems and GCH, first-countable normal spaces are collectionwise
Hausdorff

Under Fleissner's diamond for stationary systems and GCH every closed discrete set of a
first-countable normal `T₁` space is point-separated
(`TopologyByExample.FirstCountableCwh.isPointSeparated_of_diamondStat_of_gch`), so such a space is
collectionwise Hausdorff whether or not it is `ℵ₁`-collectionwise Hausdorff. This proves the
statement of TBE-OP-2571 in any model of those two principles, certified by
`TopologyByExample.Forcing.diamondStatGchConsistentWithZFC` (both hold in `L`).

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.WatsonGchAlephOneCwhImpliesCwh

/-- TBE-OP-2571: under `♢` for stationary systems and GCH, every normal first-countable `T₁` space
is collectionwise Hausdorff, in particular if it is `ℵ₁`-collectionwise Hausdorff. -/
theorem op2571 (h : OrdinalCombinatorics.DiamondForStationarySystems ∧ Cardinals.GCH.{0}) :
    Opit1SetTheoretic.WatsonGchNormalFcAlephOneCwhImpliesCwh := by
  intro X _ _ _ _ _ D hDc hDd
  obtain ⟨U, hU, hdisj⟩ :=
    FirstCountableCwh.isPointSeparated_of_diamondStat_of_gch h.1 h.2 hDc hDd
  exact ⟨fun x ↦ U x, fun x ↦ hU x x.property,
    fun x y hxy ↦ hdisj x.property y.property (Subtype.val_injective.ne hxy)⟩

end TopologyByExample.OpenProblems.Solutions.WatsonGchAlephOneCwhImpliesCwh

end
end _Consolidated_013

-- Source: WatsonSpecialAronszajnDiamond.lean
section _Consolidated_014

/-!
# Watson: under `♢`, special Aronszajn trees are not countably paracompact

Watson showed that `♢_S` for every stationary `S ⊆ ω₁` implies that no special Aronszajn tree is
countably paracompact in the tree topology. The main library proves this from Fleissner's `♢` for
stationary systems
(`SpecialAronszajn.not_countablyParacompactSpace_of_diamondStat`), which proves the statement of
TBE-OP-2576 in a model of that principle, certified by
`TopologyByExample.Forcing.diamondForStationarySystemsIndependentOfZFC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.WatsonSpecialAronszajnDiamond

open TopologyByExample.OrdinalCombinatorics

/-- TBE-OP-2576: under `♢` for stationary systems, no special Aronszajn tree is countably
paracompact. -/
theorem op2576 (h : DiamondForStationarySystems) :
    Opit1SetTheoretic.WatsonSpecialAronszajnTreeNotCountablyParacompact := by
  intro T _ _ ht hmono hpred hlin hlev hspec htop
  exact SpecialAronszajn.not_countablyParacompactSpace_of_diamondStat h ht hmono hpred hlin hlev
    hspec htop

end TopologyByExample.OpenProblems.Solutions.WatsonSpecialAronszajnDiamond

end
end _Consolidated_014

-- Source: TbeOp1264.lean
section _Consolidated_015

/-!
# A ZFC Dowker space of cardinality less than `ℵ_ω`

Problem TBE-OP-1264 (Watson's Problem 48 in *Open Problems in Topology*) asks whether there is,
in ZFC, a Dowker space of cardinality less than `ℵ_ω`. In a recent preprint Carvalho and
Rodrigues construct in ZFC a Dowker space of cardinality `ℵ₂`, which answers it positively; the
library's
`TopologyByExample.DowkerAlephTwo.exists_dowkerSpace_card_le_aleph_two` gives one of cardinality at
most `ℵ₂`.

## References

* S. Watson, *Problems I wish I could solve*, in *Open Problems in Topology* (J. van Mill,
  G. M. Reed, eds.), North-Holland, 1990, Problem 48 (the question).
* R. R. Carvalho and V. de O. Rodrigues, *A Dowker P-space of cardinality ℵ₂ in ZFC*,
  arXiv:2612.09821v1 (2026), preprint (§§6–7 read in full). The mathematics is theirs; the
  library formalizes only the Dowker property and the cardinality bound of their Theorem D, with
  the departures listed in `TopologyByExample.DowkerAlephTwo.Space`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1264

/-- **Carvalho–Rodrigues (preprint).** There is a Dowker space of cardinality less than `ℵ_ω`. -/
theorem proved : Opit1SetTheoretic.WatsonDowkerCardLtAlephOmega := by
  obtain ⟨X, _, hX, hcard⟩ := DowkerAlephTwo.exists_dowkerSpace_card_le_aleph_two
  refine ⟨X, inferInstance, hX, hcard.trans_lt ?_⟩
  exact aleph_lt_aleph.mpr (Ordinal.ofNat_lt_omega0 2)

end TopologyByExample.OpenProblems.Solutions.TbeOp1264

end
end _Consolidated_015

-- Source: TbeOp0361.lean
section _Consolidated_016

/-!
# Every bounded lattice embeds in a lattice of topologies, preserving `0` and `1`

We prove
`TopologyByExample.OpenProblems.Opit1SetTheoretic.WatsonBoundedLatticeEmbedsTopologyLattice`
(Watson's Problem 104 in *Open Problems in Topology*): every bounded lattice `L` has a lattice
embedding into the lattice of topologies on some set, sending `0` to the indiscrete topology and
`1` to the discrete topology. This was proved by J. Harding and A. Pogel (Topology Appl. 105
(2000)).

Mathlib orders topologies by reverse inclusion (finer topologies are smaller), so in the statement
`0` goes to `⊤`, `1` to `⊥`, and meets and joins are exchanged.

## Proof

To an equivalence relation `E` on `X` attach the topology `satTop E` whose open sets are the
`E`-saturated sets. In Mathlib's orders this is monotone and turns `⊔` and `⊓` of equivalence
relations into `⊔` and `⊓` of topologies (a set is saturated for `E ⊔ F` iff it is saturated for
both; and the `E ⊓ F`-classes are intersections of an `E`-class and an `F`-class), sends the
identity relation to the discrete topology and the total relation to the indiscrete one, and is
injective. Composing with Whitman's theorem for the order dual of `L`
(`TbeOp0361.exists_setoid_embedding`) gives the embedding.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Topology

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0361

variable {X : Type}

/-- The topology whose open sets are the sets saturated for the equivalence relation `E`. -/
@[instance_reducible]
def satTop (E : Setoid X) : TopologicalSpace X where
  IsOpen U := ∀ x y, E x y → x ∈ U → y ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hU hV x y h hx := ⟨hU x y h hx.1, hV x y h hx.2⟩
  isOpen_sUnion S hS x y h := by
    rintro ⟨U, hU, hx⟩
    exact ⟨U, hU, hS U hU x y h hx⟩

lemma isOpen_satTop {E : Setoid X} {U : Set X} :
    IsOpen[satTop E] U ↔ ∀ x y, E x y → x ∈ U → y ∈ U := Iff.rfl

/-- An equivalence class is open for `satTop`. -/
lemma isOpen_satTop_class (E : Setoid X) (x : X) : IsOpen[satTop E] {y | E x y} :=
  fun _ _ h hy => E.trans hy h

lemma satTop_mono {E F : Setoid X} (h : E ≤ F) : satTop E ≤ satTop F :=
  TopologicalSpace.le_def.2 fun _ hU x y hxy hx => hU x y (h hxy) hx

lemma satTop_sup (E F : Setoid X) : satTop (E ⊔ F) = satTop E ⊔ satTop F := by
  rw [TopologicalSpace.ext_iff]
  intro U
  rw [isOpen_sup, isOpen_satTop, isOpen_satTop, isOpen_satTop]
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y (le_sup_left (a := E) hxy),
      fun x y hxy => h x y (le_sup_right (a := E) hxy)⟩
  · rintro ⟨hE, hF⟩ x y hxy
    have hgen : Relation.EqvGen (fun x y => E x y ∨ F x y) x y := by
      rw [Setoid.sup_eq_eqvGen] at hxy
      exact hxy
    have key : ∀ x y, Relation.EqvGen (fun x y => E x y ∨ F x y) x y → (x ∈ U ↔ y ∈ U) := by
      intro x y h
      induction h with
      | rel x y h =>
        rcases h with h | h
        · exact ⟨hE x y h, hE y x (E.symm h)⟩
        · exact ⟨hF x y h, hF y x (F.symm h)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key x y hgen).1

lemma satTop_inf (E F : Setoid X) : satTop (E ⊓ F) = satTop E ⊓ satTop F := by
  refine le_antisymm (le_inf (satTop_mono inf_le_left) (satTop_mono inf_le_right)) ?_
  refine TopologicalSpace.le_def.2 fun U hU => ?_
  let _ : TopologicalSpace X := satTop E ⊓ satTop F
  refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨{y | E x y} ∩ {y | F x y}, ?_, ?_, ?_⟩
  · rintro y ⟨hy₁, hy₂⟩
    exact hU x y (Setoid.inf_iff_and.2 ⟨hy₁, hy₂⟩) hx
  · exact IsOpen.inter (TopologicalSpace.le_def.1 inf_le_left _ (isOpen_satTop_class E x))
      (TopologicalSpace.le_def.1 inf_le_right _ (isOpen_satTop_class F x))
  · exact ⟨E.refl x, F.refl x⟩

lemma satTop_bot : satTop (⊥ : Setoid X) = ⊥ := by
  refine le_antisymm (TopologicalSpace.le_def.2 fun U _ x y hxy hx => ?_) bot_le
  have : x = y := by simpa only [Setoid.ker_def] using hxy
  exact this ▸ hx

lemma satTop_top : satTop (⊤ : Setoid X) = ⊤ := by
  refine le_antisymm le_top (TopologicalSpace.le_def.2 fun U hU => ?_)
  rw [TopologicalSpace.isOpen_top_iff]
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (Set.eq_univ_of_forall fun y => hU x y trivial hx)

lemma satTop_injective : Function.Injective (satTop (X := X)) := by
  intro E F h
  have key : ∀ {E F : Setoid X}, satTop E = satTop F → E ≤ F := by
    intro E F h x y hxy
    have : IsOpen[satTop E] {z | F x z} := h ▸ isOpen_satTop_class F x
    exact this x y hxy (F.refl x)
  exact le_antisymm (key h) (key h.symm)

/-- **Watson's Problem 104** (Harding–Pogel): every bounded lattice embeds in the lattice of
topologies on some set, sending `0` to the indiscrete and `1` to the discrete topology. -/
theorem proved : Opit1SetTheoretic.WatsonBoundedLatticeEmbedsTopologyLattice := by
  intro L _ _
  obtain ⟨X, e, he, h0, h1, hinf, hsup⟩ := exists_setoid_embedding Lᵒᵈ
  refine ⟨X, fun a => satTop (e (OrderDual.toDual a)), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact OrderDual.toDual.injective (he (satTop_injective hab))
  · change satTop (e ⊤) = ⊤
    rw [h1, satTop_top]
  · change satTop (e ⊥) = ⊥
    rw [h0, satTop_bot]
  · intro a b
    change satTop (e (OrderDual.toDual a ⊔ OrderDual.toDual b)) = _
    rw [hsup, satTop_sup]
  · intro a b
    change satTop (e (OrderDual.toDual a ⊓ OrderDual.toDual b)) = _
    rw [hinf, satTop_inf]

end TopologyByExample.OpenProblems.Solutions.TbeOp0361

end
end _Consolidated_016

-- Source: TbeOp3680.lean
section _Consolidated_017

/-!
# TBE-OP-3680: a compact scattered bipartite graph with no continuous three-coloring

We prove `disproved : ¬ StepransCompactScatteredClosedGraphThreeClopenColoring`. The space is
countable, compact and metrizable; its second derived set consists of two points and its third
derived set is empty.

An open coloring identifies the colors on the two cofinal stacks simultaneously across every
base vertex, and identifies the colors at the far ends of the left and right horizontal
rays simultaneously across all levels. The resulting finite odd walk contradicts the winding
invariant for three colors.

The proof was written by OpenAI's Codex (GPT-6.2 Astra) and checked by Claude agents and by Lean.

This file was written by OpenAI's Codex (GPT-6.2 Astra) and Claude (Anthropic's AI model) working
under the direction of Lucas Wiman (lucaswiman).
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3680

private theorem level_tendsto (s : Bool) : Tendsto (level s) atTop (𝓝 ∞) := by
  apply OnePoint.tendsto_coe_infty.comp
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, ← Nat.cofinite_eq_atTop]
  exact (show Injective (fun n : ℕ => (s, n)) from fun _ _ h => (Prod.mk.inj h).2).tendsto_cofinite

private theorem ends_agree {A : Type} [TopologicalSpace A] [CompactSpace A]
    (f : Ends × A → Fin 3) (hf : Continuous f) :
    ∃ n, ∀ a, f (level false n, a) = f (level true n, a) := by
  let U := {p : Ends × A | f p = f (∞, p.2)}
  have ho : IsOpen U := (isOpen_discrete {z : Fin 3 × Fin 3 | z.1 = z.2}).preimage
    (hf.prodMk (hf.comp (continuous_const.prodMk continuous_snd)))
  have hsub : ({∞} : Set Ends) ×ˢ (univ : Set A) ⊆ U := by
    rintro ⟨e, a⟩ ⟨he, -⟩
    exact congrArg (fun l => f (l, a)) (mem_singleton_iff.mp he)
  obtain ⟨V, W, hV, _, hv, hw, h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ ho hsub
  have ht (s : Bool) : ∀ᶠ n in atTop, level s n ∈ V :=
    level_tendsto s (hV.mem_nhds (hv (mem_singleton _)))
  obtain ⟨n, hL, hR⟩ := ((ht false).and (ht true)).exists
  refine ⟨n, fun a => ?_⟩
  exact (h (a := (level false n, a)) ⟨hL, hw (mem_univ a)⟩).trans
    (h (a := (level true n, a)) ⟨hR, hw (mem_univ a)⟩).symm

private theorem no_coloring (g : Vertex → Fin 3) (hg : Continuous g)
    (hp : ∀ a b, (a, b) ∈ graph → g a ≠ g b) : False := by
  let F (l : Ends) (b : Base) := g (layer l b)
  have cf : Continuous (fun p : Ends × Base => F p.1 p.2) := hg.comp continuous_inl
  obtain ⟨K, hK⟩ := ends_agree _ cf
  have cc : Continuous (fun p : Ends × (Ends × Bool) => F p.2.1 (p.1, p.2.2)) :=
    cf.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨N, hN⟩ := ends_agree _ cc
  refine no_winding_coloring (fun a b => (a, b) ∈ baseEdges) (ray false) (ray true)
    (ray_edge false) (ray_edge true) bridge_edge (fun n => F (level false n))
    (fun n => F (level true n)) (g apex) (fun _ _ h => hp _ _ (floor_edge h)) ?_ ?_
    (fun b => hp _ _ (apex_edge b)) K N (funext hK) ?_ ?_
  · intro n a b h
    exact ⟨hp _ _ (band_edges h false n).1, hp _ _ (band_edges h false n).2⟩
  · intro n a b h
    exact ⟨hp _ _ (band_edges h true n).1, hp _ _ (band_edges h true n).2⟩
  · exact fun k => hN (level false k, bit N)
  · exact fun k => hN (level true k, bit N)

/-- The compact scattered Hausdorff graph constructed from the two stacks is abstractly
bipartite and admits no partition into three open independent sets. -/
theorem disproved :
    ¬ Opit1SetTheoretic.StepransCompactScatteredClosedGraphThreeClopenColoring := by
  classical
  intro h
  have hsc : TopologyByExample.ScatteredSpace Vertex := inferInstance
  obtain ⟨U, V, W, hoU, hoV, hoW, dUV, dUW, dVW, cov, indU, indV, indW⟩ :=
    @h Vertex inferInstance inferInstance inferInstance hsc graph closed_graph graph_bipartite
  let g (x : Vertex) : Fin 3 := if x ∈ U then 0 else if x ∈ V then 1 else 2
  have eqs (x : Vertex) : (g x = 0 ↔ x ∈ U) ∧ (g x = 1 ↔ x ∈ V) ∧ (g x = 2 ↔ x ∈ W) := by
    have hx : x ∈ U ∪ V ∪ W := cov.symm ▸ mem_univ x
    rcases hx with (hx | hx) | hx
    · simp only [Fin.isValue, hx, ↓reduceIte, zero_ne_one, disjoint_left.mp dUV hx, Fin.reduceEq,
        disjoint_left.mp dUW hx, and_self, g]
    · simp only [Fin.isValue, disjoint_left.mp dUV.symm hx, ↓reduceIte, hx, one_ne_zero,
        Fin.reduceEq, disjoint_left.mp dVW hx, and_self, g]
    · simp only [Fin.isValue, disjoint_left.mp dUW.symm hx, ↓reduceIte,
        disjoint_left.mp dVW.symm hx, Fin.reduceEq, hx, and_self, g]
  apply no_coloring g
  · apply continuous_discrete_rng.mpr
    intro i
    fin_cases i
    · exact (show g ⁻¹' {0} = U from ext fun x => (eqs x).1) ▸ hoU
    · exact (show g ⁻¹' {1} = V from ext fun x => (eqs x).2.1) ▸ hoV
    · exact (show g ⁻¹' {2} = W from ext fun x => (eqs x).2.2) ▸ hoW
  · intro x y hxy he
    have H (i : Fin 3) (hx : g x = i) (hy : g y = i) : False := by
      fin_cases i
      · exact indU _ ((eqs x).1.mp hx) _ ((eqs y).1.mp hy) hxy
      · exact indV _ ((eqs x).2.1.mp hx) _ ((eqs y).2.1.mp hy) hxy
      · exact indW _ ((eqs x).2.2.mp hx) _ ((eqs y).2.2.mp hy) hxy
    exact H (g y) he rfl

end TopologyByExample.OpenProblems.Solutions.TbeOp3680

end
end _Consolidated_017

-- Source: TbeOp4508.lean
section _Consolidated_018

/-!
# A small infinite maximal family of mutually complementary topologies

There is a set `X` carrying an infinite family `ℱ` of mutually complementary topologies (for any
two distinct members, the coarsest topology finer than both is discrete and the finest topology
coarser than both is indiscrete) with `#ℱ < #X`, such that no further topology on `X` is
complementary to every member of `ℱ`.

The set is `X = (ℚ × ℚ) ⊕ Set (Set (ℚ × ℚ))`. For each rational `s` the topology `topS s` is the
Alexandrov topology of a preorder whose classes off the origin lie on the lines of slope `s`, with
the extra points sitting over the origin; distinct members of this family are complementary. By
Zorn's lemma the family extends to a maximal family `ℱ` of mutually complementary topologies,
which therefore admits no further complementary topology. To bound `#ℱ`, fix the point
`b = (-1, 0)`: every `topS 0`-open set containing `b` contains all the extra points, so for each
`t ∈ ℱ` other than `topS 0` the discreteness of `t ⊓ topS 0` forces `b` into the `t`-interior of
the plane. A set open in two distinct members of `ℱ` is open in their indiscrete join, so the map
sending `t` to the trace on the plane of the `t`-interior of the plane is injective. Hence
`#ℱ ≤ #(Set (ℚ × ℚ)) < #(Set (Set (ℚ × ℚ))) ≤ #X`.

The source read is S. Watson, "Problems I wish I could solve", in J. van Mill and G. M. Reed
(eds.), *Open Problems in Topology* (1990), Ch. 4, Problem 98, p. 64. The printed problem concerns
arbitrary topologies, with no separation axiom. The topologies used here are Alexandrov topologies
of preorders, which are not T₁; the T₁ analogue is not addressed. The answer is elementary for the
question as printed.

The construction was proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by the
agents and by Lean. No published source recording this answer was found. Not claimed as new (it
may well be known); not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology Cardinal
open TopologyByExample.OpenProblems.Opit1SetTheoretic

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4508

/-- Two topologies are complementary: in Mathlib's order on topologies (finer is smaller), their
meet is discrete and their join is indiscrete. -/
def Complementary (t₁ t₂ : TopologicalSpace Carrier) : Prop := t₁ ⊓ t₂ = ⊥ ∧ t₁ ⊔ t₂ = ⊤

/-- Complementarity is symmetric. -/
theorem Complementary.symm {t₁ t₂ : TopologicalSpace Carrier} (h : Complementary t₁ t₂) :
    Complementary t₂ t₁ :=
  ⟨inf_comm t₁ t₂ ▸ h.1, sup_comm t₁ t₂ ▸ h.2⟩

/-- A family of mutually complementary topologies. -/
def MutCompl (ℱ : Set (TopologicalSpace Carrier)) : Prop :=
  ∀ t₁ ∈ ℱ, ∀ t₂ ∈ ℱ, t₁ ≠ t₂ → Complementary t₁ t₂

/-- The seed family `{topS s | s ∈ ℚ}`. -/
def seed : Set (TopologicalSpace Carrier) := range topS

/-- The topologies `topS s` are pairwise distinct. -/
theorem topS_injective : Function.Injective topS := by
  intro s r h
  by_contra hsr
  have h₁ : topS s = ⊥ := by simpa only [h, Std.le_refl, inf_of_le_left] using topS_inf_eq_bot hsr
  have h₂ : topS s = ⊤ := by simpa only [h, Std.le_refl, sup_of_le_left] using topS_sup_eq_top hsr
  have hopen : IsOpen[topS s] {basePt} := by
    rw [h₁]
    trivial
  rw [h₂, TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with h | h
  · exact (singleton_nonempty _).ne_empty h
  · have : (Sum.inr ∅ : Carrier) ∈ ({basePt} : Set Carrier) := h ▸ mem_univ _
    simp only [basePt, mem_singleton_iff, reduceCtorEq] at this

/-- The seed family is mutually complementary. -/
theorem mutCompl_seed : MutCompl seed := by
  rintro _ ⟨s, rfl⟩ _ ⟨r, rfl⟩ h
  exact topS_compl fun hsr => h (hsr ▸ rfl)

/-- There is a maximal mutually complementary family containing the seed. -/
theorem exists_maximal :
    ∃ ℱ, seed ⊆ ℱ ∧ Maximal (· ∈ {ℱ | seed ⊆ ℱ ∧ MutCompl ℱ}) ℱ := by
  refine zorn_subset_nonempty _ (fun c hc hchain ⟨A, hA⟩ => ?_) seed ⟨subset_rfl, mutCompl_seed⟩
  refine ⟨⋃₀ c, ⟨(hc hA).1.trans (subset_sUnion_of_mem hA), ?_⟩,
    fun _ hs => subset_sUnion_of_mem hs⟩
  rintro t₁ ⟨B₁, hB₁, ht₁⟩ t₂ ⟨B₂, hB₂, ht₂⟩ hne
  rcases hchain.total hB₁ hB₂ with h | h
  · exact (hc hB₂).2 t₁ (h ht₁) t₂ ht₂ hne
  · exact (hc hB₁).2 t₁ ht₁ t₂ (h ht₂) hne

/-- If `t ⊓ topS 0` is discrete, the base point lies in the `t`-interior of the plane. -/
theorem basePt_mem_interior {t : TopologicalSpace Carrier} (h : t ⊓ topS 0 = ⊥) :
    basePt ∈ @interior Carrier t (range Sum.inl) := by
  have hmem : {basePt} ∈ @nhds Carrier (t ⊓ topS 0) basePt := by
    rw [h]
    exact @IsOpen.mem_nhds _ ⊥ _ _ trivial rfl
  rw [nhds_inf, Filter.mem_inf_iff] at hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := hmem
  obtain ⟨O, hOV, hO, hbO⟩ := (@mem_nhds_iff _ (topS 0) _ _).1 hV
  rw [@mem_interior_iff_mem_nhds _ t]
  refine Filter.mem_of_superset hU fun z hz => ?_
  cases z with
  | inl p => exact mem_range_self p
  | inr k =>
    have : (Sum.inr k : Carrier) ∈ ({basePt} : Set Carrier) :=
      hUV ▸ ⟨hz, hOV (inr_mem_of_basePt_mem hO hbO k)⟩
    simp only [basePt, mem_singleton_iff, reduceCtorEq] at this

/-- The trace on the plane of the `t`-interior of the plane. -/
def trace (t : TopologicalSpace Carrier) : Set (ℚ × ℚ) :=
  Sum.inl ⁻¹' @interior Carrier t (range Sum.inl)

/-- The trace determines the `t`-interior of the plane. -/
theorem image_trace (t : TopologicalSpace Carrier) :
    Sum.inl '' trace t = @interior Carrier t (range Sum.inl) := by
  refine image_preimage_eq_of_subset fun z hz => ?_
  exact interior_subset hz

/-- On a mutually complementary family containing `topS 0`, the trace map is injective. -/
theorem trace_injOn {ℱ : Set (TopologicalSpace Carrier)} (hℱ : MutCompl ℱ) (h0 : topS 0 ∈ ℱ) :
    InjOn trace ℱ := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne
  have hW : @interior Carrier t₁ (range Sum.inl) = @interior Carrier t₂ (range Sum.inl) := by
    rw [← image_trace, ← image_trace, heq]
  have hopen : IsOpen[t₁ ⊔ t₂] (@interior Carrier t₁ (range Sum.inl)) :=
    isOpen_sup.2 ⟨@isOpen_interior _ t₁ _, hW ▸ @isOpen_interior _ t₂ _⟩
  rw [(hℱ t₁ ht₁ t₂ ht₂ hne).2, TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with h | h
  · have hb : basePt ∈ @interior Carrier t₁ (range Sum.inl) := by
      by_cases h₁ : t₁ = topS 0
      · subst h₁
        rw [hW]
        exact basePt_mem_interior (hℱ t₂ ht₂ _ h0 (Ne.symm hne)).1
      · exact basePt_mem_interior (hℱ t₁ ht₁ _ h0 h₁).1
    rw [h] at hb
    exact hb
  · have : (Sum.inr ∅ : Carrier) ∈ range (Sum.inl : ℚ × ℚ → Carrier) :=
      @interior_subset _ t₁ _ _ (by rw [h]; exact mem_univ _)
    simp only [mem_range, reduceCtorEq, exists_const] at this

/-- Watson's problem has a positive answer: there is a set carrying an infinite family of mutually
complementary topologies, of cardinality smaller than the set, admitting no further topology
complementary to all its members. -/
theorem proved : WatsonSmallInfiniteMaximalMutuallyComplementary := by
  obtain ⟨ℱ, hseed, ⟨-, hℱ⟩, hmax⟩ := exists_maximal
  refine ⟨Carrier, ℱ, ?_, ?_, hℱ, ?_⟩
  · exact (infinite_range_of_injective topS_injective).mono hseed
  · have h0 : topS 0 ∈ ℱ := hseed (mem_range_self 0)
    calc #ℱ ≤ #(Set (ℚ × ℚ)) := mk_le_of_injective (f := fun t : ℱ => trace t.val)
            fun a b h => Subtype.ext (trace_injOn hℱ h0 a.property b.property h)
      _ < #(Set (Set (ℚ × ℚ))) := by
            rw [mk_set (α := Set (ℚ × ℚ))]
            exact cantor _
      _ ≤ #Carrier := mk_le_of_injective Sum.inr_injective
  · rintro ⟨s, hs, hcompl⟩
    have hmem : insert s ℱ ∈ {ℱ | seed ⊆ ℱ ∧ MutCompl ℱ} := by
      refine ⟨hseed.trans (subset_insert _ _), ?_⟩
      rintro t₁ (rfl | ht₁) t₂ (rfl | ht₂) hne
      · exact absurd rfl hne
      · exact hcompl t₂ ht₂
      · exact Complementary.symm (hcompl t₁ ht₁)
      · exact hℱ t₁ ht₁ t₂ ht₂ hne
    exact hs (hmax hmem (subset_insert _ _) (mem_insert _ _))

end TopologyByExample.OpenProblems.Solutions.TbeOp4508

end
end _Consolidated_018

-- Source: TbeOp2578.lean
section _Consolidated_019

/-!
# TBE-OP-2578: `[0, 1]^{ω₁}` does not have the complete invariance property

Weiss asked (van Mill–Reed, *Open Problems in Topology*, 1990, Chapter 5, Question A3) about the
complete invariance property of uncountable powers of `[0, 1]`; this problem is the case
`[0, 1]^{ω₁}`: is every nonempty closed subset the exact fixed-point set of a continuous
self-map? The answer is no, in ZFC: P. Koszmider, *On the complete
invariance property in some uncountable products*, Canad. Math. Bull. 35 (1992), 221–229,
Theorem 16. This file records the negative answer; the proof is in
`TopologyByExample.CompleteInvariance.not_completeInvariance_omegaOne`.

Koszmider's paper was read in full; the text of the question in van Mill–Reed was not read (its
wording is taken from the catalogue and from Koszmider's introduction). The formal proof follows
Koszmider's plan with simplifications of the agents' own, described in the modules it imports.
This is a formalization of a published result and is not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2578

/-- **TBE-OP-2578 is disproved.** Not every nonempty closed subset of `[0, 1]^{ω₁}` is the
fixed-point set of a continuous self-map (Koszmider 1992). -/
theorem disproved : ¬ Opit1SetTheoretic.WeissUnitIntervalAlephOnePowerCip :=
  CompleteInvariance.not_completeInvariance_omegaOne

end TopologyByExample.OpenProblems.Solutions.TbeOp2578

end
end _Consolidated_019

-- Source: TbeOp3691.lean
section _Consolidated_020

/-!
# `MA(ℵ₁)` makes normal locally compact metalindelöf spaces paracompact

Problem TBE-OP-3691 (Watson's Problem 19 in *Open Problems in Topology*) asks whether `MA(ℵ₁)`
implies that every normal, locally compact, metalindelöf Hausdorff space is paracompact.
Gruenhage and Koszmider proved that it does. The proof is an induction on the cardinality of a
point-countable open cover by sets with compact closures; the separation property
`TopologyByExample.MaMetaLindelof.SepProp`, which holds for every regular `κ > ℵ₁` in ZFC and for
`κ = ℵ₁` under `MA(ℵ₁)`, replaces collectionwise Hausdorffness in the induction.

The formalization follows the structure of their proof, with these departures:
* the point-countable refinement by open σ-compact sets with compact closures is proved directly
  by a shrinking argument (`MaMetaLindelof.Shrinking`) rather than quoted;
* the `MA(ℵ₁)` colouring uses a poset of finite coloured conditions whose countable chain
  condition is proved directly (`MaMetaLindelof.MAColoring`);
* the ZFC colouring above `ℵ₁` uses a rank argument with `ℵ₁` colours
  (`MaMetaLindelof.PointCountableColoring`);
* in the stationary case, the boundary points are first arranged into a closed discrete set, from
  which disjoint compact neighbourhoods and convergent countable sets are built
  (`MaMetaLindelof.Core`);
* the cardinal induction is adapted from the library's proof of Balogh's theorem
  (`MaMetaLindelof.Induction`).

## References

* S. Watson, *Problems I wish I could solve*, in *Open Problems in Topology* (J. van Mill,
  G. M. Reed, eds.), North-Holland, 1990, Problem 19 (the question).
* G. Gruenhage and P. Koszmider, *The Arkhangel'skiĭ–Tall problem under Martin's Axiom*,
  Fund. Math. 149 (1996), 275–285 (read in full; Main Result, metalindelöf part).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Cardinal TopologyByExample.MaMetaLindelof

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3691

/-- **Gruenhage–Koszmider.** Under `MA(ℵ₁)`, every normal, locally compact, metalindelöf
Hausdorff space is paracompact. -/
theorem proved : Opit1SetTheoretic.WatsonMaAlephOneNormalLcMetaLindelofParacompact := by
  intro hMA X _ _ _ _ hml
  obtain ⟨ι, W, hWo, -, hWcl, -, hWpc, hWcov⟩ :=
    exists_pointCountable_sigmaCompact_refinement hml {Set.univ} (by simp) (by simp)
  exact gk_induction (fun Y _ _ κ hκ hreg ↦ sepProp_of_martinsAxiom hMA Y κ hκ hreg) #ι hWo hWcl
    hWpc hWcov le_rfl hml

end TopologyByExample.OpenProblems.Solutions.TbeOp3691

end
end _Consolidated_020
