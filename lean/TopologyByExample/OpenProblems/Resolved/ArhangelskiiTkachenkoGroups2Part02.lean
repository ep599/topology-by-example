/-
Copyright (c) 2026 Lucas Wiman, Evgenii Pavlov, David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman, Evgenii Pavlov, David R. MacIver
-/
module

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Fintype.Order
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TopologyByExample.Theorems.MarkovFree
public import TopologyByExample.Theorems.Consolidated.GeneralLayer018
public import TopologyByExample.Theorems.Consolidated.GeneralLayer022
public import TopologyByExample.OpenProblems.Resolved.ArhangelskiiTkachenkoGroups2
public import TopologyByExample.OpenProblems.Resolved.Helpers.Dimension
public import TopologyByExample.OpenProblems.Resolved.Helpers.FreeBoolean
public import TopologyByExample.OpenProblems.Resolved.Helpers.TbeOp3236

/-!
# Consolidated module `TopologyByExample.OpenProblems.Resolved.ArhangelskiiTkachenkoGroups2Part02`

Consolidated from 26 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: RFactorizable/Factorization.lean
section _Consolidated_001

/-!
# `ℝ`-factorizable paratopological groups

A paratopological group `G` is *`ℝ`-factorizable* if every continuous `f : G → ℝ` factors as
`f = g ∘ π`, where `π` is a continuous homomorphism of `G` onto a second-countable
paratopological group `H` and `g : H → ℝ` is continuous. Requiring `H` to be `T₁`, Hausdorff, or
regular and `T₁` gives the notions of `ℝ₁`-, `ℝ₂`- and `ℝ₃`-factorizability of Sanchis and
Tkachenko (`IsROneFactorizableParatop`, `IsRTwoFactorizableParatop`,
`IsRThreeFactorizableParatop`).

We prove that all four notions coincide, a theorem of Xie, Lin and Tkachenko: a factorization
through any second-countable paratopological group `H` can be pushed on to the regular
reflection of `H` (`TopologyByExample.RegularReflection`), which is a regular `T₁`
second-countable paratopological group.

We then prove that `ℝ`-factorizability passes to quotients: if `q : G →* H` is a surjective
homomorphism and a quotient map (for instance a continuous open surjective homomorphism), and `G`
is `ℝ`-factorizable, then so is `H`. No separation axiom is needed on `G` or `H`. Given
`f : H → ℝ`, factor `f ∘ q = g ∘ π` through `π : G → K`; then `g` is constant on the cosets of
the normal subgroup `π (ker q)`, so `f` factors through `K ⧸ π (ker q)`, which is again a
second-countable paratopological group. With the coincidence theorem, the same holds for `ℝ₁`,
`ℝ₂` and `ℝ₃`. This is a theorem of Peng and Zhang (for continuous open homomorphisms).

## Main definitions

* `TopologyByExample.RFactorizable.IsRFactorizableParatop`: factorization through
  second-countable paratopological groups with no separation axiom.

## Main results

* `TopologyByExample.RFactorizable.IsRFactorizableParatop.isRThreeFactorizableParatop`:
  `ℝ`-factorizable implies `ℝ₃`-factorizable.
* `TopologyByExample.RFactorizable.isROneFactorizableParatop_iff`,
  `isRTwoFactorizableParatop_iff`, `isRThreeFactorizableParatop_iff`: the coincidence theorem.
* `TopologyByExample.RFactorizable.IsRFactorizableParatop.of_isQuotientMap` and its `ℝ₁`, `ℝ₂`,
  `ℝ₃` versions: quotients of factorizable groups are factorizable.

## References

* M. Sanchis, M. Tkachenko, *`ℝ`-factorizable paratopological groups*, Topology Appl. 157
  (2010), 800–808.
* L.-H. Xie, S. Lin, M. Tkachenko, *Factorization properties of paratopological groups*,
  Topology Appl. 160 (2013), 1902–1917, Theorem 3.8.
* L.-X. Peng, P. Zhang, *`ℝ`-factorizable, simply sm-factorizable paratopological groups and
  their quotients*, Topology Appl. 258 (2019), 378–391, Theorem 1.7.
* L.-H. Xie, P.-F. Yan, *The continuous d-open homomorphism images and subgroups of
  `ℝ`-factorizable paratopological groups*, arXiv:1905.09577 (2019), Theorem 1.2 and
  Corollary 2.8, which state the two theorems above.

The papers of Xie, Lin and Tkachenko and of Peng and Zhang were not obtained; the statements are
taken from Xie and Yan, and the proofs here were written directly.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.RFactorizable

/-- The library's `IsParatopologicalGroup` is Mathlib's `ContinuousMul`. -/
theorem isParatopologicalGroup_iff_continuousMul {G : Type*} [Group G] [TopologicalSpace G] :
    IsParatopologicalGroup G ↔ ContinuousMul G :=
  ⟨fun h => ⟨h⟩, fun h => h.continuous_mul⟩

/-- A paratopological group `G` is *`ℝ`-factorizable* if every continuous `f : G → ℝ` factors
through a continuous surjective homomorphism onto a second-countable paratopological group, with
no separation axiom imposed on that group. -/
def IsRFactorizableParatop (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ f : G → ℝ, Continuous f →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (π : G →* H) (g : H → ℝ),
      IsParatopologicalGroup H ∧ SecondCountableTopology H ∧
      Continuous π ∧ Function.Surjective π ∧ Continuous g ∧ ∀ x : G, f x = g (π x)

variable {G : Type} [Group G] [TopologicalSpace G]

/-- **Xie–Lin–Tkachenko**: an `ℝ`-factorizable paratopological group is `ℝ₃`-factorizable. A
factorization through `H` is pushed on to the regular reflection of `H`. -/
theorem IsRFactorizableParatop.isRThreeFactorizableParatop (hG : IsRFactorizableParatop G) :
    IsRThreeFactorizableParatop G := by
  intro f hf
  obtain ⟨H, _, _, π, g, hH, _, hπ, hπs, hg, hfg⟩ := hG f hf
  have : ContinuousMul H := ⟨hH⟩
  exact ⟨RegularReflection H, inferInstance, inferInstance, RegularReflection.mk.comp π,
    RegularReflection.lift g hg, continuous_mul, inferInstance, inferInstance, inferInstance,
    RegularReflection.continuous_mk.comp hπ, RegularReflection.surjective_mk.comp hπs,
    RegularReflection.continuous_lift hg, fun x => hfg x⟩

/-- An `ℝ₃`-factorizable paratopological group is `ℝ₂`-factorizable. -/
theorem IsRThreeFactorizableParatop.isRTwoFactorizableParatop
    (hG : IsRThreeFactorizableParatop G) : IsRTwoFactorizableParatop G := by
  intro f hf
  obtain ⟨H, _, _, π, g, hH, _, _, _, hπ, hπs, hg, hfg⟩ := hG f hf
  exact ⟨H, inferInstance, inferInstance, π, g, hH, inferInstance, inferInstance, hπ, hπs, hg,
    hfg⟩

/-- An `ℝ₂`-factorizable paratopological group is `ℝ₁`-factorizable. -/
theorem IsRTwoFactorizableParatop.isROneFactorizableParatop
    (hG : IsRTwoFactorizableParatop G) : IsROneFactorizableParatop G := by
  intro f hf
  obtain ⟨H, _, _, π, g, hH, _, _, hπ, hπs, hg, hfg⟩ := hG f hf
  exact ⟨H, inferInstance, inferInstance, π, g, hH, inferInstance, inferInstance, hπ, hπs, hg,
    hfg⟩

/-- An `ℝ₁`-factorizable paratopological group is `ℝ`-factorizable. -/
theorem IsROneFactorizableParatop.isRFactorizableParatop
    (hG : IsROneFactorizableParatop G) : IsRFactorizableParatop G := by
  intro f hf
  obtain ⟨H, _, _, π, g, hH, _, _, hπ, hπs, hg, hfg⟩ := hG f hf
  exact ⟨H, inferInstance, inferInstance, π, g, hH, inferInstance, hπ, hπs, hg, hfg⟩

/-- `ℝ₁`-factorizability is `ℝ`-factorizability. -/
theorem isROneFactorizableParatop_iff :
    IsROneFactorizableParatop G ↔ IsRFactorizableParatop G :=
  ⟨IsROneFactorizableParatop.isRFactorizableParatop, fun h =>
    IsRTwoFactorizableParatop.isROneFactorizableParatop
      (IsRThreeFactorizableParatop.isRTwoFactorizableParatop
        (IsRFactorizableParatop.isRThreeFactorizableParatop h))⟩

/-- `ℝ₂`-factorizability is `ℝ`-factorizability. -/
theorem isRTwoFactorizableParatop_iff :
    IsRTwoFactorizableParatop G ↔ IsRFactorizableParatop G :=
  ⟨fun h => IsROneFactorizableParatop.isRFactorizableParatop
      (IsRTwoFactorizableParatop.isROneFactorizableParatop h), fun h =>
    IsRThreeFactorizableParatop.isRTwoFactorizableParatop
      (IsRFactorizableParatop.isRThreeFactorizableParatop h)⟩

/-- `ℝ₃`-factorizability is `ℝ`-factorizability. -/
theorem isRThreeFactorizableParatop_iff :
    IsRThreeFactorizableParatop G ↔ IsRFactorizableParatop G :=
  ⟨fun h => IsROneFactorizableParatop.isRFactorizableParatop
      (IsRTwoFactorizableParatop.isROneFactorizableParatop
        (IsRThreeFactorizableParatop.isRTwoFactorizableParatop h)),
    IsRFactorizableParatop.isRThreeFactorizableParatop⟩

section Quotient

variable {H : Type} [Group H] [TopologicalSpace H]

/-- **Peng–Zhang**: the image of an `ℝ`-factorizable paratopological group under a surjective
homomorphism which is a quotient map is `ℝ`-factorizable. No separation axiom is assumed. -/
theorem IsRFactorizableParatop.of_isQuotientMap (hG : IsRFactorizableParatop G) (q : G →* H)
    (hq : IsQuotientMap q) : IsRFactorizableParatop H := by
  intro f hf
  obtain ⟨K, _, _, π, g, hK, _, hπ, hπs, hg, hfg⟩ := hG (f ∘ q) (hf.comp hq.continuous)
  have : ContinuousMul K := ⟨hK⟩
  set S : Subgroup K := q.ker.map π
  have : S.Normal := q.normal_ker.map π hπs
  -- `g` is constant on the cosets of `S`.
  have hgS : ∀ k s, s ∈ S → g (k * s) = g k := by
    rintro k _ ⟨n, hn, rfl⟩
    obtain ⟨x, rfl⟩ := hπs k
    rw [← map_mul, ← hfg, ← hfg]
    simp only [Function.comp_apply, map_mul, (MonoidHom.mem_ker).1 hn, mul_one]
  -- The induced continuous function on `K ⧸ S`.
  let g' : K ⧸ S → ℝ := Quotient.lift g fun a b hab => by
    have : a⁻¹ * b ∈ S := QuotientGroup.leftRel_apply.1 hab
    rw [← hgS a _ this, mul_inv_cancel_left]
  have hg' : Continuous g' := (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 hg
  -- Points of `G` with the same image in `H` have the same image in `K ⧸ S`.
  have hwd : ∀ x y : G, q x = q y → (π x : K ⧸ S) = π y := by
    intro x y hxy
    refine QuotientGroup.eq.2 ⟨x⁻¹ * y, ?_, by simp only [map_mul, map_inv]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
  have hqs := hq.surjective
  let φfun : H → K ⧸ S := fun h => (π (Function.surjInv hqs h) : K ⧸ S)
  have hφq : ∀ x, φfun (q x) = π x := fun x => hwd _ _ (Function.surjInv_eq hqs _)
  let φ : H →* K ⧸ S :=
    { toFun := φfun
      map_one' := by
        rw [← map_one q, hφq, map_one, QuotientGroup.mk_one]
      map_mul' := by
        intro a b
        obtain ⟨x, rfl⟩ := hqs a
        obtain ⟨y, rfl⟩ := hqs b
        rw [← map_mul, hφq, hφq, hφq, map_mul, QuotientGroup.mk_mul] }
  have hφ : Continuous φ := by
    refine hq.continuous_iff.2 ?_
    have : (φ ∘ q : G → K ⧸ S) = (fun x => (π x : K ⧸ S)) := funext hφq
    rw [this]
    exact QuotientGroup.continuous_mk.comp hπ
  have hφs : Function.Surjective φ := by
    intro z
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := hπs k
    exact ⟨q x, hφq x⟩
  refine ⟨K ⧸ S, inferInstance, inferInstance, φ, g', continuous_mul, inferInstance, hφ, hφs,
    hg', fun h => ?_⟩
  obtain ⟨x, rfl⟩ := hqs h
  change f (q x) = g' (φfun (q x))
  rw [hφq]
  exact hfg x

/-- The image of an `ℝ₁`-factorizable paratopological group under a surjective homomorphism which
is a quotient map is `ℝ₁`-factorizable. -/
theorem IsROneFactorizableParatop.of_isQuotientMap (hG : IsROneFactorizableParatop G)
    (q : G →* H) (hq : IsQuotientMap q) : IsROneFactorizableParatop H :=
  isROneFactorizableParatop_iff.2 <|
    (isROneFactorizableParatop_iff.1 hG).of_isQuotientMap q hq

/-- The image of an `ℝ₂`-factorizable paratopological group under a surjective homomorphism which
is a quotient map is `ℝ₂`-factorizable. -/
theorem IsRTwoFactorizableParatop.of_isQuotientMap (hG : IsRTwoFactorizableParatop G)
    (q : G →* H) (hq : IsQuotientMap q) : IsRTwoFactorizableParatop H :=
  isRTwoFactorizableParatop_iff.2 <|
    (isRTwoFactorizableParatop_iff.1 hG).of_isQuotientMap q hq

/-- The image of an `ℝ₃`-factorizable paratopological group under a surjective homomorphism which
is a quotient map is `ℝ₃`-factorizable. -/
theorem IsRThreeFactorizableParatop.of_isQuotientMap (hG : IsRThreeFactorizableParatop G)
    (q : G →* H) (hq : IsQuotientMap q) : IsRThreeFactorizableParatop H :=
  isRThreeFactorizableParatop_iff.2 <|
    (isRThreeFactorizableParatop_iff.1 hG).of_isQuotientMap q hq

end Quotient

end TopologyByExample.RFactorizable

end
end _Consolidated_001

-- Source: TbeOp1515.lean
section _Consolidated_002

/-!
# Submetrizability need not lift from a two-point orbit quotient

Problem TBE-OP-1515 (A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related
Structures*, 2008, Open Problem 10.4.1) asks whether a Tychonoff space `X` with a continuous
action of a compact metrizable group `G` must be submetrizable when the orbit space `X/G` is.
The answer is no, already for the two-element group acting freely. The base consists of two
copies of the tree of finite sequences of naturals and one end for each branch, coded
injectively into a Polish space; this makes the orbit space submetrizable. Above each place
there are two sheets, and the topology of `X` is generated by the code and one discrete
coordinate per place. Along each branch the two sides converge to the two sheets over its end,
either in the same order or swapped, the choice being made by diagonalising against all
real-valued functions on the tree: for a continuous injection `f` of `X` into a metric space,
the branch indexing the profile `u ↦ dist (f (0, u, 1)) (f (1, u, 1))` gives a contradiction.
No published source recording this answer was found; not claimed as new.

The proof was written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by Claude
agents and by Lean.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1515

open Set Filter Topology TopologicalSpace Function

noncomputable section

open Cardinal ArhangelskiiTkachenkoGroups2

private def profiles : Branch ≃ (List ℕ → ℝ) := by
  apply Classical.choice
  apply Cardinal.eq.mp
  simp only [Branch, mk_pi, mk_eq_aleph0, prod_const, lift_eq_id, id_eq, aleph0_power_aleph0,
      mk_real, continuum_power_aleph0]

private def closeAlong (r : Branch) : Prop :=
  Tendsto (fun n ↦ profiles r (initialSegment r n)) atTop (𝓝 0)

private def twist (r : Branch) : Sheet := by
  classical exact if closeAlong r then Equiv.swap false true else 1

private theorem separates {M : Type} [MetricSpace M] (f : Total twist → M)
    (hc : Continuous f) : ¬ Injective f := by
  classical
  intro hi
  let d (s : List ℕ) := dist (f ⟨.node false s, 1⟩) (f ⟨.node true s, 1⟩)
  let r := profiles.symm d
  have hr : profiles r = d := profiles.apply_symm_apply _
  have lim (side : Bool) : Tendsto (fun n ↦ f ⟨.node side (initialSegment r n), 1⟩) atTop
      (𝓝 (f ⟨.endPt r, if side then twist r else 1⟩)) := by
    simpa only [comp_def, mul_ite, one_mul,
        mul_one] using hc.continuousAt.tendsto.comp (node_tendsto twist r side 1)
  have hh := (lim false).dist (lim true)
  simp only [Bool.false_eq_true, ite_false, ite_true] at hh
  change Tendsto (fun n ↦ d (initialSegment r n)) atTop
    (𝓝 (dist (f ⟨.endPt r, 1⟩) (f ⟨.endPt r, twist r⟩))) at hh
  have he : closeAlong r ↔ twist r = 1 := by
    rw [closeAlong, hr]
    constructor
    · intro h
      have hd := tendsto_nhds_unique hh h
      exact (congrArg Total.sheet (hi (dist_eq_zero.mp hd))).symm
    · intro h
      simpa only [h, dist_self] using hh
  by_cases h : closeAlong r
  · have bad := congrArg (fun s : Sheet ↦ s false) (he.mp h)
    simp only [twist, h, ↓reduceIte, Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq,
        Bool.true_eq_false] at bad
  · exact h (he.mpr (by simp only [twist, h, ↓reduceIte]))

private theorem not_submetrizable : ¬ SubmetrizableSpace (Total twist) := by
  intro h
  rcases h.exists_metrizable_le with ⟨t, ht, hm⟩
  exact @separates (Total twist) (@metrizableSpaceMetric _ t hm) id
    (@continuous_id_of_le _ instTopologicalSpaceTotal t ht) injective_id

private theorem submetrizable_of_injection {X Y : Type} [t : TopologicalSpace X]
    [u : TopologicalSpace Y] [MetrizableSpace Y] {f : X → Y} (hc : Continuous f)
    (hi : Injective f) : SubmetrizableSpace X := by
  have hle := continuous_iff_le_induced.mp hc
  refine ⟨induced f u, hle, ?_⟩
  let : TopologicalSpace X := induced f u
  exact (show IsEmbedding f from ⟨⟨rfl⟩, hi⟩).metrizableSpace

/-- A Tychonoff space admitting a continuous action of the two-element group with submetrizable
orbit space need not be submetrizable. -/
theorem disproved : ¬ CompactMetricGroupActionSubmetrizableOrbitSpace := by
  intro h
  let : TopologicalSpace Sheet := ⊥
  have := discreteTopology_bot Sheet
  let q := Total.place (tw := twist)
  let : TopologicalSpace Place := coinduced q inferInstance
  have hq : IsQuotientMap q := ⟨⟨rfl⟩, fun x ↦ ⟨⟨x, 1⟩, rfl⟩⟩
  have hbase : Continuous baseCode := hq.continuous_iff.mpr (continuous_baseCode twist)
  apply not_submetrizable (h Sheet (Total twist) Place translate q inferInstance inferInstance
    inferInstance inferInstance inferInstance ?_ hq ?_
    (submetrizable_of_injection hbase baseCode_injective))
  · refine ⟨continuous_prod_of_discrete_left.mpr continuous_translate, ?_, ?_⟩
    · rintro ⟨x, s⟩
      simp only [translate, one_mul]
    · rintro g h ⟨x, s⟩
      simp only [translate, mul_assoc]
  · rintro ⟨x, g⟩ ⟨y, h⟩
    constructor
    · rintro (rfl : x = y)
      exact ⟨h * g⁻¹, by simp only [translate, inv_mul_cancel_right]⟩
    · rintro ⟨a, he⟩
      have hxy := congrArg (Total.place (tw := twist)) he
      exact hxy

end

end TopologyByExample.OpenProblems.Solutions.TbeOp1515

end
end _Consolidated_002

-- Source: TbeOp1957/CountableFamily.lean
section _Consolidated_003

/-!
# A countable family of tests stable under translations and pair detection

Each stage adds translations by a countable dense set of group elements and the
countably many witnesses needed for all basic neighborhoods at the previous stage.

The proof was written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by Claude
agents and by Lean.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1957

variable {X G Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
variable [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

/-- A countable family of continuous observations. -/
structure Family (X : Type) [TopologicalSpace X] where
  /-- Its set of functions. -/
  carrier : Set (Test X)
  /-- Countability of the set of functions. -/
  countable : carrier.Countable

instance (S : Family X) : Countable S.carrier := S.countable.to_subtype

private theorem countable_values (S : Family X) :
    SecondCountableTopology (S.carrier → unitInterval) := inferInstance

private def translate (g : G) (f : Test X) : Test X :=
  ⟨fun x => f (g • x), f.continuous.comp (continuous_const_smul _)⟩

private def stageWindow (S : Family X) (B : countableBasis (S.carrier → unitInterval)) :=
  evaluate S.carrier ⁻¹' B.val

private theorem stage [SecondCountableTopology Q] [CompletelyRegularSpace X] (q : X → Q)
    (hq : IsOpenMap q) (D : Set G) (hD : D.Countable) (R : ℕ → Set (X × X))
    (hr : ∀ n, IsClosed (R n)) (S : Family X) :
    ∃ T : Family X, S.carrier ⊆ T.carrier ∧
      (∀ g ∈ D, ∀ f ∈ S.carrier, translate g f ∈ T.carrier) ∧
      ∀ n B, ∀ x ∈ stageWindow S B, ∀ y ∈ stageWindow S B, q x = q y → (x, y) ∉ R n →
        ∃ a ∈ stageWindow S B, ∃ b ∈ stageWindow S B, q a = q x ∧ q b = q x ∧
          Detects T.carrier (R n) a b := by
  classical
  have hw (B) : IsOpen (stageWindow S B) :=
    (isOpen_of_mem_countableBasis B.property).preimage (continuous_evaluate _)
  choose T ht hp using fun (n : ℕ) B => select_tests q hq (hw B) (hr n)
  let L := S.carrier ∪ (fun p : G × Test X => translate p.1 p.2) '' (D ×ˢ S.carrier)
  have hL : L.Countable := S.countable.union ((hD.prod S.countable).image _)
  let E := L ∪ ⋃ n, ⋃ B, T n B
  refine ⟨⟨E, hL.union (countable_iUnion fun n => countable_iUnion (ht n))⟩,
    fun _ h => Or.inl (Or.inl h), fun g hg f hf => Or.inl (Or.inr ⟨(g, f), ⟨hg, hf⟩, rfl⟩), ?_⟩
  intro n B x hx y hy hxy hn
  obtain ⟨a, ha, b, hb, hax, hbx, h⟩ := hp n B x hx y hy hxy hn
  exact ⟨a, ha, b, hb, hax, hbx, h.mono (fun _ hh => Or.inr (mem_iUnion₂.mpr ⟨n, B, hh⟩))⟩

private def allValues (F : ℕ → Family X) (x : X) (n : ℕ) := evaluate (F n).carrier x

private theorem finite_window (F : ℕ → Family X) (hm : Monotone fun n => (F n).carrier)
    {x : X} {W : Set (∀ n, (F n).carrier → unitInterval)} (hW : W ∈ 𝓝 (allValues F x)) :
    ∃ n B, x ∈ stageWindow (F n) B ∧ stageWindow (F n) B ⊆ allValues F ⁻¹' W := by
  classical
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨N, hN, U, hU, hsub⟩ := hW
  obtain ⟨n, hn⟩ := hN.exists_le
  let r (i : N) (t : (F n).carrier → unitInterval) (f : (F i.val).carrier) :=
    t ⟨f.val, hm (hn i.val i.property) f.property⟩
  have hr (i : N) : Continuous (r i) := continuous_pi fun _ => continuous_apply _
  let T := ⋂ i : N, r i ⁻¹' U i.val
  have : Finite N := hN.to_subtype
  have hT : T ∈ 𝓝 (evaluate (F n).carrier x) :=
    iInter_mem.mpr fun i => (hr i).continuousAt (hU i.val)
  obtain ⟨B, hB, hxB, hBT⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp hT
  refine ⟨n, ⟨B, hB⟩, hxB, fun z hz => hsub (fun i hi => ?_)⟩
  exact mem_iInter.mp (hBT hz) ⟨i, hi⟩

/-- There is a single second-countable factor which respects the group action and detects
separated pairs in every neighborhood of a common image, within the same original orbit. -/
theorem countable_factor [SecondCountableTopology Q] [SecondCountableTopology G]
    [CompletelyRegularSpace X] (q : X → Q) (hq : IsOpenMap q)
    (R : ℕ → Set (X × X)) (hr : ∀ n, IsClosed (R n)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SecondCountableTopology Y) (_ : T2Space Y)
      (f : X → Y), Continuous f ∧ (∀ g : G, ∀ a b, f a = f b → f (g • a) = f (g • b)) ∧
      ∀ (n : ℕ) (x y : X), q x = q y → f x = f y → (x, y) ∉ R n →
        ∀ W ∈ 𝓝 (f x), ∃ a b, q a = q x ∧ q b = q x ∧ f a ∈ W ∧ f b ∈ W ∧
          ∀ u v, f u = f a → f v = f b → (u, v) ∉ R n := by
  classical
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense G
  choose next hsub htr htest using stage q hq D hD R hr
  let F (n : ℕ) : Family X := Nat.rec (⟨∅, countable_empty⟩ : Family X) (fun _ S => next S) n
  have hm : Monotone (fun n => (F n).carrier) := monotone_nat_of_le_succ fun n => hsub (F n)
  let f := allValues F
  let Y := ∀ n, (F n).carrier → unitInterval
  have _ (n : ℕ) : SecondCountableTopology ((F n).carrier → unitInterval) := countable_values (F n)
  have hY : SecondCountableTopology Y := inferInstanceAs
    (SecondCountableTopology (∀ n, (F n).carrier → unitInterval))
  refine ⟨Y, (inferInstance : TopologicalSpace Y), hY, inferInstance, f,
    continuous_pi (fun n => continuous_evaluate _), ?_, ?_⟩
  · intro g a b he
    funext n t
    let A := {k : G | t.val (k • a) = t.val (k • b)}
    have hA : IsClosed A := isClosed_eq
      (t.val.continuous.comp (continuous_id.smul continuous_const))
      (t.val.continuous.comp (continuous_id.smul continuous_const))
    apply closure_minimal (s := D) _ hA (hdense g)
    intro k hk
    exact congrFun (congrFun he (n + 1)) ⟨translate k t.val, htr (F n) k hk t.val t.property⟩
  · intro n x y hqxy hxy hsep W hW
    obtain ⟨m, B, hx, hBW⟩ := finite_window F hm hW
    have hy : y ∈ stageWindow (F m) B := by
      change f y m ∈ B.val
      rw [← congrFun hxy m]
      exact hx
    obtain ⟨a, ha, b, hb, hax, hbx, h⟩ := htest (F m) n B x hx y hy hqxy hsep
    exact ⟨a, b, hax, hbx, hBW ha, hBW hb, fun u v hu hv =>
      h u v (congrFun hu (m + 1)) (congrFun hv (m + 1))⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp1957

end
end _Consolidated_003

-- Source: FreeBoolean/OkunevTamanoRays.lean
section _Consolidated_004

/-!
# Reznichenko's ray spaces with Lindelöf finite powers

Let `M` be a set of reals meeting every fat closed set (`MeetsFat`), and let `S ⊇ M`. This file
transfers the Okunev–Tamano theorem (`IsolatedOutside.lindelofSpace_pi`) to the spaces Reznichenko
builds on `S`:

* `S` as a subspace of `IsolatedOutside M` (Reznichenko's `S[M]`: the points of `S \ M` are
  isolated) is a closed subspace, so its finite powers are Lindelöf
  (`IsolatedOutside.lindelofSpace_pi_subtype`);
* every continuous image of it has Lindelöf finite powers
  (`IsolatedOutside.lindelofSpace_pi_of_surjective`); in particular, for `T` disjoint from `M`,
  `LeftRays S T` and `RightRays S T` (Reznichenko's `S(M]` and `S[M)` for `T = S \ M`) are such
  images, a ray at a point outside `M` being the union of a Euclidean open ray and an isolated point
  (`lindelofSpace_pi_leftRays`, `lindelofSpace_pi_rightRays`).

Combined with `exists_okunevTamano_partition`, this gives the spaces of Reznichenko's Theorem 5
(`exists_reznichenko_rays`): disjoint `A`, `B` with `C = (A ∪ B)ᶜ` dense and uncountable, such that
for `L = A ∪ C` and `R = B ∪ C` all finite powers of `LeftRays L (L \ A)` and of
`RightRays R (R \ B)` are Lindelöf.

## References

* E. Reznichenko, *The product of Lindelöf groups and `ℝ`-factorizability*, arXiv:2303.06369
  (Section 3, Statement 1 and Proposition 1).
* O. Okunev and K. Tamano, *Lindelöf powers and products of function spaces*, Proc. Amer. Math. Soc.
  124 (1996), 2905–2916.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.FreeBoolean

namespace IsolatedOutside

variable {M S : Set ℝ}

/-- If `M` meets every fat closed set and `M ⊆ S`, every finite power of `S`, as a subspace of
`IsolatedOutside M`, is Lindelöf. -/
theorem lindelofSpace_pi_subtype (hM : MeetsFat M) (hS : M ⊆ S) (ι : Type*) [Finite ι] :
    LindelofSpace (ι → {x : IsolatedOutside M // toReal x ∈ S}) := by
  have := lindelofSpace_pi hM ι
  have hcl : IsClosedEmbedding (Subtype.val : {x : IsolatedOutside M // toReal x ∈ S} → _) :=
    (isClosed_of_subset hS).isClosedEmbedding_subtypeVal
  exact (IsClosedEmbedding.piMap fun _ : ι => hcl).LindelofSpace

/-- If `M` meets every fat closed set and `M ⊆ S`, every finite power of a continuous image of
`S`, as a subspace of `IsolatedOutside M`, is Lindelöf. -/
theorem lindelofSpace_pi_of_surjective (hM : MeetsFat M) (hS : M ⊆ S) {Z : Type*}
    [TopologicalSpace Z] {g : {x : IsolatedOutside M // toReal x ∈ S} → Z} (hg : Continuous g)
    (hsurj : Function.Surjective g) (ι : Type*) [Finite ι] : LindelofSpace (ι → Z) := by
  have := lindelofSpace_pi_subtype hM hS ι
  refine ⟨?_⟩
  have h := isLindelof_range (continuous_pi fun i => hg.comp (continuous_apply i) :
    Continuous fun (p : ι → {x : IsolatedOutside M // toReal x ∈ S}) i => g (p i))
  convert h
  refine (eq_univ_of_forall fun z => ?_).symm
  choose g' hg' using hsurj
  exact ⟨fun i => g' (z i), funext fun i => hg' (z i)⟩

/-- At a point of `S` outside `M`, every point near it in the subspace `S` of
`IsolatedOutside M` is equal to it. -/
theorem eventually_eq_of_notMem {x : {x : IsolatedOutside M // toReal x ∈ S}}
    (hx : toReal x.val ∉ M) : ∀ᶠ y in 𝓝 x, y = x := by
  have hopen : IsOpen (Subtype.val ⁻¹' {x.val} : Set {x : IsolatedOutside M // toReal x ∈ S}) :=
    (isOpen_singleton hx).preimage continuous_subtypeVal
  filter_upwards [hopen.mem_nhds (mem_preimage.2 rfl)] with y hy
  exact Subtype.ext hy

end IsolatedOutside

/-- A map into a ray space is continuous if its composition with the inclusion is continuous and
it is locally constant at the points mapped into `T`. -/
theorem continuous_toRaySpace {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {S T : Set α} {X : Type*} [TopologicalSpace X] {g : X → RaySpace S T}
    (hg : Continuous fun x => (g x).val)
    (hT : ∀ x, (g x).val ∈ T → ∀ᶠ y in 𝓝 x, (g y).val = (g x).val) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, RaySpace.nhds_eq]
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (hg.tendsto x),
    tendsto_iInf.2 fun t => tendsto_iInf.2 fun ht => tendsto_principal.2 ?_⟩
  rcases lt_trichotomy (g x).val t with hlt | heq | hgt
  · filter_upwards [hg.tendsto x (Iio_mem_nhds hlt)] with y hy
    exact iff_of_true (le_of_lt hy) hlt.le
  · filter_upwards [hT x (heq ▸ ht)] with y hy
    simp only [hy]
  · filter_upwards [hg.tendsto x (Ioi_mem_nhds hgt)] with y hy
    exact iff_of_false (not_le.2 hy) (not_le.2 hgt)

variable {M S T : Set ℝ}

/-- If `M` meets every fat closed set, `M ⊆ S` and `T` is disjoint from `M`, every finite power
of `LeftRays S T` is Lindelöf. -/
theorem lindelofSpace_pi_leftRays (hM : MeetsFat M) (hS : M ⊆ S) (hT : Disjoint T M)
    (ι : Type*) [Finite ι] : LindelofSpace (ι → LeftRays S T) := by
  let g : {x : IsolatedOutside M // IsolatedOutside.toReal x ∈ S} → LeftRays S T :=
    fun x => RaySpace.mk (IsolatedOutside.toReal x.val) x.property
  refine IsolatedOutside.lindelofSpace_pi_of_surjective hM hS (g := g) ?_ ?_ ι
  · refine continuous_toRaySpace ?_ fun x hx => ?_
    · exact IsolatedOutside.continuous_toReal.comp continuous_subtypeVal
    · filter_upwards [IsolatedOutside.eventually_eq_of_notMem (Set.disjoint_left.1 hT hx)]
        with y hy
      rw [hy]
  · intro y
    exact ⟨⟨IsolatedOutside.toReal.symm y.val, y.val_mem⟩, rfl⟩

/-- If `M` meets every fat closed set, `M ⊆ S` and `T` is disjoint from `M`, every finite power
of `RightRays S T` is Lindelöf. -/
theorem lindelofSpace_pi_rightRays (hM : MeetsFat M) (hS : M ⊆ S) (hT : Disjoint T M)
    (ι : Type*) [Finite ι] : LindelofSpace (ι → RightRays S T) := by
  let g : {x : IsolatedOutside M // IsolatedOutside.toReal x ∈ S} → RightRays S T :=
    fun x => RightRays.mk (IsolatedOutside.toReal x.val) x.property
  refine IsolatedOutside.lindelofSpace_pi_of_surjective hM hS (g := g) ?_ ?_ ι
  · refine continuous_toRaySpace ?_ fun x hx => ?_
    · exact continuous_toDual.comp
        (IsolatedOutside.continuous_toReal.comp continuous_subtypeVal)
    · filter_upwards [IsolatedOutside.eventually_eq_of_notMem (Set.disjoint_left.1 hT hx)]
        with y hy
      rw [hy]
  · intro y
    exact ⟨⟨IsolatedOutside.toReal.symm y.toReal, y.toReal_mem⟩, rfl⟩

/-- **The spaces of Reznichenko's Theorem 5.** There are disjoint sets `A` and `B` of reals whose
complement `C = (A ∪ B)ᶜ` is dense and uncountable, such that, for `L = A ∪ C` and `R = B ∪ C`,
every finite power of `LeftRays L (L \ A)` (Reznichenko's `L(A]`) and of `RightRays R (R \ B)`
(Reznichenko's `R[B)`) is Lindelöf. -/
theorem exists_reznichenko_rays :
    ∃ A B : Set ℝ, Disjoint A B ∧ Dense (A ∪ B)ᶜ ∧ ¬ ((A ∪ B)ᶜ).Countable ∧
      ∀ (ι : Type*) [Finite ι],
        LindelofSpace (ι → LeftRays (A ∪ (A ∪ B)ᶜ) ((A ∪ (A ∪ B)ᶜ) \ A)) ∧
        LindelofSpace (ι → RightRays (B ∪ (A ∪ B)ᶜ) ((B ∪ (A ∪ B)ᶜ) \ B)) := by
  obtain ⟨A, B, hAB, hA, hB, hdense, hunc⟩ := exists_okunevTamano_partition
  refine ⟨A, B, hAB, hdense, hunc, fun ι _ => ⟨?_, ?_⟩⟩
  · exact lindelofSpace_pi_leftRays hA subset_union_left disjoint_sdiff_left ι
  · exact lindelofSpace_pi_rightRays hB subset_union_left disjoint_sdiff_left ι

/-- In Reznichenko's setting, `L = A ∪ C` and `R = B ∪ C`, with `C = (A ∪ B)ᶜ`, meet exactly in
`C`. -/
theorem reznichenko_inter {A B : Set ℝ} (hAB : Disjoint A B) :
    (A ∪ (A ∪ B)ᶜ) ∩ (B ∪ (A ∪ B)ᶜ) = (A ∪ B)ᶜ := by
  ext x
  have h : x ∈ A → x ∉ B := fun hx => Set.disjoint_left.1 hAB hx
  simp only [mem_inter_iff, mem_union, mem_compl_iff, not_or]
  tauto

/-- In Reznichenko's setting, the points of `L = A ∪ C` outside `A` are those of `C = (A ∪ B)ᶜ`. -/
theorem reznichenko_sdiff_left (A B : Set ℝ) : (A ∪ (A ∪ B)ᶜ) \ A = (A ∪ B)ᶜ := by
  ext x
  simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or]
  tauto

/-- In Reznichenko's setting, the points of `R = B ∪ C` outside `B` are those of `C = (A ∪ B)ᶜ`. -/
theorem reznichenko_sdiff_right (A B : Set ℝ) : (B ∪ (A ∪ B)ᶜ) \ B = (A ∪ B)ᶜ := by
  ext x
  simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or]
  tauto

end TopologyByExample.FreeBoolean

end
end _Consolidated_004

-- Source: TbeOp4421.lean
section _Consolidated_005

/-!
# Quotients of `ℝ₃`-factorizable paratopological groups

Problem TBE-OP-4421 (Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*,
Open Problem 8.4.5 for `i = 3`) asks whether a regular T₁ paratopological group `H` which is the
image of an `ℝ₃`-factorizable paratopological group `G` under a continuous open surjective
homomorphism must itself be `ℝ₃`-factorizable. The answer is yes.

By a theorem of Xie, Lin and Tkachenko, `ℝ₃`-factorizability coincides with factorizability
through second-countable paratopological groups with no separation axiom. That weaker property
passes to quotients, by a theorem of Peng and Zhang. Both are proved in
`TopologyByExample.OpenProblems.Solutions.RFactorizable.Factorization`; the separation axiom on
`H` is not needed.

## Main results

* `proved`: the affirmative answer.

The question is answered in the literature: Tkachenko's 2019 report on the open problems of the
book (Questions Answers Gen. Topology 37, item 51) records the affirmative answer (for `i = 3`
already from a result of Xie, Lin and Tkachenko on Tychonoff groups, since regular
paratopological groups are Tychonoff), and Xie and Yan (arXiv:1905.09577) state both theorems
used here. Those two sources were read directly;
the papers of Xie, Lin and Tkachenko (2013) and of Peng and Zhang (2019) were not obtained.

The route formalized here differs from the one in Xie and Yan's paper, which goes through total
`ω`-narrowness and `ω`-quasi-uniform continuity: a factorization is pushed on to the `T₀`
quotient of the semiregularization, using Ravsky's theorem that the semiregularization of a
paratopological group is a regular paratopological group (proved directly here, without
consulting Ravsky's paper), and for quotients the second-countable group is divided by the image
of the kernel.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4421

/-- **TBE-OP-4421.** Every regular T₁ quotient paratopological group of an `ℝ₃`-factorizable
paratopological group is `ℝ₃`-factorizable. -/
theorem proved : QuotientRThreeFactorizableParatopologicalGroup := by
  intro G H _ _ _ _ q _ hG _ _ _ hq hqo hqs
  exact RFactorizable.IsRThreeFactorizableParatop.of_isQuotientMap hG q
    (hqo.isQuotientMap hq hqs)

end TopologyByExample.OpenProblems.Solutions.TbeOp4421

end
end _Consolidated_005

-- Source: TbeOp4575.lean
section _Consolidated_006

/-!
# Quotients of `ℝ₂`-factorizable paratopological groups

Problem TBE-OP-4575 (Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*,
Open Problem 8.4.5 for `i = 2`) asks whether a Hausdorff paratopological group `H` which is the
image of an `ℝ₂`-factorizable paratopological group `G` under a continuous open surjective
homomorphism must itself be `ℝ₂`-factorizable. The answer is yes.

By a theorem of Xie, Lin and Tkachenko, `ℝ₂`-factorizability coincides with factorizability
through second-countable paratopological groups with no separation axiom. That weaker property
passes to quotients, by a theorem of Peng and Zhang. Both are proved in
`TopologyByExample.OpenProblems.Solutions.RFactorizable.Factorization`; the separation axiom on
`H` is not needed.

## Main results

* `proved`: the affirmative answer.

The question is answered in the literature: Tkachenko's 2019 report on the open problems of the
book (Questions Answers Gen. Topology 37, item 51) records the affirmative answer, and Xie
and Yan (arXiv:1905.09577) state both theorems used here. Those two sources were read directly;
the papers of Xie, Lin and Tkachenko (2013) and of Peng and Zhang (2019) were not obtained.

The route formalized here differs from the one in Xie and Yan's paper, which goes through total
`ω`-narrowness and `ω`-quasi-uniform continuity: a factorization is pushed on to the `T₀`
quotient of the semiregularization, using Ravsky's theorem that the semiregularization of a
paratopological group is a regular paratopological group (proved directly here, without
consulting Ravsky's paper), and for quotients the second-countable group is divided by the image
of the kernel.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4575

/-- **TBE-OP-4575.** Every Hausdorff quotient paratopological group of an `ℝ₂`-factorizable
paratopological group is `ℝ₂`-factorizable. -/
theorem proved : QuotientRTwoFactorizableParatopologicalGroup := by
  intro G H _ _ _ _ q _ hG _ _ hq hqo hqs
  exact RFactorizable.IsRTwoFactorizableParatop.of_isQuotientMap hG q
    (hqo.isQuotientMap hq hqs)

end TopologyByExample.OpenProblems.Solutions.TbeOp4575

end
end _Consolidated_006

-- Source: TbeOp4667.lean
section _Consolidated_007

/-!
# Quotients of `ℝ₁`-factorizable paratopological groups

Problem TBE-OP-4667 (Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*,
Open Problem 8.4.5 for `i = 1`) asks whether a T₁ paratopological group `H` which is the
image of an `ℝ₁`-factorizable paratopological group `G` under a continuous open surjective
homomorphism must itself be `ℝ₁`-factorizable. The answer is yes.

By a theorem of Xie, Lin and Tkachenko, `ℝ₁`-factorizability coincides with factorizability
through second-countable paratopological groups with no separation axiom. That weaker property
passes to quotients, by a theorem of Peng and Zhang. Both are proved in
`TopologyByExample.OpenProblems.Solutions.RFactorizable.Factorization`; the separation axiom on
`H` is not needed.

## Main results

* `proved`: the affirmative answer.

The question is answered in the literature: Tkachenko's 2019 report on the open problems of the
book (Questions Answers Gen. Topology 37, item 51) records the affirmative answer, and Xie
and Yan (arXiv:1905.09577) state both theorems used here. Those two sources were read directly;
the papers of Xie, Lin and Tkachenko (2013) and of Peng and Zhang (2019) were not obtained.

The route formalized here differs from the one in Xie and Yan's paper, which goes through total
`ω`-narrowness and `ω`-quasi-uniform continuity: a factorization is pushed on to the `T₀`
quotient of the semiregularization, using Ravsky's theorem that the semiregularization of a
paratopological group is a regular paratopological group (proved directly here, without
consulting Ravsky's paper), and for quotients the second-countable group is divided by the image
of the kernel.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4667

/-- **TBE-OP-4667.** Every T₁ quotient paratopological group of an `ℝ₁`-factorizable
paratopological group is `ℝ₁`-factorizable. -/
theorem proved : QuotientROneFactorizableParatopologicalGroup := by
  intro G H _ _ _ _ q _ hG _ _ hq hqo hqs
  exact RFactorizable.IsROneFactorizableParatop.of_isQuotientMap hG q
    (hqo.isQuotientMap hq hqs)

end TopologyByExample.OpenProblems.Solutions.TbeOp4667

end
end _Consolidated_007

-- Source: TbeOp1142.lean
section _Consolidated_008

/-!
# A second-countable group without a second-countable zero-dimensional refinement

Problem TBE-OP-1142 (A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related
Structures*, 2008, Open Problem 7.6.1) asks whether every second-countable Hausdorff topological
group admits a finer second-countable zero-dimensional Hausdorff group topology. It does not.
Let `G` be the isometry group of `L¹(ℝ²)` with the topology of pointwise convergence, a
second-countable Hausdorff topological group. For real `t` let `r t` be the isometry induced by
reflecting the half-plane `{x < t}` in the horizontal axis. Measure-preserving changes of the
horizontal coordinate conjugate any strictly increasing convergent sequence of cutoffs, with its
limit, to any other, and translations conjugate `r t` to `r (t + s)`. In any second-countable
group topology on `G` some point is a left limit of the curve `r`; conjugation makes `r` left
continuous everywhere, a Baire argument gives a point of continuity, and translation makes `r`
continuous. Its range is then connected and contains two distinct points, so the topology is not
zero-dimensional. The same answer also follows from the theorem of C. Rosendal and S. Solecki,
as recorded in M. Megrelishvili's chapter of *Open Problems in Topology II* (2007), that every
homomorphism from the group of orientation-preserving homeomorphisms of `[0, 1]` into a separable
group is continuous: a finer separable group topology on that path-connected Polish group must
coincide with its own topology. The argument formalized here is different. Not claimed as new.

The proof was written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by Claude
agents and by Lean.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1142

private theorem continuous_curve (t : TopologicalSpace (L ≃ᵢ L)) [IsTopologicalGroup (L ≃ᵢ L)]
    [SecondCountableTopology (L ≃ᵢ L)] : Continuous curve := by
  have hc (g : L ≃ᵢ L) : Continuous fun z : L ≃ᵢ L ↦ g⁻¹ * z * g :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hl (b : ℝ) : Tendsto curve (𝓝[<] b) (𝓝 (curve b)) := by
    apply tendsto_left_of_transport
    intro a b u v hu ha hv hb h
    obtain ⟨g, he, hn⟩ := curve_transport hu ha hv hb
    simpa only [Function.comp_def, he, hn] using (hc g).continuousAt.tendsto.comp h
  obtain ⟨a, ha⟩ := exists_continuousAt_of_left curve hl
  rw [continuous_iff_continuousAt]
  intro b
  let d := b - a
  obtain ⟨g, hg⟩ := curve_translate d
  have hab : b - d = a := by dsimp only [d]; ring
  have hshift : Tendsto (fun y : ℝ ↦ y - d) (𝓝 b) (𝓝 a) := by
    rw [← hab]
    exact (continuous_id.sub continuous_const).tendsto b
  have h := (hc g).continuousAt.tendsto.comp (ha.tendsto.comp hshift)
  have he (y : ℝ) : g⁻¹ * curve (y - d) * g = curve y := by
    simpa only [sub_add_cancel] using (hg (y - d)).symm
  rw [← hab] at h
  simpa only [ContinuousAt, Function.comp_def, he] using h

/-- The full isometry group of the integrable functions on the plane is a counterexample to
the proposed refinement. -/
theorem disproved :
    ¬ ArhangelskiiTkachenkoGroups2.SecondCountableGroupFinerZeroDimGroupTopology := by
  intro h
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨t, ht, hsep, hcount⟩ := exists_isometry_group_topology L
  obtain ⟨t', _, hg, hHaus, hsc, hzero⟩ := @h (L ≃ᵢ L) _ t ht hsep hcount
  let _ := t'
  exact curve_zero_ne_one ((isPreconnected_range (continuous_curve t')).subsingleton
    (mem_range_self 0) (mem_range_self 1))

end TopologyByExample.OpenProblems.Solutions.TbeOp1142

end
end _Consolidated_008

-- Source: TbeOp1957.lean
section _Consolidated_009

/-!
# A compact space over a Hausdorff second-countable orbit space

Problem TBE-OP-1957 (A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related
Structures*, 2008, Open Problem 10.3.2) asks whether a compact Hausdorff space `X` with a
continuous action of a second-countable group `G` has a countable base when the orbit space
`X/G` is second-countable. The catalogue statement, and the theorem `proved` here, assume in
addition that `X/G` is Hausdorff (for compact `X`, equivalently metrizable); under that
hypothesis the answer is yes. The book's standing convention makes spaces only `T₁`, so the
case of a `T₁` but non-Hausdorff orbit space is not addressed here; the final step of the
proof, embedding `X` in `X/G` times a countable cube, uses that `X/G` is Hausdorff.

The orbit map is open and the orbits are closed. A Baire category argument on each compact
orbit shows that closures of small translates `V • x` are neighbourhoods in the orbit. A
countable family of continuous functions, closed under translation by a countable dense subset
of `G`, is chosen to detect, over every basic open set, pairs in a common fibre that lie far
apart in the sense of small translates; together with the orbit map it separates points.
No published source recording this answer was found; not claimed as new.

The proof was written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by Claude
agents and by Lean.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology TopologicalSpace
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1957

private theorem action_space {G X Q : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Q] [T2Space Q]
    [SecondCountableTopology Q] (q : X → Q) (hq : IsQuotientMap q)
    (ho : ∀ x y : X, q x = q y ↔ ∃ g : G, g • x = y) : SecondCountableTopology X := by
  classical
  have hopen : IsOpenMap q := by
    intro U hU
    apply hq.isOpen_preimage.mp
    have he : q ⁻¹' (q '' U) = ⋃ g : G, (fun z => g • z) '' U := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨g, hg⟩ := (ho y x).mp he
        exact mem_iUnion.mpr ⟨g, y, hy, hg⟩
      · intro hx
        obtain ⟨g, y, hy, hg⟩ := mem_iUnion.mp hx
        exact ⟨y, hy, (ho y x).mpr ⟨g, hg⟩⟩
    rw [he]
    exact isOpen_iUnion fun g => (Homeomorph.smul g : X ≃ₜ X).isOpenMap U hU
  have horbit (x : X) : IsClosed (MulAction.orbit G x) := by
    have he : MulAction.orbit G x = q ⁻¹' {q x} := by
      ext a
      exact (ho x a).symm.trans eq_comm
    rw [he]
    exact isClosed_singleton.preimage hq.continuous
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  let R (n : ℕ) := moveRelation (V n) X
  obtain ⟨Y, tY, _, _, f, hf, hact, htest⟩ :=
    countable_factor (G := G) q hopen R (fun _ => isClosed_closure)
  let e (x : X) := (q x, f x)
  have he : Continuous e := hq.continuous.prodMk hf
  apply (he.isClosedEmbedding ?_).isEmbedding.secondCountableTopology
  intro x y hxy
  have hqxy := congrArg Prod.fst hxy
  have hfxy := congrArg Prod.snd hxy
  by_contra hne
  obtain ⟨N, hn, hN⟩ := separate_pair (G := G) hne
  obtain ⟨n, _, hVn⟩ := hV.toHasBasis.mem_iff.mp hn
  obtain ⟨W, hw, hwin⟩ := factor_window hf hact x (horbit x) (hV.mem n)
  obtain ⟨a, b, ha, hb, haw, hbw, hsep⟩ := htest n x y hqxy hfxy (hN _ hVn) W hw
  obtain ⟨u, hu, hua⟩ := hwin a ((ho x a).mp ha.symm) haw
  obtain ⟨v, hv, hvb⟩ := hwin b ((ho x b).mp hb.symm) hbw
  exact hsep u v hua hvb (pair_in_relation _ x hu hv)

/-- A compact Hausdorff space with a continuous action of a second-countable Hausdorff
group and second-countable Hausdorff orbit space is second-countable. -/
theorem proved : SecondCountableGroupActionCompactSecondCountableOrbitSpace := by
  intro G X Q _ _ _ _ act q hG _ _ _ _ ha hq ho _ _
  let : MulAction G X := { smul := act, one_smul := ha.2.1, mul_smul := ha.2.2 }
  have : ContinuousSMul G X := ⟨ha.1⟩
  exact action_space (G := G) q hq ho

end TopologyByExample.OpenProblems.Solutions.TbeOp1957

end
end _Consolidated_009

-- Source: FreeBoolean/RetractRays.lean
section _Consolidated_010

/-!
# Ray spaces are retracts of their free Boolean groups

Let `S` be a nonempty subset of a densely ordered, second countable linearly ordered space `α`
without endpoints, such that the complement of `S` is dense, and let `T` be any set. The ray space
`RaySpace S T` (the subspace `S` with the left rays `{y ∈ S | y ≤ t}`, `t ∈ T`, made open) is a
retract of its free Boolean topological group (`FreeBoolean.RaySpace.exists_retraction`): a
countable dense subset of the complement of `S` provides a cut system
(`FreeBoolean.RaySpace.isCutSystem`), to which `RetractCut.lean` applies. This covers
Reznichenko's spaces `X(A]` (`FreeBoolean.exists_retraction_leftRays`) and `X[A)`
(`FreeBoolean.exists_retraction_rightRays`, over the order dual of `ℝ`) whenever `X` has dense
complement in `ℝ`.

Combined with Reznichenko's obstruction (`ObstructionRays.lean`), this gives non-`ℝ`-factorizable
products `B(LeftRays S₁ T₁) × B(RightRays S₂ T₂)`
(`FreeBoolean.not_isRFactorizableGroup_freeBoolean_rays`).

## References

* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129, Theorem 7 (version 2).
* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369
  (Theorem 1, Statement 2, proof of Theorem 5).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Function Topology TopologicalSpace
open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.FreeBoolean

universe u

variable {α : Type u} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [NoMinOrder α] [NoMaxOrder α]

namespace RaySpace

/-- A dense sequence of points outside `S` gives a cut system on `RaySpace S T`, the left rays
being made open at the points of `T`. -/
theorem isCutSystem {S T : Set α} {d : ℕ → α} (hd : ∀ i, d i ∉ S) (hdense : Dense (range d)) :
    IsCutSystem (RaySpace.val : RaySpace S T → α) d {x | x.val ∈ T} where
  injective := val_injective
  ne i y h := hd i (h ▸ y.val_mem)
  isOpen_lt _ := isOpen_lt continuous_val continuous_const
  isOpen_gt _ := isOpen_lt continuous_const continuous_val
  sep y z h := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hdense.exists_between h
    exact ⟨i, hi.1, hi.2⟩
  isOpen_le _ hx := isOpen_setOf_val_le hx
  nhds x U hU := by
    obtain ⟨V, hV, hVU⟩ := exists_mem_nhds_subset hU
    obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
    obtain ⟨_, ⟨i, rfl⟩, hai, hix⟩ := hdense.exists_between hax
    obtain ⟨_, ⟨j, rfl⟩, hxj, hjb⟩ := hdense.exists_between hxb
    refine ⟨max i j + 1, fun y hy hT => hVU y (hab ⟨?_, ?_⟩) hT⟩
    · have h := hy i (by omega)
      refine hai.trans (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' => hd i (h' ▸ y.val_mem))
      exact lt_asymm hix (h.1 h')
    · exact ((hy j (by omega)).2 hxj).trans hjb

omit [LinearOrder α] [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] in
/-- The complement of `S`, if dense, contains a dense sequence. -/
theorem exists_dense_seq_compl [SecondCountableTopology α] [Nonempty α] {S : Set α}
    (hS : Dense Sᶜ) : ∃ d : ℕ → α, (∀ i, d i ∉ S) ∧ Dense (range d) := by
  obtain ⟨t, htS, htc, htd⟩ := hS.exists_countable_dense_subset
  obtain ⟨d, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨d, fun i => htS ⟨i, rfl⟩, htd⟩

variable [SecondCountableTopology α]

/-- **A ray space over a set with dense complement is a retract of its free Boolean topological
group.** -/
theorem exists_retraction {S T : Set α} (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (RaySpace S T) → RaySpace S T, Continuous r ∧ LeftInverse r ι := by
  have : Nonempty α := ⟨hne.some⟩
  have : Nonempty (RaySpace S T) := ⟨mk _ hne.some_mem⟩
  obtain ⟨d, hd, hdense⟩ := exists_dense_seq_compl hS
  exact exists_retraction_of_isCutSystem (isCutSystem (T := T) hd hdense)

/-- A ray space over a set with dense complement is a retract of its free Boolean group with the
linear topology. -/
theorem exists_retraction_linTopology {S T : Set α} (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (RaySpace S T) → RaySpace S T,
      Continuous[linTopology (RaySpace S T), _] r ∧ LeftInverse r ι := by
  have : Nonempty α := ⟨hne.some⟩
  have : Nonempty (RaySpace S T) := ⟨mk _ hne.some_mem⟩
  obtain ⟨d, hd, hdense⟩ := exists_dense_seq_compl hS
  exact exists_retraction_linTopology_of_isCutSystem (isCutSystem (T := T) hd hdense)

end RaySpace

/-! ### Left and right rays over the reals -/

section Reals

variable {S T S₁ T₁ S₂ T₂ : Set ℝ}

/-- **Reznichenko's `X(A]` is a retract of its free Boolean topological group** when `X` has
dense complement. -/
theorem exists_retraction_leftRays (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (LeftRays S T) → LeftRays S T, Continuous r ∧ LeftInverse r ι :=
  RaySpace.exists_retraction hne hS

/-- **Reznichenko's `X[A)` is a retract of its free Boolean topological group** when `X` has
dense complement. -/
theorem exists_retraction_rightRays (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (RightRays S T) → RightRays S T, Continuous r ∧ LeftInverse r ι :=
  RaySpace.exists_retraction (α := ℝᵒᵈ) hne hS

/-- `X(A]` is a continuous image of its free Boolean topological group. -/
theorem exists_continuous_surjective_leftRays (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (LeftRays S T) → LeftRays S T, Continuous r ∧ Surjective r :=
  let ⟨r, hr, hl⟩ := exists_retraction_leftRays (T := T) hne hS
  ⟨r, hr, hl.surjective⟩

/-- `X[A)` is a continuous image of its free Boolean topological group. -/
theorem exists_continuous_surjective_rightRays (hne : S.Nonempty) (hS : Dense Sᶜ) :
    ∃ r : FreeBoolean (RightRays S T) → RightRays S T, Continuous r ∧ Surjective r :=
  let ⟨r, hr, hl⟩ := exists_retraction_rightRays (T := T) hne hS
  ⟨r, hr, hl.surjective⟩

/-- **Reznichenko's non-`ℝ`-factorizable product of free Boolean groups.** If `S₁` and `S₂` have
dense complements, their intersection is uncountable, and each of its points lies in `T₁` and in
`T₂`, then `B(LeftRays S₁ T₁) × B(RightRays S₂ T₂)` is not `ℝ`-factorizable. -/
theorem not_isRFactorizableGroup_freeBoolean_rays (hS₁ : Dense S₁ᶜ) (hS₂ : Dense S₂ᶜ)
    (hS : ¬ (S₁ ∩ S₂).Countable) (hT : ∀ c ∈ S₁ ∩ S₂, c ∈ T₁ ∧ c ∈ T₂) :
    ¬ IsRFactorizableGroup (FreeBoolean (LeftRays S₁ T₁) × FreeBoolean (RightRays S₂ T₂)) := by
  have hne : (S₁ ∩ S₂).Nonempty := ne_empty_iff_nonempty.1 fun h => hS (h ▸ countable_empty)
  obtain ⟨r₁, hr₁, hs₁⟩ :=
    exists_continuous_surjective_leftRays (T := T₁) (hne.mono inter_subset_left) hS₁
  obtain ⟨r₂, hr₂, hs₂⟩ :=
    exists_continuous_surjective_rightRays (T := T₂) (hne.mono inter_subset_right) hS₂
  exact not_isRFactorizableGroup_prod_of_rays hr₁ hr₂ hs₁ hs₂ hS hT

/-- The paratopological version: under the same hypotheses,
`B(LeftRays S₁ T₁) × B(RightRays S₂ T₂)` is not `ℝ₃`-factorizable as a paratopological group. -/
theorem not_isRThreeFactorizableParatop_freeBoolean_rays (hS₁ : Dense S₁ᶜ) (hS₂ : Dense S₂ᶜ)
    (hS : ¬ (S₁ ∩ S₂).Countable) (hT : ∀ c ∈ S₁ ∩ S₂, c ∈ T₁ ∧ c ∈ T₂) :
    ¬ IsRThreeFactorizableParatop
      (FreeBoolean (LeftRays S₁ T₁) × FreeBoolean (RightRays S₂ T₂)) := by
  have hne : (S₁ ∩ S₂).Nonempty := ne_empty_iff_nonempty.1 fun h => hS (h ▸ countable_empty)
  obtain ⟨r₁, hr₁, hs₁⟩ :=
    exists_continuous_surjective_leftRays (T := T₁) (hne.mono inter_subset_left) hS₁
  obtain ⟨r₂, hr₂, hs₂⟩ :=
    exists_continuous_surjective_rightRays (T := T₂) (hne.mono inter_subset_right) hS₂
  exact not_isRThreeFactorizableParatop_prod_of_rays hr₁ hr₂ hs₁ hs₂ hS hT

end Reals

end TopologyByExample.FreeBoolean

end
end _Consolidated_010

-- Source: TbeOp3236.lean
section _Consolidated_011

/-!
# Compact `G_δ` subsets of Hausdorff paratopological groups are dyadic

Problem TBE-OP-3236 (A. V. Arhangel'skii and M. G. Tkachenko, *Topological Groups and Related
Structures*, 2008, Open Problem 10.3.4, dyadic part, Hausdorff case) asks whether every compact
`G_δ` subset of a Hausdorff paratopological group is a dyadic compactum. The answer is yes.

Let `K` be a nonempty compact `G_δ` subset of a Hausdorff group `G` with jointly continuous
multiplication. The elements `h` with `K * h ⊆ K` form a compact subgroup `H` on which inversion
is continuous (`exists_compact_stabilizer`), acting freely on `K` by right translations. Writing
`K` as a countable intersection of open sets and shrinking neighbourhoods of `H` gives a countable
family of open sets separating the orbits, so the orbit space `K / H` is metrizable
(`stabilizer_orbit_metrizable`). For each continuous real function `f` on `H`, the closed normal
subgroup of `H` on which `f` is two-sided invariant gives a metrizable orbit space of `K`
(`factor_metrizable`); these orbit maps separate the points of `K`, and for every set of them
the saturation of an open set is open (`orbitCoordinates_open`). A compact space with such a
system of compact metric coordinates is a continuous image of a Cantor cube
(`dyadic_of_open_coordinates`), by a Zorn's lemma argument that adds one coordinate at a time
using continuous selections on zero-dimensional compacta.

The paratopological group need not be regular, and continuity of inversion is used only on the
compact subgroup `H`, where it is proved. Only the dyadic part of Problem 10.3.4 is settled here;
whether such sets are Dugundji is not addressed.

The argument and the proof were written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and
checked by Claude agents and by Lean. No published source recording this answer was found; the
spectral method resembles the classical proofs for topological groups (Ivanovskii, Kuz'minov,
Haydon, Choban, Uspenskij). Not claimed as new; not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3236

/-- A nonempty compact Gδ in a Hausdorff group with jointly continuous multiplication
is a continuous image of a Cantor cube. -/
theorem proved :
    ArhangelskiiTkachenkoGroups2.CompactGDeltaInHausdorffParatopologicalGroupDyadic := by
  intro G _ _ K hG hT hK hn hg
  let _ : ContinuousMul G := ⟨hG⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨H, hc, ht, hH⟩ := exists_compact_stabilizer K hK hn hG
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let _ := stabilizer_orbit_metrizable hK hg H hc hH
  have hinv := fun h => (hH h).mp
  let M (f : C(H, ℝ)) := OrbitSpace K (testSubgroup H f)
  have hm (f : C(H, ℝ)) : MetrizableSpace (M f) :=
    factor_metrizable hK H hc hinv (gaugeKernel f) (kernelGauge f)
      (continuous_kernelGauge f) (kernelGauge_nonneg f) (kernelGauge_eq_zero f)
  let _ (f : C(H, ℝ)) : MetricSpace (M f) := metrizableSpaceMetric (M f)
  let q (f : C(H, ℝ)) : K → M f := orbitMap (testSubgroup H f)
  apply dyadic_of_open_coordinates M q
  · intro f
    exact (orbitMap_openQuotient _ (testSubgroup_invariant H hinv f)).continuous
  · exact orbitCoordinates_separate H
  · exact orbitCoordinates_open _ (testSubgroup_invariant H hinv)

end TopologyByExample.OpenProblems.Solutions.TbeOp3236

end
end _Consolidated_011

-- Source: FreeBoolean/RetractCantor.lean
section _Consolidated_012

/-!
# The Cantor set with rays made open is a retract of its free Boolean group

`CantorLeft` (the Cantor set with its left rays made open) and `CantorRight` (with its right rays
made open) are retracts of their free Boolean topological groups
(`FreeBoolean.exists_retraction_cantorLeft`, `FreeBoolean.exists_retraction_cantorRight`). With
Reznichenko's obstruction this shows that the separable group
`B(CantorLeft) × B(CantorRight)` is not `ℝ`-factorizable
(`FreeBoolean.not_isRFactorizableGroup_freeBoolean_cantor`).

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369.
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129, Theorem 7 (version 2).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Function
open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.FreeBoolean

theorem cantorSet_nonempty : cantorSet.Nonempty := ⟨0, zero_mem_cantorSet⟩

/-- `CantorLeft` is a retract of its free Boolean topological group. -/
theorem exists_retraction_cantorLeft :
    ∃ r : FreeBoolean CantorLeft → CantorLeft, Continuous r ∧ LeftInverse r ι :=
  exists_retraction_leftRays cantorSet_nonempty dense_compl_cantorSet

/-- `CantorRight` is a retract of its free Boolean topological group. -/
theorem exists_retraction_cantorRight :
    ∃ r : FreeBoolean CantorRight → CantorRight, Continuous r ∧ LeftInverse r ι :=
  exists_retraction_rightRays cantorSet_nonempty dense_compl_cantorSet

/-- **Reznichenko's separable non-`ℝ`-factorizable group**: `B(CantorLeft) × B(CantorRight)` is
not `ℝ`-factorizable. -/
theorem not_isRFactorizableGroup_freeBoolean_cantor :
    ¬ IsRFactorizableGroup (FreeBoolean CantorLeft × FreeBoolean CantorRight) :=
  not_isRFactorizableGroup_freeBoolean_rays dense_compl_cantorSet dense_compl_cantorSet
    (by rw [inter_self]; exact not_countable_cantorSet) fun _ hc => ⟨hc.1, hc.2⟩

/-- As a paratopological group, `B(CantorLeft) × B(CantorRight)` is not `ℝ₃`-factorizable. -/
theorem not_isRThreeFactorizableParatop_freeBoolean_cantor :
    ¬ IsRThreeFactorizableParatop (FreeBoolean CantorLeft × FreeBoolean CantorRight) :=
  not_isRThreeFactorizableParatop_freeBoolean_rays dense_compl_cantorSet dense_compl_cantorSet
    (by rw [inter_self]; exact not_countable_cantorSet) fun _ hc => ⟨hc.1, hc.2⟩

end TopologyByExample.FreeBoolean

end
end _Consolidated_012

-- Source: FreeBoolean/ReznichenkoExample.lean
section _Consolidated_013

/-!
# Reznichenko's Lindelöf groups whose product is not `ℝ`-factorizable

We formalize E. Reznichenko's example (Theorem 5(2) of the paper cited below): two separable
Lindelöf Hausdorff topological groups `G₂` and `H₂` whose product `G₂ × H₂` is not
`ℝ`-factorizable (`exists_reznichenko_groups`). By Tkachenko's theorem, Lindelöf groups are
`ℝ`-factorizable, so `G₂` and `H₂` are `ℝ`-factorizable. The product is not `ℝ₃`-factorizable
either, as a paratopological group.

The construction: by a theorem of Okunev and Tamano there are disjoint sets `A`, `B` of reals such
that every finite power of the real line with the points outside `A` (respectively `B`) made
isolated is Lindelöf, and the complement `C` of `A ∪ B` is dense and uncountable. Put `L = A ∪ C`
and `R = B ∪ C`; let `L(A]` be `L` with the left rays `(-∞, c] ∩ L`, `c ∈ C`, made open, and `R[B)`
be `R` with the right rays `[c, ∞) ∩ R`, `c ∈ C`, made open. Then `G₂ = B(L(A])` and
`H₂ = B(R[B))` are the free Boolean topological groups over these spaces. Their finite powers are
Lindelöf, so the groups are Lindelöf; each space is a retract of its free Boolean group
(Gartside, Reznichenko and Sipacheva); and the function `(x, y) ↦ [y < x]` on `L(A] × R[B)` is
continuous but does not factor separately through spaces with a countable network, because `C` is
uncountable. This rules out `ℝ`-factorizability of the product.

## Main results

* `isRThreeFactorizableParatop_of_isRFactorizableGroup`: an `ℝ`-factorizable topological group is
  `ℝ₃`-factorizable as a paratopological group.
* `exists_reznichenko_groups`: the example.

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023), Theorem 5, Propositions 1–4, Corollaries 1–3.
* O. Okunev, K. Tamano, *Lindelöf powers and products of function spaces*, Proc. Amer. Math. Soc.
  124 (1996), 2905–2916.
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129.
* M. G. Tkachenko, *Subgroups, quotient groups and products of R-factorizable groups*, Topology
  Proc. 16 (1991), 201–231 (Lindelöf groups are `ℝ`-factorizable); A. Arhangel'skii,
  M. Tkachenko, *Topological Groups and Related Structures*, 2008, Theorem 8.1.6.

Reznichenko's paper was read in full, as were the relevant parts of the papers of Okunev and
Tamano (pp. 2905–2910) and of Gartside, Reznichenko and Sipacheva (Theorem 7, version 2). The
formal proof departs from the published route in four places, each explained in the file
concerned: the retractions are found by a binary search (`RetractCut.lean`); the half graph is
handled by a direct counting argument instead of an embedding into the Sorgenfrey line
(`Obstruction.lean`); the Lindelöf property of the finite powers is proved by an open-cover and
Cantor-scheme argument instead of the theorems of Baturov and Przymusiński used by Okunev and
Tamano, and only finite powers are treated (`OkunevTamano.lean`); and Tkachenko's theorem is proved
through a countable group filter basis instead of Guran's embedding (`LindelofFactorizable.lean`),
whose textbook proof was not read.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologicalSpace
open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.FreeBoolean

/-- An `ℝ`-factorizable topological group is `ℝ₃`-factorizable as a paratopological group: a
second-countable Hausdorff topological group is a regular `T₁` paratopological group. -/
theorem isRThreeFactorizableParatop_of_isRFactorizableGroup {G : Type} [Group G]
    [TopologicalSpace G] (h : IsRFactorizableGroup G) : IsRThreeFactorizableParatop G := by
  intro f hf
  obtain ⟨H, _, _, π, g, hH, hT2, hsc, hπ, hs, hg, hfg⟩ := h f hf
  exact ⟨H, _, _, π, g, continuous_mul, inferInstance, inferInstance, hsc, hπ, hs, hg, hfg⟩

/-- **Reznichenko's example** (Theorem 5(2) of arXiv:2303.06369). There are separable Lindelöf
Hausdorff topological groups `G` and `H`, both `ℝ`-factorizable, such that `G × H` is neither
`ℝ`-factorizable nor, as a paratopological group, `ℝ₃`-factorizable. -/
theorem exists_reznichenko_groups :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : TopologicalSpace G)
      (_ : TopologicalSpace H),
      IsTopologicalGroup G ∧ T2Space G ∧ SeparableSpace G ∧ LindelofSpace G ∧
        IsRFactorizableGroup G ∧
      IsTopologicalGroup H ∧ T2Space H ∧ SeparableSpace H ∧ LindelofSpace H ∧
        IsRFactorizableGroup H ∧
      ¬ IsRFactorizableGroup (G × H) ∧ ¬ IsRThreeFactorizableParatop (G × H) := by
  obtain ⟨A, B, hAB, hA, hB, -, hunc⟩ := exists_okunevTamano_partition
  -- `L = A ∪ C` misses `B`, and `R = B ∪ C` misses `A`
  have hL : Dense (A ∪ (A ∪ B)ᶜ)ᶜ := hB.dense.mono fun x hx hxL => by
    rcases hxL with h | h
    · exact Set.disjoint_left.1 hAB h hx
    · exact h (Or.inr hx)
  have hR : Dense (B ∪ (A ∪ B)ᶜ)ᶜ := hA.dense.mono fun x hx hxR => by
    rcases hxR with h | h
    · exact Set.disjoint_left.1 hAB hx h
    · exact h (Or.inl hx)
  let X := LeftRays (A ∪ (A ∪ B)ᶜ) ((A ∪ (A ∪ B)ᶜ) \ A)
  let Y := RightRays (B ∪ (A ∪ B)ᶜ) ((B ∪ (A ∪ B)ᶜ) \ B)
  have : ZeroDimensionalSpace X := RaySpace.zeroDimensionalSpace hL
  have : ZeroDimensionalSpace Y := RaySpace.zeroDimensionalSpace (α := ℝᵒᵈ) hR
  have hXL : LindelofSpace (FreeBoolean X) := FreeBoolean.lindelofSpace fun n =>
    lindelofSpace_pi_leftRays hA subset_union_left disjoint_sdiff_left (Fin n)
  have hYL : LindelofSpace (FreeBoolean Y) := FreeBoolean.lindelofSpace fun n =>
    lindelofSpace_pi_rightRays hB subset_union_left disjoint_sdiff_left (Fin n)
  have hS : ¬ ((A ∪ (A ∪ B)ᶜ) ∩ (B ∪ (A ∪ B)ᶜ)).Countable := by
    rw [reznichenko_inter hAB]; exact hunc
  have hT : ∀ c ∈ (A ∪ (A ∪ B)ᶜ) ∩ (B ∪ (A ∪ B)ᶜ),
      c ∈ (A ∪ (A ∪ B)ᶜ) \ A ∧ c ∈ (B ∪ (A ∪ B)ᶜ) \ B := by
    intro c hc
    rw [reznichenko_sdiff_left, reznichenko_sdiff_right]
    rw [reznichenko_inter hAB] at hc
    exact ⟨hc, hc⟩
  exact ⟨FreeBoolean X, FreeBoolean Y, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hXL, isRFactorizableGroup_of_lindelofSpace,
    inferInstance, inferInstance, inferInstance, hYL, isRFactorizableGroup_of_lindelofSpace,
    not_isRFactorizableGroup_freeBoolean_rays hL hR hS hT,
    not_isRThreeFactorizableParatop_freeBoolean_rays hL hR hS hT⟩

end TopologyByExample.FreeBoolean

end
end _Consolidated_013

-- Source: Equalizer.lean
section _Consolidated_014

/-!
# TBE-OP-0662. Countable compactness is invariant under M-equivalence

This proves the M-equivalence conclusion of ZhouXiang Huang,
*Countable compactness is A-invariant*, arXiv:2610.12131v1, Theorem 1.2.
We use Huang's finite equalizer argument (Theorem 3.8) in scalar form.
Banach–Steinhaus provides uniform bounds on the lengths of the two
families of linear combinations. We only compactify the target space.

This file was written by Codex (OpenAI GPT-6) under the direction of Evgenii Pavlov.
The free group application was adapted by Codex (OpenAI's AI model) working under
the direction of David R. MacIver.
-/

noncomputable section

open Set Filter Function Topology Multiplicative
open scoped BoundedContinuousFunction
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.Equalizer

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The Markov universal property -/

private abbrev G (X : Type) := FreeTopGroup X

private abbrev gen (x : X) : G X := FreeTopGroup.ι x

private theorem scalar (f : X → ℝ) (hf : Continuous f) :
    ∃ φ : G X →* Multiplicative ℝ, Continuous φ ∧ ∀ x, (φ (gen x)).toAdd = f x := by
  refine ⟨FreeTopGroup.lift (ofAdd ∘ f), FreeTopGroup.continuous_lift
    (continuous_ofAdd.comp hf), fun x ↦ ?_⟩
  rw [gen, FreeTopGroup.lift_ι]
  rfl

private theorem markov [T35Space X] : IsMarkovFreeTopGroup X (G X) gen := by
  obtain ⟨hg, ht, hi, hl⟩ := FreeTopGroup.markov.{0, 0} (X := X)
  exact ⟨hg, ht, hi.isEmbedding, fun H _ _ hH _ ↦ @hl H _ _ hH⟩

/-! ### Pullback of scalar homomorphisms

Each generator maps to a finite word. For real-valued homomorphisms, the word
acts by its integer exponent sums. The two pullbacks compose to the identity. -/

private def dot (a : X →₀ ℤ) (f : X → ℝ) : ℝ :=
  ∑ x ∈ a.support, (a x : ℝ) * f x

private def abel : FreeTopGroup X →* Multiplicative (X →₀ ℤ) :=
  FreeTopGroup.lift fun x ↦ ofAdd (Finsupp.single x 1)

omit [TopologicalSpace X] in
private theorem eval (φ : G X →* Multiplicative ℝ) (g : FreeTopGroup X) :
    (φ g).toAdd =
      dot (abel g).toAdd (fun x ↦ (φ (gen x)).toAdd) := by
  let f := fun x ↦ (φ (gen x)).toAdd
  let L : (X →₀ ℤ) →+ ℝ := Finsupp.liftAddHom fun x ↦ zmultiplesHom ℝ (f x)
  have he : φ = L.toMultiplicative.comp abel := by
    apply FreeTopGroup.hom_ext
    intro x
    change φ (gen x) = L.toMultiplicative (abel (FreeTopGroup.ι x))
    simp only [abel, FreeTopGroup.lift_ι, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
        Finsupp.liftAddHom_apply, zmultiplesHom_apply, zero_smul, Finsupp.sum_single_index,
        one_smul, ofAdd_toAdd, L, f]
  rw [DFunLike.congr_fun he g]
  change L (abel g).toAdd = _
  simp only [Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply, zsmul_eq_mul, dot, L, f]

private def act (a : X → Y →₀ ℤ) (f : Y → ℝ) (x : X) := dot (a x) f

private def Good (a : X → Y →₀ ℤ) : Prop :=
  ∀ f : Y → ℝ, Continuous f → Continuous (act a f)

private def rep (φ : G X →* G Y) (x : X) : Y →₀ ℤ :=
  (abel (φ (gen x))).toAdd

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem rep_apply (φ : G X →* G Y) (F : G Y →* Multiplicative ℝ) (x : X) :
    act (rep φ) (fun y ↦ (F (gen y)).toAdd) x = (F (φ (gen x))).toAdd := by
  exact (eval F (φ (gen x))).symm

private theorem rep_good (φ : G X →* G Y) (hc : Continuous φ) : Good (rep φ) := by
  intro f hf
  obtain ⟨F, hF, he⟩ := scalar f hf
  have e : act (rep φ) f = toAdd ∘ F ∘ φ ∘ gen := by
    rw [← funext he]
    exact funext (rep_apply φ F)
  rw [e]
  exact continuous_toAdd.comp (hF.comp (hc.comp FreeTopGroup.continuous_ι))

private theorem rows [T35Space X] [T35Space Y] (h : AreMEquivalent X Y) :
    ∃ (a : X → Y →₀ ℤ) (b : Y → X →₀ ℤ), Good a ∧ Good b ∧
      ∀ f, Continuous f → ∀ y, act b (act a f) y = f y := by
  obtain ⟨e, he, hi⟩ := h (G X) (G Y) gen gen markov markov
  refine ⟨rep e.toMonoidHom, rep e.symm.toMonoidHom, rep_good _ he, rep_good _ hi, ?_⟩
  intro f hf y
  obtain ⟨F, _, hF⟩ := scalar f hf
  have eq : act (rep e.toMonoidHom) f = fun x ↦ ((F.comp e.toMonoidHom) (gen x)).toAdd := by
    rw [← funext hF]
    exact funext (rep_apply e.toMonoidHom F)
  rw [eq, rep_apply]
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MonoidHom.coe_comp, comp_apply,
      MulEquiv.apply_symm_apply] using hF y

/-! ### Uniform bounds

For fixed continuous `h` each row evaluates `h * f` for bounded continuous `f`.
Pointwise boundedness gives a uniform norm bound. Testing with a function that
takes prescribed signs on one finite support bounds the weighted absolute sums. -/

private def BoundedReals (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ C, ∀ x, ‖f x‖ ≤ C

private theorem bounded_of_cc [CountablyCompactSpace X] : BoundedReals X := by
  intro f hf
  have h := (isClosed_univ.isCountablyCompact.image hf.norm).isCompact
  obtain ⟨C, hC⟩ := h.bddAbove
  exact ⟨C, fun x ↦ hC (mem_image_of_mem _ (mem_univ x))⟩

private theorem uniform {a : X → Y →₀ ℤ} (ha : Good a) (hX : BoundedReals X)
    (h : Y → ℝ) (hh : Continuous h) :
    ∃ C : ℝ, ∀ x (f : Y →ᵇ ℝ), ‖f‖ ≤ 1 → |act a (fun y ↦ h y * f y) x| ≤ C := by
  let L : X → (Y →ᵇ ℝ) →L[ℝ] ℝ := fun x ↦
    ∑ y ∈ (a x).support, ((a x y : ℝ) * h y) • BoundedContinuousFunction.evalCLM ℝ y
  have he (x) (f : Y →ᵇ ℝ) : L x f = act a (fun y ↦ h y * f y) x := by
    simp only [sum_apply, smul_apply, BoundedContinuousFunction.evalCLM_apply, smul_eq_mul,
        mul_assoc, act, dot, L]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) (by
    intro f
    simp_rw [he]
    exact hX _ (ha _ (hh.mul f.continuous)))
  refine ⟨C, fun x f hf ↦ ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact ((L x).le_opNorm f).trans ((mul_le_of_le_one_right (norm_nonneg _) hf).trans (hC x))

private theorem interpolate [T35Space Y] (s : Finset Y) (g : Y → ℝ)
    (hg : ∀ y, |g y| ≤ 1) :
    ∃ f : Y →ᵇ ℝ, ‖f‖ ≤ 1 ∧ ∀ y ∈ s, f y = g y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert y s hy ih =>
    obtain ⟨f, hf, he⟩ := ih
    obtain ⟨t, ht, hz, hone⟩ :=
      CompletelyRegularSpace.completely_regular y (↑s) s.finite_toSet.isClosed hy
    let v : C(Y, ℝ) := ⟨fun z ↦ (t z : ℝ) * f z + (1 - (t z : ℝ)) * g y, by fun_prop⟩
    have hv (z) : |v z| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (t z).property.left,
        abs_of_nonneg (sub_nonneg.mpr (t z).property.right)]
      have h₁ := BoundedContinuousFunction.norm_coe_le_norm f z
      rw [Real.norm_eq_abs] at h₁
      exact (add_le_add (mul_le_of_le_one_right (t z).property.left (h₁.trans hf))
        (mul_le_of_le_one_right (sub_nonneg.mpr (t z).property.right) (hg y))).trans (by linarith)
    refine ⟨BoundedContinuousFunction.mkOfBound v 2 (fun z w ↦ ?_),
      (BoundedContinuousFunction.norm_le zero_le_one).mpr ?_, ?_⟩
    · rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hv z, hv w])
    · intro z
      rw [Real.norm_eq_abs]
      exact hv z
    · intro z hz'
      change v z = g z
      rcases Finset.mem_insert.mp hz' with rfl | h
      · simp only [ContinuousMap.coe_mk, hz, Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_add, v]
      · have ht' : t z = 1 := hone h
        simp only [ContinuousMap.coe_mk, ht', Icc.coe_one, he z h, one_mul, sub_self, zero_mul,
            add_zero, v]

private theorem weighted [T35Space Y] {a : X → Y →₀ ℤ} (ha : Good a)
    (hX : BoundedReals X) (h : Y → ℝ) (hh : Continuous h) :
    ∃ C : ℝ, ∀ x, ∑ y ∈ (a x).support, |(a x y : ℝ) * h y| ≤ C := by
  obtain ⟨C, hC⟩ := uniform ha hX h hh
  refine ⟨C, fun x ↦ ?_⟩
  let g : Y → ℝ := fun y ↦ if (a x y : ℝ) * h y < 0 then -1 else 1
  obtain ⟨f, hf, he⟩ := interpolate (a x).support g (by intro y; unfold g; split <;> simp)
  refine le_trans ?_ (hC x f hf)
  apply le_trans _ (le_abs_self _)
  apply Finset.sum_le_sum
  intro y hy
  dsimp only
  rw [he y hy, ← mul_assoc]
  unfold g
  split
  · next h => simp only [abs_of_neg h, mul_neg, mul_one, Std.le_refl]
  · next h => simp only [abs_of_nonneg (not_lt.mp h), mul_one, Std.le_refl]

omit [TopologicalSpace Y] in
private theorem positive_atom {a : Y →₀ ℤ} {y} (hy : y ∈ a.support) :
    1 ≤ |(a y : ℝ)| := by
  have : 1 ≤ |a y| := Int.one_le_abs (Finsupp.mem_support_iff.mp hy)
  exact_mod_cast this

/-- Every target point occurs in some row, so the weighted bounds imply
pseudocompactness of the target and allow us to bound the inverse rows as well. -/
private theorem bounded_target [T35Space Y] {a : X → Y →₀ ℤ} {b : Y → X →₀ ℤ}
    (ha : Good a) (hX : BoundedReals X)
    (he : ∀ f, Continuous f → ∀ y, act b (act a f) y = f y) :
    BoundedReals Y := by
  classical
  intro h hh
  obtain ⟨C, hC⟩ := weighted ha hX h hh
  refine ⟨C, fun y ↦ ?_⟩
  let s := (b y).support.biUnion fun x ↦ (a x).support
  have hy : y ∈ s := by
    by_contra hys
    obtain ⟨f, hf, hz, hone⟩ :=
      CompletelyRegularSpace.completely_regular y s s.finite_toSet.isClosed hys
    let g : Y → ℝ := fun z ↦ 1 - (f z : ℝ)
    have hzero : act b (act a g) y = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      change (b y x : ℝ) * act a g x = 0
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro z hz'
      have hz1 : f z = 1 := hone (Finset.mem_biUnion.mpr ⟨x, hx, hz'⟩)
      simp only [hz1, Icc.coe_one, sub_self, mul_zero, g]
    rw [he g (by unfold g; fun_prop)] at hzero
    simp only [hz, Icc.coe_zero, sub_zero, one_ne_zero, g] at hzero
  obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy
  have hb : |(a x y : ℝ) * h y| ≤ C :=
    (Finset.single_le_sum (f := fun z ↦ |(a x z : ℝ) * h z|)
      (fun z _ ↦ abs_nonneg _) hx).trans (hC x)
  rw [abs_mul] at hb
  rw [Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (abs_nonneg _) (positive_atom hx)).trans hb

private theorem length_bound [T35Space Y] {a : X → Y →₀ ℤ} (ha : Good a)
    (hX : BoundedReals X) :
    ∃ N : ℕ, ∀ x, (a x).support.card ≤ N ∧ ∀ y ∈ (a x).support, |a x y| ≤ (N : ℤ) := by
  obtain ⟨C, hC⟩ := weighted ha hX (fun _ ↦ 1) continuous_const
  simp only [mul_one] at hC
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, fun x ↦ ⟨?_, ?_⟩⟩
  · have hc : ((a x).support.card : ℝ) ≤ (N : ℝ) := by
      refine le_trans ?_ ((hC x).trans hN.le)
      simpa using Finset.sum_le_sum (s := (a x).support) (f := fun _ ↦ (1 : ℝ))
        (g := fun y ↦ |(a x y : ℝ)|) (fun _ hy ↦ positive_atom hy)
    exact_mod_cast hc
  · intro y hy
    have hc : |(a x y : ℝ)| ≤ (N : ℝ) :=
      (Finset.single_le_sum (f := fun z ↦ |(a x z : ℝ)|)
        (fun z _ ↦ abs_nonneg _) hy).trans ((hC x).trans hN.le)
    exact_mod_cast hc

/-! ### Representing the rows with fixed widths and finite coefficient sets -/

private abbrev Coeff (N : ℕ) := Set.Icc (-(N : ℤ)) (N : ℤ)

omit [TopologicalSpace Y] in
private theorem pad [Nonempty Y] {a : Y →₀ ℤ} {N : ℕ} (hc : a.support.card ≤ N)
    (ha : ∀ y ∈ a.support, |a y| ≤ (N : ℤ)) :
    ∃ (v : Fin N → Y) (r : Fin N → Coeff N), ∀ f,
      dot a f = ∑ i, ((r i).val : ℝ) * f (v i) := by
  classical
  let e := a.support.equivFin.toEmbedding.trans (Fin.castLEEmb hc)
  let v : Fin N → Y := fun i ↦
    if h : i ∈ range e then h.choose.val else Classical.arbitrary Y
  let r : Fin N → Coeff N := fun i ↦
    if h : i ∈ range e then ⟨a h.choose.val, abs_le.mp (ha _ h.choose.property)⟩
    else ⟨0, by simp only [mem_Icc, Left.neg_nonpos_iff, Nat.cast_nonneg, and_self]⟩
  refine ⟨v, r, fun f ↦ ?_⟩
  unfold dot
  rw [← Finset.sum_attach]
  change (∑ i : ↥a.support, (a i.val : ℝ) * f i.val) = _
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    simp only [r, dite_eq_right hi, Int.cast_zero, zero_mul]
  · intro i
    have h : e i ∈ range e := mem_range_self i
    have he : h.choose = i := e.injective h.choose_spec
    simp only [v, r, dite_eq_left h, he]

private theorem represent [Nonempty Y] [T35Space Y] {a : X → Y →₀ ℤ} (ha : Good a)
    (hX : BoundedReals X) :
    ∃ (N : ℕ) (v : X → Fin N → Y) (r : X → Fin N → Coeff N), ∀ x f,
      act a f x = ∑ i, ((r x i).val : ℝ) * f (v x i) := by
  obtain ⟨N, hN⟩ := length_bound ha hX
  choose v r h using fun x ↦ pad (hN x).1 (hN x).2
  exact ⟨N, v, r, h⟩

/-! ### Limits in the Stone–Čech compactification of the target -/

private def point (y : ℕ → Y) (p : Ultrafilter ℕ) : StoneCech Y :=
  Ultrafilter.extend (stoneCechUnit ∘ y) p

private theorem point_tendsto (y : ℕ → Y) (p : Ultrafilter ℕ) :
    Tendsto (stoneCechUnit ∘ y) p (𝓝 (point y p)) :=
  ultrafilter_extend_eq_iff.mp rfl

private theorem point_cont (y : ℕ → Y) : Continuous (point y) :=
  continuous_ultrafilter_extend _

private def Free (p : Ultrafilter ℕ) : Prop := (p : Filter ℕ) ≤ atTop

private theorem constant {I : Type} [Finite I] (a : ℕ → I) (p : Ultrafilter ℕ) :
    ∃ b, ∀ᶠ n in p, a n = b := by
  simp_rw [← Ultrafilter.frequently_iff_eventually]
  apply frequently_exists.mp
  exact (Eventually.of_forall fun n ↦ ⟨a n, rfl⟩).frequently

/-- Choose a free ultrafilter with as few coincidences as possible. Inequalities
persist on a neighborhood, so minimality fixes the whole pattern there. -/
private theorem stable {I : Type} [Finite I] (y : ℕ → Y) (z : I → ℕ → Y) :
    ∃ p, Free p ∧ ∀ᶠ q in 𝓝 p, Free q →
      ∀ i, point (z i) q = point y q ↔ point (z i) p = point y p := by
  classical
  let := Fintype.ofFinite I
  let E (p : Ultrafilter ℕ) := Finset.univ.filter fun i ↦ point (z i) p = point y p
  have h : ∃ p, Free p ∧ ∀ q, Free q → (E p).card ≤ (E q).card := by
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have hex : ∃ n, ∃ p, Free p ∧ (E p).card = n := ⟨_, u, hu, rfl⟩
    obtain ⟨p, hp, he⟩ := Nat.find_spec hex
    exact ⟨p, hp, fun q hq ↦ he.symm ▸ Nat.find_min' hex ⟨q, hq, rfl⟩⟩
  obtain ⟨p, hp, hmin⟩ := h
  refine ⟨p, hp, ?_⟩
  have hs : ∀ᶠ q in 𝓝 p, ∀ i, point (z i) q = point y q → point (z i) p = point y p := by
    apply eventually_all.mpr
    intro i
    by_cases h : point (z i) p = point y p
    · exact Eventually.of_forall fun _ _ ↦ h
    have hn : ∀ᶠ q in 𝓝 p, point (z i) q ≠ point y q :=
      ((isClosed_eq (point_cont (z i)) (point_cont y)).isOpen_compl.mem_nhds h :
        {q | point (z i) q = point y q}ᶜ ∈ 𝓝 p)
    exact hn.mono fun _ hx hy ↦ (hx hy).elim
  filter_upwards [hs] with q hq hfree i
  have e : E q = E p := Finset.eq_of_subset_of_card_le
    (by
      intro j hj
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hq j hj) (hmin q hfree)
  simpa [E] using (show i ∈ E q ↔ i ∈ E p by rw [e])

/-- Any fixed coordinate can be made to converge by moving within that neighborhood.
This uses countable compactness only in the single space `X`. -/
private theorem in_neighborhood [CountablyCompactSpace X] (u : ℕ → X)
    {p : Ultrafilter ℕ} (hp : Free p) {P : Ultrafilter ℕ → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, Free q ∧ P q ∧ ∃ x, Tendsto u q (𝓝 x) := by
  obtain ⟨_, ⟨D, rfl⟩, hD, hs⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hP
  let F := (atTop : Filter ℕ) ⊓ 𝓟 D
  have hle : (p : Filter ℕ) ≤ F := le_inf hp (le_principal_iff.mpr hD)
  have : F.NeBot := neBot_of_le hle
  obtain ⟨x, _, hx⟩ := CountablyCompactSpace.isCountablyCompact_univ
    (f := map u F) (le_principal_iff.mpr univ_mem)
  obtain ⟨q, hq, ht⟩ := mapClusterPt_iff_ultrafilter.mp hx
  exact ⟨q, hq.trans inf_le_left, hs (le_principal_iff.mp (hq.trans inf_le_right)), x, ht⟩

private theorem nearby {I : Type} (p : Ultrafilter ℕ) {a : ℕ → I} {b : I}
    (h : ∀ᶠ n in p, a n = b) : ∀ᶠ (q : Ultrafilter ℕ) in 𝓝 p, ∀ᶠ n in (q : Filter ℕ), a n = b :=
  (ultrafilter_isOpen_basic {n | a n = b}).mem_nhds h

private theorem test {I : Type} [Finite I] (y : ℕ → Y) (z : I → ℕ → Y)
    (p : Ultrafilter ℕ) (s : Finset Y)
    (hs : ∀ t ∈ s, stoneCechUnit t ≠ point y p) :
    ∃ f : StoneCech Y → ℝ, Continuous f ∧ f (point y p) = 1 ∧
      (∀ i, point (z i) p ≠ point y p → f (point (z i) p) = 0) ∧
      ∀ t ∈ s, f (stoneCechUnit t) = 0 := by
  let A := (range (fun i ↦ point (z i) p) \ {point y p}) ∪ stoneCechUnit '' s
  have ha : A.Finite := ((finite_range _).sdiff).union (s.finite_toSet.image _)
  have hy : point y p ∉ A := by
    rintro (h | ⟨t, ht, h⟩)
    · exact h.2 rfl
    · exact hs t ht h
  obtain ⟨g, hg, hz, hone⟩ :=
    CompletelyRegularSpace.completely_regular (point y p) A ha.isClosed hy
  refine ⟨fun t ↦ 1 - (g t : ℝ), by fun_prop, by simp only [hz, Icc.coe_zero, sub_zero], ?_, ?_⟩
  · intro i hi
    have e : g (point (z i) p) = 1 := hone (.inl ⟨mem_range_self i, hi⟩)
    simp only [e, Icc.coe_one, sub_self]
  · intro t ht
    have e : g (stoneCechUnit t) = 1 := hone (.inr (mem_image_of_mem _ ht))
    simp only [e, Icc.coe_one, sub_self]

private theorem limit_sum {I : Type} [Fintype I] {p : Ultrafilter ℕ}
    {v : ℕ → ℝ} {w : I → ℕ → ℝ} {l : I → ℝ} {c : I → ℝ}
    (he : ∀ᶠ n in p, v n = ∑ i, c i * w i n)
    (ht : ∀ i, Tendsto (w i) p (𝓝 (l i))) :
    Tendsto v p (𝓝 (∑ i, c i * l i)) := by
  refine Tendsto.congr' (EventuallyEq.symm he) ?_
  exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (ht i)

/-! ### Huang's finite equalizer argument

Choose a common equality pattern and common coefficients. Test at one ultrafilter
with a function detecting the limit of the target sequence. This picks out a row
whose combined coefficient at that limit is nonzero. Move the ultrafilter so that
the corresponding source coordinate converges. If the new target limit were
outside the space, a second test function would force the combined coefficient
to vanish. -/

private theorem equalizer [T35Space X] [CountablyCompactSpace X] [T35Space Y] [Nonempty X]
    {a : X → Y →₀ ℤ} {b : Y → X →₀ ℤ} (ha : Good a) (hb : Good b)
    (he : ∀ f, Continuous f → ∀ y, act b (act a f) y = f y)
    (y : ℕ → Y) : ∃ u, MapClusterPt u atTop y := by
  classical
  have : Nonempty Y := ⟨y 0⟩
  obtain ⟨N, v, r, hv⟩ := represent hb (bounded_target ha bounded_of_cc he)
  obtain ⟨M, w, s, hw⟩ := represent ha bounded_of_cc
  let x := fun (i : Fin N) (n : ℕ) ↦ v (y n) i
  let z := fun (k : Fin N × Fin M) (n : ℕ) ↦ w (x k.1 n) k.2
  obtain ⟨p, hp, hs⟩ := stable y z
  obtain ⟨d, hd⟩ := constant (fun n ↦ r (y n)) p
  obtain ⟨c, hc⟩ := constant (fun n i ↦ s (x i n)) p
  let L := fun (i : Fin N) (q : Ultrafilter ℕ) (f : StoneCech Y → ℝ) ↦
    ∑ j, ((c i j).val : ℝ) * f (point (z (i, j)) q)
  have row (q : Ultrafilter ℕ) (hq : ∀ᶠ n in q, (fun i ↦ s (x i n)) = c)
      (f : StoneCech Y → ℝ) (hf : Continuous f) (i : Fin N) :
      Tendsto (fun n ↦ act a (f ∘ stoneCechUnit) (x i n)) q (𝓝 (L i q f)) := by
    apply limit_sum (w := fun j n ↦ f (stoneCechUnit (z (i, j) n)))
      (c := fun j ↦ ((c i j).val : ℝ)) (l := fun j ↦ f (point (z (i, j)) q))
    · filter_upwards [hq] with n hen
      rw [hw, show s (x i n) = c i from congrFun hen i]
      rfl
    · exact fun j ↦ (hf.tendsto _).comp (point_tendsto _ _)
  obtain ⟨f, hf, hfy, hfz, _⟩ := test y z p ∅ (by simp)
  have total : Tendsto (fun n ↦ f (stoneCechUnit (y n))) p
      (𝓝 (∑ i, ((d i).val : ℝ) * L i p f)) := by
    refine limit_sum (w := fun i n ↦ act a (f ∘ stoneCechUnit) (x i n)) ?_ (row p hc f hf)
    filter_upwards [hd] with n hen
    change (f ∘ stoneCechUnit) (y n) = _
    rw [← he _ (hf.comp continuous_stoneCechUnit), hv, show r (y n) = d from hen]
  have hsum := tendsto_nhds_unique total ((hf.tendsto _).comp (point_tendsto y p))
  rw [hfy] at hsum
  have hi : ∃ i, L i p f ≠ 0 := by
    by_contra! h
    simp only [h, mul_zero, Finset.sum_const_zero, zero_ne_one] at hsum
  obtain ⟨i, hi⟩ := hi
  obtain ⟨q, hq, ⟨hpat, hcoef⟩, u, hu⟩ :=
    in_neighborhood (x i) hp (hs.and (nearby p hc))
  have hr : point y q ∈ range stoneCechUnit := by
    by_contra hn
    obtain ⟨g, hg, hgy, hgz, hga⟩ := test y z q (a u).support
      (fun t _ ht ↦ hn ⟨t, ht⟩)
    have hl : L i p f = L i q g := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : point (z (i, j)) p = point y p
      · rw [hj, (hpat hq (i, j)).mpr hj, hfy, hgy]
      · rw [hfz _ hj, hgz _ (mt (hpat hq (i, j)).mp hj)]
    have ht := ((ha _ (hg.comp continuous_stoneCechUnit)).tendsto u).comp hu
    apply hi
    rw [hl, tendsto_nhds_unique (row q hcoef g hg i) ht]
    apply Finset.sum_eq_zero
    intro t ht'
    exact mul_eq_zero_of_right _ (hga t ht')
  obtain ⟨t, ht⟩ := hr
  refine ⟨t, mapClusterPt_iff_ultrafilter.mpr ⟨q, hq, ?_⟩⟩
  rw [isEmbedding_stoneCechUnit.tendsto_nhds_iff, ht]
  exact point_tendsto y q

/-- Countable compactness is an M-invariant (Huang, Theorem 1.2). -/
public theorem countablyCompact_of_mEquivalent : MEquivalencePreservesCountableCompactness := by
  intro X Y _ _ _ _ h _
  obtain ⟨a, b, ha, hb, he⟩ := rows h
  apply isCountablyCompact_univ_iff.mp
  apply IsCountablyCompact.of_seq_clusterPt
  intro y _
  have : Nonempty X := by
    by_contra! hn
    have e := he (fun _ ↦ 1) continuous_const (y 0)
    have hz : (b (y 0)).support = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ isEmptyElim x
    simp only [act, dot, hz, mul_one, Finset.sum_empty, zero_ne_one] at e
  obtain ⟨u, hu⟩ := equalizer ha hb he y
  exact ⟨u, mem_univ _, hu⟩

end TopologyByExample.OpenProblems.Solutions.Equalizer

end
end _Consolidated_014

-- Source: TbeOp3243.lean
section _Consolidated_015

/-!
# TBE-OP-3243: the free Tychonoff paratopological group of a compact space need not be `k_ω`

We disprove `ArhangelskiiTkachenkoGroups2.FreeParatopologicalGroupCompactIsKOmega` (Open Problem
7.4.3, first part, of Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*):
for the one-point compactification `αD` of an uncountable discrete space `D`, the free Tychonoff
paratopological group `FPG(αD)` exists and is not `σ`-bounded
(`FreeParatopCompact.not_isSigmaBoundedSpace`), while a `k_ω`-space is `σ`-compact and hence
`σ`-bounded.

M. Tkachenko's report (Questions Answers Gen. Topology 37 (2019), item 44) records a negative
answer to both parts of Problem 7.4.3 by F. Lin, C. Liu, S. Lin and Ş. Cobzaş (Topology Appl. 183
(2015), Example 6.12). The witness and the argument here are our own and are not taken from that
paper.
We read the report but not the 2015 paper, which we know only through a summary of its text
prepared by OpenAI's Codex: according to that summary, their Example 6.12 uses an uncountable
compact metrizable space and the closed discreteness of the inverses of the generators.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3243

open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2
open TopologyByExample.FreeParatopCompact

/-- The free Tychonoff paratopological group of a compact Hausdorff space need not be a
`k_ω`-space. -/
theorem disproved : ¬ FreeParatopologicalGroupCompactIsKOmega := fun h => by
  have hG := FreeTychParatop.isFreeTychParatopGroup_onePoint DiscreteReal
  have := sigmaCompactSpace_of_isKOmegaSpace (h _ _ _ inferInstance inferInstance hG)
  exact not_isSigmaBoundedSpace hG isSigmaBoundedSpace_of_sigmaCompactSpace

end TopologyByExample.OpenProblems.Solutions.TbeOp3243

end
end _Consolidated_015

-- Source: TbeOp3244.lean
section _Consolidated_016

/-!
# TBE-OP-3244: the free Tychonoff paratopological group of a compact space need not be σ-compact

We disprove `ArhangelskiiTkachenkoGroups2.FreeParatopologicalGroupCompactIsSigmaCompact` (Open
Problem 7.4.3, second part, of Arhangel'skii and Tkachenko, *Topological Groups and Related
Structures*): for the one-point compactification `αD` of an uncountable discrete space `D`, the
free Tychonoff paratopological group `FPG(αD)` exists
(`FreeTychParatop.isFreeTychParatopGroup_onePoint`) and is not even `σ`-bounded
(`FreeParatopCompact.not_isSigmaBoundedSpace`), hence not `σ`-compact.

M. Tkachenko's report (Questions Answers Gen. Topology 37 (2019), item 44) records a negative
answer to both parts of Problem 7.4.3 by F. Lin, C. Liu, S. Lin and Ş. Cobzaş (Topology Appl. 183
(2015), Example 6.12). The witness and the argument here (a homomorphism onto a cone-ordered
paratopological group on `ℤ^(D)`) are our own and are not taken from that paper.
We read the report but not the 2015 paper, which we know only through a summary of its text
prepared by OpenAI's Codex: according to that summary, their Example 6.12 uses an uncountable
compact metrizable space and the closed discreteness of the inverses of the generators.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3244

open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2
open TopologyByExample.FreeParatopCompact

/-- The free Tychonoff paratopological group of a compact Hausdorff space need not be
`σ`-compact. -/
theorem disproved : ¬ FreeParatopologicalGroupCompactIsSigmaCompact := fun h => by
  have hG := FreeTychParatop.isFreeTychParatopGroup_onePoint DiscreteReal
  have := h _ _ _ inferInstance inferInstance hG
  exact not_isSigmaBoundedSpace hG isSigmaBoundedSpace_of_sigmaCompactSpace

end TopologyByExample.OpenProblems.Solutions.TbeOp3244

end
end _Consolidated_016

-- Source: TbeOp4165.lean
section _Consolidated_017

/-!
# TBE-OP-4165: bounded sets in `FPG(X)` are not the sets of bounded-length words over bounded sets

We disprove `ArhangelskiiTkachenkoGroups2.FreeParatopologicalGroupBoundedCharacterization` (Open
Problem 7.5.1 of Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*, asking
whether their Theorem 7.5.3 extends to free Tychonoff paratopological groups; the catalogue
statement is the equivalence of "`K` is bounded" with "`K` lies in the set of words of length at
most `n`, in letters and their inverses, over a bounded `Y ⊆ X`").

The implication from words to boundedness fails: for the one-point compactification `αD` of an
uncountable discrete space, `Y = αD` is bounded (compact) and the inverses `ι(αD)⁻¹` are words of
length `1` over `Y`, but they do not form a bounded subset of the free Tychonoff paratopological
group (`FreeParatopCompact.not_isBoundedSubset_range_inv`). The other implication is not
addressed here.

M. Tkachenko's report (Questions Answers Gen. Topology 37 (2019) 47–64, item 45), which we read,
records a negative answer to Problem 7.5.1 given in Example 6.12 of F. Lin, C. Liu, S. Lin and
Ş. Cobzaş, "Free abelian paratopological groups over metric spaces", Topology Appl. 183 (2015)
90–109. We did not obtain or read that paper; we know its example only through the report and
through a summary of its text prepared by OpenAI's Codex, according to which the example uses an
uncountable compact metrizable space and the inverses of its generators. We have therefore not
confirmed from a source we read that the published example settles the equivalence exactly as
it is formalized here. The witness `αD` and the argument (a continuous homomorphism onto the cone
paratopological group on `ℤ^(D)`) are our own and are not taken from that paper.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4165

open Set
open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2
open TopologyByExample.FreeParatopCompact

/-- In a free Tychonoff paratopological group, a set of words of bounded length over a bounded
subset of the base space need not be bounded. -/
theorem disproved : ¬ FreeParatopologicalGroupBoundedCharacterization := fun h => by
  have hG := FreeTychParatop.isFreeTychParatopGroup_onePoint DiscreteReal
  refine not_isBoundedSubset_range_inv hG ((h _ _ _ _ inferInstance hG).2 ⟨1, univ,
    isBoundedSubset_univ, ?_⟩)
  rintro _ ⟨x, rfl⟩
  exact ⟨1, rfl, Or.inr ⟨x, mem_univ x, Or.inr (one_mul _).symm⟩⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp4165

end
end _Consolidated_017

-- Source: TbeOp4411.lean
section _Consolidated_018

/-!
# TBE-OP-4411: `FPG(X)` can fail to be `σ`-bounded although `X` is

We disprove `ArhangelskiiTkachenkoGroups2.FreeParatopologicalGroupSigmaBoundedIffBase` (Open
Problem 7.5.2 of Arhangel'skii and Tkachenko, *Topological Groups and Related Structures*): the
one-point compactification `αD` of an uncountable discrete space is compact, hence `σ`-bounded,
but its free Tychonoff paratopological group is not `σ`-bounded
(`FreeParatopCompact.not_isSigmaBoundedSpace`).

M. Tkachenko's report (Questions Answers Gen. Topology 37 (2019), item 46) records a negative
answer by F. Lin, C. Liu, S. Lin and Ş. Cobzaş (Topology Appl. 183 (2015)). The witness and the
argument here are our own and are not taken from that paper.
We read the report but not the 2015 paper, which we know only through a summary of its text
prepared by OpenAI's Codex: according to that summary, their Example 6.12 uses an uncountable
compact metrizable space and the closed discreteness of the inverses of the generators.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4411

open Set
open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2
open TopologyByExample.FreeParatopCompact

/-- `FPG(X)` need not be `σ`-bounded when `X` is (even compact). -/
theorem disproved : ¬ FreeParatopologicalGroupSigmaBoundedIffBase := fun h => by
  have hG := FreeTychParatop.isFreeTychParatopGroup_onePoint DiscreteReal
  refine not_isSigmaBoundedSpace hG ((h _ _ _ inferInstance hG).2 ?_)
  exact ⟨fun _ => univ, fun _ => isBoundedSubset_univ, iUnion_const _⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp4411

end
end _Consolidated_018

-- Source: Dimension/ReznichenkoStarLindelof.lean
section _Consolidated_019

/-!
# Reznichenko's groups `G₁` and `H₁`: Lindelöf groups whose product is not star-Lindelöf

Let `A` and `B` be disjoint sets of reals, each meeting every fat closed set (so that the finite
powers of the real line with the points outside `A`, respectively `B`, isolated are Lindelöf), with
uncountable complement `C = (A ∪ B)ᶜ`. Following E. Reznichenko (arXiv:2303.06369, Section 3), let
`L[A]` be the set `L = A ∪ C = Bᶜ` with the Euclidean topology refined by isolating the points of
`C`, and `R[B]` the set `R = B ∪ C = Aᶜ` with the points of `C` isolated. In `L[A] × R[B]` the
singletons of the diagonal points `(c, c)`, `c ∈ C`, form a discrete family of open sets
(Reznichenko, Proposition 2(1)).

Reznichenko takes the free Boolean topological groups `G₁ = B(L[A])` and `H₁ = B(R[B])`, which
are Lindelöf and retract onto `L[A]` and `R[B]` (Theorem 5(1)); so `G₁ × H₁` has a discrete family
of `2^ω` nonempty open sets. We formalize these groups: they are Lindelöf because the finite powers
of their spaces are (`FreeBoolean.lindelofSpace`), Hausdorff, and retract onto their spaces
(`exists_retraction_isoSpace`). The retraction is the tree retraction of Gartside, Reznichenko and
Sipacheva for the coding of a point `x` by the cuts `[x < dᵢ]` at a countable dense set
`{dᵢ} ⊆ Lᶜ`; it is continuous for the linear topology, which is coarser than the free one. Then:

* `lindelof_and_not_starLindelofSpace_prod`: `G₁ × H₁` is not star-Lindelöf, since the preimages
  of the diagonal singletons under the product of the retractions form an uncountable locally
  finite family of disjoint nonempty clopen sets (`StarLindelof.lean`);
* each factor, being Lindelöf, is star-Lindelöf.

The spaces, the groups, the discrete diagonal family and the retraction idea are Reznichenko's
(and, for the retraction, Gartside–Reznichenko–Sipacheva's). The cut coding and the passage through
the linear topology are the formalization's own route to the retraction, and the star-Lindelöf
deduction is an elementary step not stated by Reznichenko, who does not discuss star-Lindelöf
spaces.

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023, preprint), Section 3, Proposition 2(1) and Theorem 5(1).
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129, Theorem 7 (version 2).
* O. Okunev, K. Tamano, *Lindelöf powers and products of function spaces*, Proc. Amer. Math. Soc.
  124 (1996), 2905–2916.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologyByExample.FreeBoolean TopologyByExample.OpenProblems

namespace TopologyByExample.Dimension.ReznichenkoIso

open IsolatedOutside

/-- The set `Nᶜ` with the Euclidean topology refined by isolating the points outside `M`
(Reznichenko's `(ℝ ∖ N)[M]`). -/
abbrev IsoSpace (M N : Set ℝ) : Type := {x : IsolatedOutside M // toReal x ∈ Nᶜ}

variable {M N : Set ℝ}

/-- The real coordinate of a point of `IsoSpace M N`. -/
def val (x : IsoSpace M N) : ℝ := toReal x.val

/-- The real coordinate is continuous. -/
theorem continuous_val : Continuous (val : IsoSpace M N → ℝ) :=
  continuous_toReal.comp continuous_subtypeVal

/-- The real coordinate is injective. -/
theorem val_injective : Function.Injective (val : IsoSpace M N → ℝ) :=
  fun _ _ h => Subtype.ext (toReal.injective h)

/-- The real coordinate of a point of `IsoSpace M N` is not in `N`. -/
theorem val_notMem (x : IsoSpace M N) : val x ∉ N := x.property

/-- The point of `IsoSpace M N` with a given real coordinate. -/
def mk (t : ℝ) (ht : t ∉ N) : IsoSpace M N := ⟨toReal.symm t, by simpa using ht⟩

/-- The real coordinate of `mk t ht` is `t`. -/
@[simp] theorem val_mk (t : ℝ) (ht : t ∉ N) : val (mk (M := M) t ht) = t := by
  simp only [val, mk, Equiv.apply_symm_apply]

/-- A point outside `M` is isolated. -/
theorem isOpen_singleton_of_notMem {x : IsoSpace M N} (hx : val x ∉ M) : IsOpen ({x} : Set _) := by
  have h := (IsolatedOutside.isOpen_singleton hx).preimage
    (continuous_subtypeVal (p := fun y : IsolatedOutside M => toReal y ∈ Nᶜ))
  convert h using 1
  ext y
  simp only [mem_singleton_iff, Subtype.ext_iff, mem_preimage]

/-- The neighbourhoods of a point of `M` are its Euclidean neighbourhoods. -/
theorem nhds_of_mem {x : IsoSpace M N} (hx : val x ∈ M) : 𝓝 x = comap val (𝓝 (val x)) := by
  refine (Topology.IsInducing.subtypeVal.nhds_eq_comap x).trans ?_
  rw [IsolatedOutside.nhds_of_mem hx, comap_comap]
  rfl

/-! ### The cut coding -/

/-- The coding of a point by the cuts at the reals `d i`. -/
noncomputable def cutCode (d : ℕ → ℝ) (x : IsoSpace M N) : ℕ → Bool := fun i => decide (val x < d i)

variable {d : ℕ → ℝ}

/-- The cut coding is continuous when the cuts lie in `N`. -/
theorem continuous_cutCode (hdN : ∀ i, d i ∈ N) : Continuous (cutCode (M := M) (N := N) d) := by
  refine continuous_pi fun i => continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : (fun x : IsoSpace M N => cutCode d x i) ⁻¹' {false} = {x | d i < val x} := by
      ext x
      simp only [cutCode, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h fun h' => val_notMem x (h' ▸ hdN i), fun h => le_of_lt h⟩
    rw [this]
    exact isOpen_lt continuous_const continuous_val
  · have : (fun x : IsoSpace M N => cutCode d x i) ⁻¹' {true} = {x | val x < d i} := by
      ext x
      simp only [cutCode, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
    rw [this]
    exact isOpen_lt continuous_val continuous_const

/-- A dense sequence of cuts separates any two reals. -/
theorem exists_cut_between (hd : Dense (range d)) {s t : ℝ} (h : s < t) :
    ∃ i, s < d i ∧ d i < t := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_between h
  exact ⟨i, hi⟩

/-- The cut coding at a dense sequence is injective. -/
theorem cutCode_injective (hd : Dense (range d)) :
    Function.Injective (cutCode (M := M) (N := N) d) := by
  intro x y hxy
  by_contra hne
  have hv : val x ≠ val y := fun h => hne (val_injective h)
  rcases lt_or_gt_of_ne hv with h | h
  · obtain ⟨i, hi1, hi2⟩ := exists_cut_between hd h
    have := congrFun hxy i
    simp only [cutCode, hi1, decide_true, not_lt.2 hi2.le, decide_false, Bool.true_eq_false] at this
  · obtain ⟨i, hi1, hi2⟩ := exists_cut_between hd h
    have := congrFun hxy i
    simp only [cutCode, not_lt.2 hi2.le, decide_false, hi1, decide_true, Bool.false_eq_true] at this

/-- Cells are tree-closed. -/
theorem treeClosed_cell {X : Type*} (a : X → ℕ → Bool) (n : ℕ) (x : X) :
    TreeClosed a (cell a n x) := by
  intro y hy
  refine ⟨n, fun z hz hzx => hy ?_⟩
  have h1 : cell a n z = cell a n y := cell_eq_of_mem hz
  have h2 : cell a n z = cell a n x := cell_eq_of_mem hzx
  rw [← h2, h1]
  exact mem_cell_self n y

/-- Singletons are tree-closed for an injective coding. -/
theorem treeClosed_singleton {X : Type*} {a : X → ℕ → Bool} (ha : Function.Injective a) (x : X) :
    TreeClosed a {x} := by
  intro y hy
  have hne : a y ≠ a x := fun h => hy (ha h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i + 1, fun z hz hzx => hi ?_⟩
  rw [mem_singleton_iff.1 hzx] at hz
  exact (hz i (Nat.lt_succ_self i)).symm

/-- `IsoSpace M N` has a base of open tree-closed sets for the cut coding. -/
theorem exists_treeClosed_base (hdN : ∀ i, d i ∈ N) (hd : Dense (range d)) (x : IsoSpace M N) :
    ∀ U ∈ 𝓝 x, ∃ F, IsOpen F ∧ TreeClosed (cutCode d) F ∧ x ∈ F ∧ F ⊆ U := by
  intro U hU
  by_cases hx : val x ∈ M
  · rw [nhds_of_mem hx, mem_comap] at hU
    obtain ⟨t, ht, htU⟩ := hU
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨i, hi1, hi2⟩ := exists_cut_between hd (show val x - ε < val x by linarith)
    obtain ⟨j, hj1, hj2⟩ := exists_cut_between hd (show val x < val x + ε by linarith)
    refine ⟨cell (cutCode d) (max i j + 1) x,
      isOpen_cell_of_continuous (continuous_cutCode hdN) _ x, treeClosed_cell _ _ x,
      mem_cell_self _ x, fun z hz => htU (hεt ?_)⟩
    have hzi := hz i (by omega)
    have hzj := hz j (by omega)
    simp only [cutCode, not_lt.2 hi2.le, hj1, decide_false, decide_true,
      decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hzi hzj
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · exact ⟨{x}, isOpen_singleton_of_notMem hx, treeClosed_singleton (cutCode_injective hd) x,
      mem_singleton x, singleton_subset_iff.2 (mem_of_mem_nhds hU)⟩

/-- A dense set of reals contains a dense sequence. -/
theorem exists_dense_seq_of_dense (hN : Dense N) :
    ∃ d : ℕ → ℝ, (∀ i, d i ∈ N) ∧ Dense (range d) := by
  obtain ⟨t, htN, htc, htd⟩ := hN.exists_countable_dense_subset
  obtain ⟨d, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨d, fun i => htN (mem_range_self i), htd⟩

/-- **`IsoSpace M N` is a retract of its free Boolean topological group**, which is Hausdorff
and, if `M` meets every fat closed set, Lindelöf. The retraction is the tree retraction for the
linear topology, composed with the continuous identity map from the free topology. -/
theorem exists_retraction_isoSpace (hM : MeetsFat M) (hMN : Disjoint M N) (hN : Dense N)
    [Nonempty (IsoSpace M N)] :
    TotallySeparatedSpace (IsoSpace M N) ∧ LindelofSpace (FreeBoolean (IsoSpace M N)) ∧
      ∃ r : FreeBoolean (IsoSpace M N) → IsoSpace M N, Continuous r ∧ Function.Surjective r := by
  obtain ⟨d, hdN, hd⟩ := exists_dense_seq_of_dense hN
  have hinj := cutCode_injective (M := M) (N := N) hd
  have hc := continuous_cutCode (M := M) hdN
  refine ⟨totallySeparatedSpace_of_injective hinj hc,
    FreeBoolean.lindelofSpace fun n =>
      IsolatedOutside.lindelofSpace_pi_subtype hM hMN.subset_compl_right _,
    retractionG₁ (cutCode d) (Classical.arbitrary _) ∘ toLin,
    (continuous_retractionG₁ hinj hc _ (exists_treeClosed_base hdN hd)).comp continuous_toLin,
    fun x => ⟨ι x, retractionG₁_ιLin _ _ x⟩⟩

/-! ### The diagonal family -/

variable {A B : Set ℝ}

/-- The diagonal point `(c, c)` of `L[A] × R[B]` for `c ∈ C = (A ∪ B)ᶜ`. -/
def diag (c : ↥((A ∪ B)ᶜ)) : IsoSpace A B × IsoSpace B A :=
  (mk c.val fun h => c.property (Or.inr h), mk c.val fun h => c.property (Or.inl h))

/-- The diagonal map is injective. -/
theorem diag_injective : Function.Injective (diag (A := A) (B := B)) := by
  intro c c' h
  have := congrArg (fun p => val p.1) h
  simp only [diag, val_mk] at this
  exact Subtype.ext this

/-- The diagonal singletons are open. -/
theorem isOpen_diag (c : ↥((A ∪ B)ᶜ)) : IsOpen ({diag c} : Set (IsoSpace A B × IsoSpace B A)) := by
  rw [← singleton_prod_singleton]
  refine (isOpen_singleton_of_notMem ?_).prod (isOpen_singleton_of_notMem ?_)
  · simp only [diag, val_mk]; exact fun h => c.property (Or.inl h)
  · simp only [diag, val_mk]; exact fun h => c.property (Or.inr h)

/-- The diagonal singletons form a locally finite family. -/
theorem locallyFinite_diag :
    LocallyFinite fun c : ↥((A ∪ B)ᶜ) => ({diag c} : Set (IsoSpace A B × IsoSpace B A)) := by
  rintro ⟨p, q⟩
  by_cases hpq : val p = val q
  · have hpA : val p ∉ A := fun h => val_notMem q (hpq ▸ h)
    have hqB : val q ∉ B := fun h => val_notMem p (hpq ▸ h)
    refine ⟨{p} ×ˢ {q}, ((isOpen_singleton_of_notMem hpA).prod
      (isOpen_singleton_of_notMem hqB)).mem_nhds ⟨mem_singleton _, mem_singleton _⟩, ?_⟩
    refine Subsingleton.finite fun c hc c' hc' => diag_injective ?_
    obtain ⟨_, h1, h2⟩ := hc
    obtain ⟨_, h1', h2'⟩ := hc'
    rw [mem_singleton_iff.1 h1] at h2
    rw [mem_singleton_iff.1 h1'] at h2'
    rw [mem_prod, mem_singleton_iff, mem_singleton_iff] at h2 h2'
    exact Prod.ext (h2.1.trans h2'.1.symm) (h2.2.trans h2'.2.symm)
  · have hδ : 0 < |val p - val q| / 2 := by
      have := abs_pos.2 (sub_ne_zero.2 hpq); linarith
    refine ⟨{z | dist (val z.1) (val p) < |val p - val q| / 2 ∧
      dist (val z.2) (val q) < |val p - val q| / 2}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ ⟨by simpa using hδ, by simpa using hδ⟩
      exact (isOpen_lt ((continuous_val.comp continuous_fst).dist continuous_const)
        continuous_const).inter
        (isOpen_lt ((continuous_val.comp continuous_snd).dist continuous_const) continuous_const)
    · refine finite_empty.subset fun c hc => ?_
      exfalso
      obtain ⟨_, h1, h2, h3⟩ := hc
      rw [mem_singleton_iff.1 h1] at h2 h3
      simp only [diag, val_mk, Real.dist_eq] at h2 h3
      have := abs_sub_le (val p) c (val q)
      rw [abs_sub_comm (val p) c] at this
      linarith

/-! ### The groups -/

/-- **Reznichenko's pair.** If `A` and `B` are disjoint, meet every fat closed set and have
uncountable complement, then the free Boolean topological groups `B(L[A])` and `B(R[B])` are
Lindelöf Hausdorff groups whose product is not star-Lindelöf. -/
theorem lindelof_and_not_starLindelofSpace_prod (hAB : Disjoint A B) (hA : MeetsFat A)
    (hB : MeetsFat B) (hC : ¬ ((A ∪ B)ᶜ).Countable) :
    T2Space (FreeBoolean (IsoSpace A B)) ∧ LindelofSpace (FreeBoolean (IsoSpace A B)) ∧
      T2Space (FreeBoolean (IsoSpace B A)) ∧ LindelofSpace (FreeBoolean (IsoSpace B A)) ∧
      ¬ StarLindelofSpace (FreeBoolean (IsoSpace A B) × FreeBoolean (IsoSpace B A)) := by
  have hCne : ((A ∪ B)ᶜ).Nonempty := by
    by_contra h
    exact hC (not_nonempty_iff_eq_empty.1 h ▸ countable_empty)
  obtain ⟨c₀, hc₀⟩ := hCne
  have : Nonempty (IsoSpace A B) := ⟨(diag ⟨c₀, hc₀⟩).1⟩
  have : Nonempty (IsoSpace B A) := ⟨(diag ⟨c₀, hc₀⟩).2⟩
  obtain ⟨hTL, hLL, rL, hrL, hsL⟩ := exists_retraction_isoSpace hA hAB hB.dense
  obtain ⟨hTR, hLR, rR, hrR, hsR⟩ := exists_retraction_isoSpace hB hAB.symm hA.dense
  refine ⟨inferInstance, hLL, inferInstance, hLR, ?_⟩
  have : Uncountable ↥((A ∪ B)ᶜ) := not_countable_iff.1 fun h => hC (countable_coe_iff.1 h)
  have hr : Continuous (Prod.map rL rR) := hrL.prodMap hrR
  refine StarLindelof.not_starLindelofSpace_of_locallyFinite
    (U := fun c => Prod.map rL rR ⁻¹' {diag c})
    (fun c => ⟨isClosed_singleton.preimage hr, (isOpen_diag c).preimage hr⟩)
    (fun c => ?_) (fun c c' hcc' => ?_) (locallyFinite_diag.preimage_continuous hr)
  · obtain ⟨g, hg⟩ := hsL (diag c).1
    obtain ⟨h, hh⟩ := hsR (diag c).2
    exact ⟨(g, h), by simp [hg, hh]⟩
  · refine disjoint_left.2 fun z hz hz' => hcc' (diag_injective ?_)
    exact (mem_singleton_iff.1 hz).symm.trans (mem_singleton_iff.1 hz')

end TopologyByExample.Dimension.ReznichenkoIso

end
end _Consolidated_019

-- Source: TbeOp2358.lean
section _Consolidated_020

/-!
# Compact `G_δ` subsets of Tychonoff paratopological groups are dyadic (A–T 10.3.4)

Problem TBE-OP-2358 (A. V. Arhangel'skii and M. G. Tkachenko, *Topological Groups and Related
Structures*, 2008, Open Problem 10.3.4, dyadic part, Tychonoff case) asks whether every nonempty
compact `G_δ` subset of a Tychonoff paratopological group is dyadic. The answer is yes: a
Tychonoff space is Hausdorff, so this follows from `TbeOp3236.proved`. Whether such sets are
Dugundji, the other part of Problem 10.3.4, is not addressed.

The general Hausdorff argument (`TbeOp3236.proved`) was written by an AI model (OpenAI's Codex,
GPT-6.2 Astra) and checked by Claude agents and by Lean; the reduction in this file was written
by Claude. No published source recording this answer was found. Not claimed as new; not checked
by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2358

/-- Every nonempty compact `G_δ` subset of a Tychonoff paratopological group is dyadic. -/
theorem proved :
    ArhangelskiiTkachenkoGroups2.CompactGDeltaInTychonoffParatopologicalGroupDyadic := by
  intro G _ _ K hG hT hK hn hg
  exact TbeOp3236.proved G K hG inferInstance hK hn hg

end TopologyByExample.OpenProblems.Solutions.TbeOp2358

end
end _Consolidated_020

-- Source: FreeBoolean/CantorExample.lean
section _Consolidated_021

/-!
# A separable Hausdorff topological group that is not `ℝ`-factorizable

Let `K` be the Cantor set, `CantorLeft` the space `K` with every left ray `(-∞, t] ∩ K`, `t ∈ K`,
made open, and `CantorRight` the space `K` with every right ray `[t, ∞) ∩ K` made open. The group
`CantorGroup := B(CantorLeft) × B(CantorRight)`, a product of two free Boolean topological groups,
is a separable Hausdorff topological group (`cantorGroup_separableSpace`, `cantorGroup_t2Space`)
that is not `ℝ`-factorizable (`not_isRFactorizableGroup_cantorGroup`). Being separable, it has
countable cellularity and caliber `ℵ₁`.

The construction is E. Reznichenko's (Theorem 5(2) of the paper cited below, where the groups
`B(L(A]) × B(R[B))` are built over a Bernstein-type partition of the real line), here with the
Cantor set in place of the real line and with rays made open at every point. The obstruction is the
same: the function `(x, y) ↦ [y < x]` on `CantorLeft × CantorRight` is continuous, the factors are
retracts of their free Boolean groups (Gartside, Reznichenko and Sipacheva), and the function does
not factor separately through spaces with a countable network. The first separable Hausdorff group
known not to be `ℝ`-factorizable is the free topological group of the Sorgenfrey line
(Reznichenko and Sipacheva, 2013), a different example which is not formalized here.

Reznichenko's paper was read in full, and the relevant parts of the paper of Gartside, Reznichenko
and Sipacheva (Theorem 7, version 2) directly. Two steps of the formal proof depart from the
published route: the retraction of each factor onto its space is found by a binary search
(`RetractCut.lean`) instead of by the formula of Gartside, Reznichenko and Sipacheva, and the
sections of the half graph are shown to have no countable network by a direct counting argument
(`Obstruction.lean`) instead of an embedding into the Sorgenfrey line. The 2013 paper of
Reznichenko and Sipacheva was not read; it is cited, as in Reznichenko's paper, for the first
example.

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023), Theorem 5 and Propositions 2–4.
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129.
* E. Reznichenko, O. Sipacheva, *The free topological group on the Sorgenfrey line is not
  R-factorizable*, Topology Appl. 160 (2013), 1184–1187.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems

namespace TopologyByExample.FreeBoolean

/-- The group `B(CantorLeft) × B(CantorRight)`. -/
abbrev CantorGroup : Type := FreeBoolean CantorLeft × FreeBoolean CantorRight

/-- `B(CantorLeft) × B(CantorRight)` is a topological group. -/
theorem cantorGroup_isTopologicalGroup : IsTopologicalGroup CantorGroup := inferInstance

/-- `B(CantorLeft) × B(CantorRight)` is Hausdorff. -/
theorem cantorGroup_t2Space : T2Space CantorGroup := inferInstance

/-- `B(CantorLeft) × B(CantorRight)` is separable. -/
theorem cantorGroup_separableSpace : TopologicalSpace.SeparableSpace CantorGroup := inferInstance

/-- `B(CantorLeft) × B(CantorRight)` is not `ℝ`-factorizable. -/
theorem not_isRFactorizableGroup_cantorGroup : ¬ IsRFactorizableGroup CantorGroup :=
  not_isRFactorizableGroup_freeBoolean_cantor

/-- **A separable Hausdorff topological group that is not `ℝ`-factorizable.** -/
theorem exists_separable_not_isRFactorizableGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧
      TopologicalSpace.SeparableSpace G ∧ ¬ IsRFactorizableGroup G :=
  ⟨CantorGroup, inferInstance, inferInstance, cantorGroup_isTopologicalGroup, cantorGroup_t2Space,
    cantorGroup_separableSpace, not_isRFactorizableGroup_cantorGroup⟩

end TopologyByExample.FreeBoolean

end
end _Consolidated_021

-- Source: TbeOp1952.lean
section _Consolidated_022

/-!
# The product of two `ℝ`-factorizable groups of countable cellularity need not be `ℝ`-factorizable

Arhangel'skii and Tkachenko asked (*Topological Groups and Related Structures*, 2008, Open
Problem 8.5.3) whether the product of two `ℝ`-factorizable Hausdorff topological groups of countable
cellularity is `ℝ`-factorizable. E. Reznichenko answered it negatively in 2023; we disprove
`ArhangelskiiTkachenkoGroups2.ProductTwoCccRFactorizableGroupsRFactorizable`. His groups
`G₂ = B(L(A])` and `H₂ = B(R[B))` (`ReznichenkoExample.lean`) are Lindelöf, hence
`ℝ`-factorizable by Tkachenko's theorem, and separable, hence of countable cellularity; their
product is not `ℝ`-factorizable.

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023), Theorem 5.
* O. Okunev, K. Tamano, *Lindelöf powers and products of function spaces*, Proc. Amer. Math. Soc.
  124 (1996), 2905–2916.
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129.
* A. Arhangel'skii, M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008, Theorem 8.1.6.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1952

/-- The product of two `ℝ`-factorizable Hausdorff topological groups of countable cellularity
need not be `ℝ`-factorizable. -/
theorem disproved : ¬ ProductTwoCccRFactorizableGroupsRFactorizable := by
  intro h
  obtain ⟨G, H, _, _, _, _, hG, hG2, hGs, -, hGR, hH, hH2, hHs, -, hHR, hGH, -⟩ :=
    FreeBoolean.exists_reznichenko_groups
  exact hGH (h G H hG hG2 hGR (topCellularity_le_aleph0_of_separableSpace G)
    hH hH2 hHR (topCellularity_le_aleph0_of_separableSpace H))

end TopologyByExample.OpenProblems.Solutions.TbeOp1952

end
end _Consolidated_022

-- Source: TbeOp4419.lean
section _Consolidated_023

/-!
# The product of two separable `ℝ₃`-factorizable paratopological groups need not be
`ℝ₃`-factorizable

Arhangel'skii and Tkachenko asked (*Topological Groups and Related Structures*, 2008, Open
Problem 8.5.9, case `i = 3`) whether the product of two separable regular `T₁` `ℝ₃`-factorizable
paratopological groups is `ℝ₃`-factorizable. E. Reznichenko's 2023 example answers it negatively;
we disprove
`ArhangelskiiTkachenkoGroups2.ProductTwoSeparableRThreeFactorizableParatopologicalGroups`.

His groups `G₂ = B(L(A])` and `H₂ = B(R[B))` (`ReznichenkoExample.lean`) are separable Hausdorff
topological groups, so regular `T₁` paratopological groups. They are Lindelöf, hence
`ℝ`-factorizable by Tkachenko's theorem; a factorization through a second-countable Hausdorff
topological group is one through a second-countable regular `T₁` paratopological group, so they are
`ℝ₃`-factorizable. Their product is not `ℝ₃`-factorizable: the factorization obstruction of
Reznichenko's Proposition 3, Corollary 1 and Proposition 2 only needs the target group to be
semitopological with a countable network.

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023), Theorem 5.
* O. Okunev, K. Tamano, *Lindelöf powers and products of function spaces*, Proc. Amer. Math. Soc.
  124 (1996), 2905–2916.
* P. M. Gartside, E. A. Reznichenko, O. V. Sipacheva, *Mal'tsev and retral spaces*, Topology Appl.
  80 (1997), 115–129.
* A. Arhangel'skii, M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008, Theorem 8.1.6.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4419

/-- The product of two separable regular `T₁` `ℝ₃`-factorizable paratopological groups need not
be `ℝ₃`-factorizable. -/
theorem disproved : ¬ ProductTwoSeparableRThreeFactorizableParatopologicalGroups := by
  intro h
  obtain ⟨G, H, _, _, _, _, hG, hG2, hGs, -, hGR, hH, hH2, hHs, -, hHR, -, hGH⟩ :=
    FreeBoolean.exists_reznichenko_groups
  have hGp : IsParatopologicalGroup G := continuous_mul
  have hHp : IsParatopologicalGroup H := continuous_mul
  exact hGH (h G H hGp inferInstance inferInstance hGs
    (FreeBoolean.isRThreeFactorizableParatop_of_isRFactorizableGroup hGR)
    hHp inferInstance inferInstance hHs
    (FreeBoolean.isRThreeFactorizableParatop_of_isRFactorizableGroup hHR))

end TopologyByExample.OpenProblems.Solutions.TbeOp4419

end
end _Consolidated_023

-- Source: FreeGroups/FreeGroupsExistence.lean
section _Consolidated_024

/-!
# Existence of free topological groups over Tychonoff spaces

Both Markov groups on a Tychonoff space satisfy the universal properties in the
open-problem definitions. The corresponding library theorems also show that
the generator images are closed and allow arbitrary target topological groups
in the respective categories.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
The bridges were extended by Codex (OpenAI's AI model) working under the direction
of David R. MacIver.
-/

@[expose] public section

namespace TopologyByExample

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

variable {X : Type} [TopologicalSpace X]

/-- A zero-dimensional T₀ space is totally separated. -/
theorem totallySeparatedSpace_of_zeroDimensional [ZeroDimensionalSpace X] [T0Space X] :
    TotallySeparatedSpace X := inferInstance

variable [T35Space X]

/-- The Markov free topological group of a Tychonoff space has the universal property. -/
theorem FreeTopGroup.isMarkovFreeTopGroup :
    IsMarkovFreeTopGroup X (FreeTopGroup X) FreeTopGroup.ι := by
  obtain ⟨hg, ht, hi, hl⟩ := FreeTopGroup.markov.{0, 0} (X := X)
  exact ⟨hg, ht, hi.isEmbedding, fun H _ _ hH _ ↦ @hl H _ _ hH⟩

/-- The Markov free abelian group of a Tychonoff space has the universal property. -/
theorem FreeAbelianTopGroup.isFreeAbelianTopGroup :
    IsFreeAbelianTopGroup X (FreeAbelianTopGroup X) FreeAbelianTopGroup.ι := by
  obtain ⟨hg, ht, hi, hl⟩ := FreeAbelianTopGroup.markov.{0, 0} (X := X)
  exact ⟨hg, ht, hi.isEmbedding, fun H _ _ hH _ ↦ @hl H _ _ hH⟩

/-- Every Tychonoff space has a Markov free topological group. -/
theorem exists_isMarkovFreeTopGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (ι : X → G),
      IsMarkovFreeTopGroup X G ι :=
  ⟨FreeTopGroup X, _, _, _, FreeTopGroup.isMarkovFreeTopGroup⟩

/-- Every Tychonoff space has a Markov free abelian topological group. -/
theorem exists_isFreeAbelianTopGroup :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (ι : X → G),
      IsFreeAbelianTopGroup X G ι :=
  ⟨FreeAbelianTopGroup X, _, _, _, FreeAbelianTopGroup.isFreeAbelianTopGroup⟩

end TopologyByExample

end
end _Consolidated_024

-- Source: TbeOp1134.lean
section _Consolidated_025

/-!
# A Hausdorff topological group with caliber `ℵ₁` need not be `ℝ`-factorizable

Arhangel'skii and Tkachenko asked (*Topological Groups and Related Structures*, 2008, Open
Problem 8.1.4) whether every Hausdorff topological group for which `ℵ₁` is a caliber is
`ℝ`-factorizable. The answer is no; we disprove
`ArhangelskiiTkachenkoGroups2.CaliberAlephOneGroupRFactorizable`.

A separable space has caliber `ℵ₁` (among uncountably many nonempty open sets, uncountably many
meet the same point of a countable dense set), so every separable Hausdorff group that is not
`ℝ`-factorizable is a counterexample. The first such group, the free topological group of the
Sorgenfrey line, is due to E. Reznichenko and O. Sipacheva (Topology Appl. 160 (2013)). The witness
formalized here is the group `B(CantorLeft) × B(CantorRight)` of `CantorExample.lean`, a variant of
the separable group `G₂ × H₂` of Reznichenko's 2023 paper (Theorem 5(2)).

## References

* E. Reznichenko, *The product of Lindelöf groups and R-factorizability*, arXiv:2303.06369 (v4,
  2023), Theorem 5 and Propositions 2–4.
* E. Reznichenko, O. Sipacheva, *The free topological group on the Sorgenfrey line is not
  R-factorizable*, Topology Appl. 160 (2013), 1184–1187.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups2

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1134

/-- Some Hausdorff topological group with caliber `ℵ₁` is not `ℝ`-factorizable. -/
theorem disproved : ¬ CaliberAlephOneGroupRFactorizable := fun h =>
  FreeBoolean.not_isRFactorizableGroup_cantorGroup
    (h _ FreeBoolean.cantorGroup_isTopologicalGroup FreeBoolean.cantorGroup_t2Space
      (hasCaliber_omegaOne_of_separableSpace _))

end TopologyByExample.OpenProblems.Solutions.TbeOp1134

end
end _Consolidated_025

-- Source: TbeOp3938.lean
section _Consolidated_026

/-!
# TBE-OP-3938: the free abelian topological group of the Cantor space is a continuous image of
the Sorgenfrey line

Arhangel'skii and Tkachenko, *Topological Groups and Related Structures* (2008), Open Problem
7.10.4, p. 511, asks whether there is an uncountable Tychonoff space `X` such that the free
abelian topological group `A(X)` is a continuous image of the Sorgenfrey line. The formalized
statement follows the printed wording, which was checked against the book; the problem carries no
further hypothesis or comment there.

For the question as printed the answer is yes, by an elementary construction with
`X = ℕ → Bool`. The map is a composite of three continuous surjections:
`x ↦ (⌊x⌋, ternary digits of x - ⌊x⌋ read as bits)` from the Sorgenfrey line onto
`ℕ × (ℕ → Bool)`, a reindexing of coordinates onto `ℕ × (ℕ → X × Bool)`, and the map sending
`(k, s)` to the signed word `∏ i < k, ι(sᵢ)^{±1}` of `A(X)`. Floors are constant on half-open
intervals `[x, x + δ)`, which is what makes the first map continuous for the Sorgenfrey topology;
reals with ternary digits `0` and `1` only realise every bit sequence. The construction was
proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by the agents and by Lean
(the agents replaced Codex's binary digits by ternary ones). Not claimed as new; not checked by a
human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/
@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped TopologyByExample.SorgenfreyLine

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3938

open SorgenfreyLine

/-! ### From the Sorgenfrey line onto `ℕ × (ℕ → Bool)` -/

/-- For `c > 0`, the function `x ↦ ⌊c x⌋` is locally constant on the Sorgenfrey line. -/
theorem isLocallyConstant_floor_mul {c : ℝ} (hc : 0 < c) :
    IsLocallyConstant fun x : ℝₗ => ⌊toReal x * c⌋ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hb : x < toReal.symm ((⌊toReal x * c⌋ + 1) / c) := by
    rw [← toReal_lt_toReal, RingEquiv.apply_symm_apply, lt_div_iff₀ hc]
    exact Int.lt_floor_add_one _
  filter_upwards [(nhds_basis_Ico x).mem_of_mem hb] with y ⟨hxy, hyb⟩
  rw [← toReal_le_toReal] at hxy
  rw [← toReal_lt_toReal, RingEquiv.apply_symm_apply, lt_div_iff₀ hc] at hyb
  rw [Int.floor_eq_iff]
  exact ⟨(Int.floor_le _).trans (by gcongr), hyb⟩

/-- The `n`-th ternary digit of the fractional part of `x`, read as a bit (digit `1`). -/
noncomputable def bit (x : ℝₗ) (n : ℕ) : Bool :=
  decide ((⌊toReal x * 3 ^ (n + 1)⌋ - ⌊toReal x * 1⌋ * 3 ^ (n + 1)) % 3 = 1)

/-- Integer part and ternary bits. -/
noncomputable def intBits (x : ℝₗ) : ℕ × (ℕ → Bool) := (⌊toReal x * 1⌋.toNat, bit x)

/-- The integer-part-and-bits map is continuous on the Sorgenfrey line. -/
theorem continuous_intBits : Continuous intBits := by
  have h1 := isLocallyConstant_floor_mul (c := 1) one_pos
  refine (h1.comp Int.toNat).continuous.prodMk (continuous_pi fun n => ?_)
  have h2 := isLocallyConstant_floor_mul (c := 3 ^ (n + 1)) (by positivity)
  exact ((h2.prodMk h1).comp fun p : ℤ × ℤ =>
    decide ((p.1 - p.2 * 3 ^ (n + 1)) % 3 = 1)).continuous

/-- Bits as ternary digits. -/
def tern (d : ℕ → Bool) : ℕ → Fin 3 := fun i => if d i then 1 else 0

/-- A real with ternary digits `0` and `1` only is at most `1/2`. -/
theorem ofDigits_tern_le (d : ℕ → Bool) : Real.ofDigits (tern d) ≤ 1 / 2 := by
  have hs : HasSum (fun i : ℕ => ((3 : ℝ) ^ (i + 1))⁻¹) (1 / 2) := by
    have := (hasSum_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (3 : ℝ)⁻¹
    convert this using 1
    · ext i; rw [pow_succ', mul_inv, inv_pow]
    · norm_num
  refine (Summable.tsum_le_tsum (fun i => ?_) Real.summable_ofDigitsTerm hs.summable).trans_eq
    hs.tsum_eq
  unfold Real.ofDigitsTerm tern
  split_ifs <;> simp

/-- The integer `∑ i < m, dᵢ 3^(m-1-i)` read off the first `m` bits. -/
def bitsInt (d : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | m + 1 => 3 * bitsInt d m + if d m then 1 else 0

/-- Scaling the first `m` ternary terms by `3^m` gives `bitsInt d m`. -/
theorem pow_mul_sum_eq_bitsInt (d : ℕ → Bool) (m : ℕ) :
    (3 : ℝ) ^ m * ∑ i ∈ Finset.range m, Real.ofDigitsTerm (tern d) i = bitsInt d m := by
  induction m with
  | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, bitsInt,
      Int.cast_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, ih, bitsInt]
    unfold Real.ofDigitsTerm tern
    split_ifs
    · simp; field_simp; ring
    · simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
        Nat.cast_ofNat, zero_mul, mul_zero, add_zero, Int.cast_mul, Int.cast_ofNat]

/-- The floor of `3^m` times a `0`/`1`-digit ternary real is `bitsInt d m`. -/
theorem floor_ofDigits_tern (d : ℕ → Bool) (m : ℕ) :
    ⌊Real.ofDigits (tern d) * 3 ^ m⌋ = bitsInt d m := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ m, Int.floor_eq_iff]
  have h0 := Real.ofDigits_nonneg (fun i => tern d (i + m))
  have h1 : Real.ofDigits (fun i => tern d (i + m)) ≤ 1 / 2 := ofDigits_tern_le fun i => d (i + m)
  have : (∑ i ∈ Finset.range m, Real.ofDigitsTerm (tern d) i +
      ((3 : ℕ) ^ m : ℝ)⁻¹ * Real.ofDigits (fun i => tern d (i + m))) * 3 ^ m =
      bitsInt d m + Real.ofDigits (fun i => tern d (i + m)) := by
    rw [← pow_mul_sum_eq_bitsInt]; push_cast; field_simp
  rw [this]
  constructor <;> linarith

/-- The integer-part-and-bits map is onto `ℕ × (ℕ → Bool)`. -/
theorem surjective_intBits : Function.Surjective intBits := by
  rintro ⟨k, d⟩
  set y := Real.ofDigits (tern d)
  have hy0 : 0 ≤ y := Real.ofDigits_nonneg _
  have hy1 : y ≤ 1 / 2 := ofDigits_tern_le d
  have hk : ⌊((k : ℝ) + y) * 1⌋ = k := by
    rw [mul_one, Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨toReal.symm (k + y), Prod.ext ?_ (funext fun n => ?_)⟩
  · simp only [intBits, RingEquiv.apply_symm_apply, hk, Int.toNat_natCast]
  · simp only [intBits, bit, RingEquiv.apply_symm_apply, hk]
    have : ((k : ℝ) + y) * 3 ^ (n + 1) = y * 3 ^ (n + 1) + ((k * 3 ^ (n + 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, Int.floor_add_intCast, floor_ofDigits_tern, add_sub_cancel_right, bitsInt]
    cases d n <;> simp

/-! ### Reindexing coordinates -/

/-- A fixed bijection `(ℕ × ℕ) ⊕ ℕ ≃ ℕ`. -/
def pairSum : (ℕ × ℕ) ⊕ ℕ ≃ ℕ := Denumerable.eqv _

/-- Split one bit sequence into a sequence of (bit sequence, bit) pairs. -/
def reindex (d : ℕ → Bool) : ℕ → (ℕ → Bool) × Bool :=
  fun i => (fun j => d (pairSum (.inl (i, j))), d (pairSum (.inr i)))

/-- Reindexing coordinates is continuous. -/
theorem continuous_reindex : Continuous reindex :=
  continuous_pi fun _ => (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)

/-- Reindexing coordinates is surjective. -/
theorem surjective_reindex : Function.Surjective reindex := fun s =>
  ⟨fun n => Sum.elim (fun p : ℕ × ℕ => (s p.1).1 p.2) (fun i => (s i).2) (pairSum.symm n),
    funext fun i => by simp [reindex]⟩

/-! ### Signed words in `A(X)` -/

variable {X : Type} [TopologicalSpace X]

/-- A generator or its inverse, according to the sign bit. -/
def signed (p : X × Bool) : FreeAbelianTopGroup X :=
  cond p.2 (FreeAbelianTopGroup.ι p.1) (FreeAbelianTopGroup.ι p.1)⁻¹

/-- Signed generators depend continuously on the point and the sign. -/
theorem continuous_signed : Continuous (signed : X × Bool → FreeAbelianTopGroup X) := by
  refine continuous_prod_of_discrete_right.2 fun b => ?_
  cases b
  · exact FreeAbelianTopGroup.continuous_ι.inv
  · exact FreeAbelianTopGroup.continuous_ι

/-- The signed word of length `k` spelled by `s`. -/
def word (p : ℕ × (ℕ → X × Bool)) : FreeAbelianTopGroup X :=
  ∏ i ∈ Finset.range p.1, signed (p.2 i)

/-- The signed-word map is continuous. -/
theorem continuous_word : Continuous (word : ℕ × (ℕ → X × Bool) → FreeAbelianTopGroup X) :=
  continuous_prod_of_discrete_left.2 fun k =>
    continuous_finsetProd (Finset.range k) fun i _ => continuous_signed.comp (continuous_apply i)

variable [Nonempty X]

/-- The values of signed words form a submonoid. -/
def wordSubmonoid (X : Type) [Nonempty X] :
    Submonoid (FreeAbelianTopGroup X) where
  carrier := range word
  one_mem' := ⟨(0, fun _ => Classical.arbitrary _), Finset.prod_range_zero _⟩
  mul_mem' := by
    rintro _ _ ⟨⟨k, s⟩, rfl⟩ ⟨⟨l, t⟩, rfl⟩
    refine ⟨(k + l, fun i => if i < k then s i else t (i - k)), ?_⟩
    simp only [word, Finset.prod_range_add]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp only [Finset.mem_range.1 hi, ↓reduceIte]
    · exact Finset.prod_congr rfl fun i _ => by simp only [add_lt_iff_neg_left, not_lt_zero,
        ↓reduceIte, add_tsub_cancel_left]

omit [TopologicalSpace X] [Nonempty X] in
/-- The generators generate `A(X)` as a group. -/
theorem closure_range_ι :
    Subgroup.closure (range (FreeAbelianTopGroup.ι : X → FreeAbelianTopGroup X)) = ⊤ :=
  FreeAbelianTopGroup.closure_range_ι

omit [TopologicalSpace X] in
/-- Every element of `A(X)` is a signed word. -/
theorem surjective_word :
    Function.Surjective (word : ℕ × (ℕ → X × Bool) → FreeAbelianTopGroup X) := by
  intro g
  have hg : g ∈ (Subgroup.closure (range (FreeAbelianTopGroup.ι : X → _))).toSubmonoid := by
    rw [closure_range_ι]; trivial
  rw [Subgroup.closure_toSubmonoid] at hg
  refine (Submonoid.closure_le (S := wordSubmonoid X)).2 ?_ hg
  rintro _ (⟨x, rfl⟩ | ⟨x, hx⟩)
  · exact ⟨(1, fun _ => (x, true)), by simp [word, signed]⟩
  · refine ⟨(1, fun _ => (x, false)), ?_⟩
    simp only [word, signed, Finset.prod_range_one, Bool.cond_false]
    rw [hx, inv_inv]

open TopologyByExample.OpenProblems

/-- TBE-OP-3938 (Arhangel'skii–Tkachenko 2008, Open Problem 7.10.4, as printed): the free
abelian topological group of the Cantor space `ℕ → Bool` is a continuous image of the Sorgenfrey
line. -/
theorem proved : ArhangelskiiTkachenkoGroups2.UncountableSpaceFreeAbelianImageOfSorgenfrey := by
  refine ⟨ℕ → Bool, FreeAbelianTopGroup (ℕ → Bool), inferInstance, inferInstance, inferInstance,
    FreeAbelianTopGroup.ι, word ∘ Prod.map id reindex ∘ intBits, inferInstance, ?_,
    FreeAbelianTopGroup.isFreeAbelianTopGroup, ?_, ?_⟩
  · rw [← Cardinal.mk_le_aleph0_iff, not_le, Cardinal.mk_arrow]
    simpa only [Cardinal.lift_eq_id, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat, id_eq,
        Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0] using Cardinal.cantor Cardinal.aleph0
  · exact continuous_word.comp ((continuous_id.prodMap continuous_reindex).comp continuous_intBits)
  · exact surjective_word.comp ((Function.surjective_id.prodMap surjective_reindex).comp
      surjective_intBits)

end TopologyByExample.OpenProblems.Solutions.TbeOp3938

end
end _Consolidated_026
