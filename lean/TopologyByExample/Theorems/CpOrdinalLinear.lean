/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CpLinear
public import TopologyByExample.Theorems.CpOrdinalRestriction
import all TopologyByExample.Theorems.CpOrdinalRestriction
public import TopologyByExample.Theorems.CpSeparable

/-!
# A continuous linear bijection with discontinuous inverse

Pullback on real-valued functions is linear. For the inclusion of the
countable ordinals in the closed ordinal interval the inverse operation
of extending a function to the endpoint is discontinuous.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver.
-/

public noncomputable section

namespace TopologyByExample

open PointwiseFunctionSpace

/-- Precomposition by a continuous map respects addition and scalar multiplication. -/
theorem PointwiseFunctionSpace.isLinearCp_precomp {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (q : C(X, Z)) :
    CpLinear.IsLinearCp (homeomorphSubtype ∘ precomp (Y := ℝ) q ∘ homeomorphSubtype.symm) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

namespace CpOrdinal

/-- Extension by the eventual value of a function on the countable ordinals. -/
def extend : PointwiseFunctionSpace OmegaOne ℝ → PointwiseFunctionSpace (OnePoint OmegaOne) ℝ :=
  (Equiv.ofBijective restrict restriction.2.1).symm

/-- The restriction map is a continuous linear bijection with discontinuous inverse. -/
theorem restriction_linear :
    CpLinear.IsLinearCp (homeomorphSubtype ∘ restrict ∘ homeomorphSubtype.symm) ∧
    Continuous restrict ∧ Function.Bijective restrict ∧ ¬Continuous extend ∧
      ¬Nonempty (PointwiseFunctionSpace (OnePoint OmegaOne) ℝ ≃ₜ
        PointwiseFunctionSpace OmegaOne ℝ) := by
  refine ⟨isLinearCp_precomp ⟨_, OnePoint.continuous_coe⟩, restriction.1, restriction.2.1, ?_,
    restriction.2.2⟩
  intro hc
  exact restriction.2.2 ⟨⟨Equiv.ofBijective restrict restriction.2.1, restriction.1, hc⟩⟩

end CpOrdinal

end TopologyByExample
