/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Spaces.PairedFan

/-!
# A closed discrete continuum in the fan with paired tips and two wings

The least neighbourhood of each point of the fan contains no endpoint other
than the point itself. The closed base embedding preserves the resulting
closed discrete set and its cardinality.

This file was written by Codex (OpenAI's GPT-6) working under the direction of
Evgenii Pavlov.
-/

public section

open Set Filter Topology
open Cardinal hiding univ

namespace TopologyByExample.PairedFan

open Space

/-- The endpoints in the closed base form a closed discrete set of size continuum. -/
theorem Wings.closedDiscreteContinuum :
    ∃ s : Set Wings, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  have h : IsClosed (range endpoint) ∧ IsDiscrete (range endpoint) := by
    refine isClosed_and_discrete_iff.mpr fun z ↦ disjoint_principal_right.mpr ?_
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨near z, (near_open z).mem_nhds (mem_near z), ?_⟩
    rintro _ ⟨hn, hz⟩ ⟨r, rfl⟩
    exact hz ((near_endpoint z).mp hn).symm
  have hb : IsClosedEmbedding (DoubleRay.Space.base : Space → Wings) := DoubleRay.base_emb
  refine ⟨_, hb.isClosed_iff_image_isClosed.mp h.1, h.2.image hb.isInducing, ?_⟩
  rw [mk_image_eq hb.injective]
  have hi : Function.Injective endpoint := fun _ _ ↦ endpoint.inj
  simpa [mk_real] using (mk_range_eq_of_injective hi).ge

end TopologyByExample.PairedFan
