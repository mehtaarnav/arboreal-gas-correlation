import Mathlib

namespace Arboreal.Graph

open SimpleGraph

/-! Bridge insertion criterion for actual Mathlib graphs, not an assumed
connectivity trace. Deleting the candidate edge leaves the old graph.
This supplies the local acyclicity step for sequential forest construction. -/

theorem acyclic_delete_edge_iff {V : Type*} (H : SimpleGraph V)
    (u v : V) (h : H.Adj u v) :
    H.IsAcyclic ↔
      (H.deleteEdges {s(u,v)}).IsAcyclic ∧
      ¬ (H.deleteEdges {s(u,v)}).Reachable u v := by
  constructor
  · intro ha
    constructor
    · intro w p hp
      have hle := H.deleteEdges_le {s(u,v)}
      exact ha (p.mapLe hle) ((SimpleGraph.Walk.mapLe_isCycle hle).2 hp)
    · have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ha h
      exact (SimpleGraph.isBridge_iff.mp hb).2
  · rintro ⟨ha, hr⟩ w p hp
    have hb : H.IsBridge s(u,v) :=
      SimpleGraph.isBridge_iff.mpr ⟨h, hr⟩
    have hnot := (SimpleGraph.isBridge_iff_adj_and_forall_cycle_not_mem.mp hb).2 p hp
    have hsub : ∀ e, e ∈ p.edges → e ∈ (H.deleteEdges {s(u,v)}).edgeSet := by
      intro e he
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨p.edges_subset_edgeSet e he, ?_⟩
      intro hmem
      have heq : e = s(u,v) := Set.mem_singleton_iff.mp hmem
      exact hnot (heq ▸ he)
    exact ha (p.transfer _ hsub) (hp.transfer hsub)

end Arboreal.Graph
