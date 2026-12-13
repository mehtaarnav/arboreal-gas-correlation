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
      refine ⟨p.edges_subset_edgeSet he, ?_⟩
      intro hmem
      have heq : e = s(u,v) := Set.mem_singleton_iff.mp hmem
      exact hnot (heq ▸ he)
    exact ha (p.transfer _ hsub) (hp.transfer hsub)


/-- Reachability obtained by merging the components of u and v. -/
def mergedReachable {V : Type*} (G : SimpleGraph V) (u v a b : V) : Prop :=
  G.Reachable a b ∨
  (G.Reachable a u ∧ G.Reachable v b) ∨
  (G.Reachable a v ∧ G.Reachable u b)

theorem merged_refl {V : Type*} (G : SimpleGraph V) (u v a : V) :
    mergedReachable G u v a a :=
  Or.inl (SimpleGraph.Reachable.refl _)

theorem merged_trans {V : Type*} (G : SimpleGraph V) (u v a b c : V)
    (hab : mergedReachable G u v a b) (hbc : mergedReachable G u v b c) :
    mergedReachable G u v a c := by
  rcases hab with hab | ⟨hau,hvb⟩ | ⟨hav,hub⟩
  · rcases hbc with hbc | ⟨hbu,hvc⟩ | ⟨hbv,huc⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr (Or.inl ⟨hab.trans hbu,hvc⟩)
    · exact Or.inr (Or.inr ⟨hab.trans hbv,huc⟩)
  · rcases hbc with hbc | ⟨hbu,hvc⟩ | ⟨hbv,huc⟩
    · exact Or.inr (Or.inl ⟨hau,hvb.trans hbc⟩)
    · exact Or.inr (Or.inl ⟨hau,hvc⟩)
    · exact Or.inl (hau.trans huc)
  · rcases hbc with hbc | ⟨hbu,hvc⟩ | ⟨hbv,huc⟩
    · exact Or.inr (Or.inr ⟨hav,hub.trans hbc⟩)
    · exact Or.inl (hav.trans hvc)
    · exact Or.inr (Or.inr ⟨hav,huc⟩)

/-- Exact connectivity update after restoring one deleted edge. -/
theorem reachable_delete_edge_merge {V : Type*} (H : SimpleGraph V)
    (u v a b : V) (huv : H.Adj u v) :
    H.Reachable a b ↔ mergedReachable (H.deleteEdges {s(u,v)}) u v a b := by
  let G := H.deleteEdges {s(u,v)}
  have hle : G ≤ H := H.deleteEdges_le _
  have hadj : ∀ x y, H.Adj x y → mergedReachable G u v x y := by
    intro x y hxy
    by_cases he : s(x,y) = s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
    · have hg : G.Adj x y := by
        change (H.deleteEdges {s(u,v)}).Adj x y
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
      exact Or.inl hg.reachable
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact merged_refl G u v _
    | cons hxy w ih =>
      exact merged_trans G u v _ _ _ (hadj _ _ hxy) ih
  · intro h
    rcases h with h | ⟨hau,hvb⟩ | ⟨hav,hub⟩
    · exact SimpleGraph.Reachable.mono hle h
    · exact (SimpleGraph.Reachable.mono hle hau).trans (huv.reachable.trans (SimpleGraph.Reachable.mono hle hvb))
    · exact (SimpleGraph.Reachable.mono hle hav).trans (huv.symm.reachable.trans (SimpleGraph.Reachable.mono hle hub))

end Arboreal.Graph
