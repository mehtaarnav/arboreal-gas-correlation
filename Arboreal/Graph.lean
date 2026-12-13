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


/-! A component-label invariant for the graph construction. -/

def Represents {V L : Type*} (G : SimpleGraph V) (lab : V → L) : Prop :=
  ∀ a b, lab a = lab b ↔ G.Reachable a b

def replaceLabel {L : Type*} [DecidableEq L] (a b x : L) : L :=
  if x = b then a else x

theorem replace_eq_iff {L : Type*} [DecidableEq L] (a b x y : L) :
    replaceLabel a b x = replaceLabel a b y ↔
      x=y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  by_cases hx : x=b <;> by_cases hy : y=b <;>
    simp [replaceLabel, hx, hy] <;> aesop

theorem restore_delete {V : Type*} (G : SimpleGraph V) (u v : V)
    (h : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).deleteEdges {s(u,v)} = G := by
  ext a b
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha | ⟨he,_⟩, hn⟩
    · exact ha
    · exact False.elim (hn he)
  · intro hab
    refine ⟨Or.inl hab, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h hab
    · exact h hab.symm

theorem insert_edge_criterion {V : Type*} (G : SimpleGraph V) (u v : V)
    (hne : u ≠ v) (hfresh : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).IsAcyclic ↔
      G.IsAcyclic ∧ ¬ G.Reachable u v := by
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}
  have h : H.Adj u v := by
    change (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).Adj u v
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    exact Or.inr ⟨by simp, hne⟩
  have hd : H.deleteEdges {s(u,v)} = G := restore_delete G u v hfresh
  simpa only [hd] using acyclic_delete_edge_iff H u v h

theorem insert_edge_labels {V L : Type*} [DecidableEq L]
    (G : SimpleGraph V) (lab : V → L) (u v : V)
    (hr : Represents G lab) (hne : u ≠ v) (hfresh : ¬ G.Adj u v) :
    Represents (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)})
      (fun x => replaceLabel (lab u) (lab v) (lab x)) := by
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}
  have h : H.Adj u v := by
    change (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).Adj u v
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    exact Or.inr ⟨by simp, hne⟩
  have hd : H.deleteEdges {s(u,v)} = G := restore_delete G u v hfresh
  intro a b
  change replaceLabel (lab u) (lab v) (lab a) =
    replaceLabel (lab u) (lab v) (lab b) ↔ H.Reachable a b
  rw [replace_eq_iff, reachable_delete_edge_merge H u v a b h, hd]
  unfold mergedReachable
  rw [hr a b, hr a u, hr b v, hr a v, hr b u]
  constructor <;> intro h'
  · rcases h' with h' | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨ha,hb.symm⟩)
    · exact Or.inr (Or.inr ⟨ha,hb.symm⟩)
  · rcases h' with h' | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨ha,hb.symm⟩)
    · exact Or.inr (Or.inr ⟨ha,hb.symm⟩)

theorem insert_edge_scan_step {V L : Type*} [DecidableEq L]
    (G : SimpleGraph V) (lab : V → L) (u v : V)
    (hr : Represents G lab) (ha : G.IsAcyclic)
    (hne : u ≠ v) (hfresh : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).IsAcyclic ↔ lab u ≠ lab v := by
  rw [insert_edge_criterion G u v hne hfresh, ← hr u v]
  simp [ha]

end Arboreal.Graph
