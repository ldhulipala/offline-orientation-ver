import Mathlib
set_option autoImplicit false

/-! # Dynamic Graph Streams and Arboricity

Problem setting (Section 1): a simple undirected graph on a finite vertex set `V` starts empty and
undergoes `T ≥ 1` single-edge insertions and deletions, with every snapshot `G_t` having arboricity
at most `α`. -/

namespace DynamicOrientation

/-- A simple graph `G` on `V` is covered by `k` forests if there exist `k` acyclic simple
graphs on `V` whose union contains all edges of `G`. -/
def CoveredByForests {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V, (∀ i, (F i).IsAcyclic) ∧ G.edgeSet ⊆ ⋃ i, (F i).edgeSet

/-- The arboricity of a simple graph `G` is the smallest number of forests on `V` whose union
contains all edges of `G` (or `⊤` if no finite number of forests suffices). -/
noncomputable def arboricity {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : CoveredByForests G k), (k : ℕ∞)

/-- `IsEdgeInsertion G G' e` holds when `e` is a non-loop undirected edge absent from `G` and
`G'` is obtained from `G` by inserting `e`. -/
def IsEdgeInsertion {V : Type*} (G G' : SimpleGraph V) (e : Sym2 V) : Prop :=
  ¬e.IsDiag ∧ e ∉ G.edgeSet ∧ G'.edgeSet = insert e G.edgeSet

/-- `IsEdgeDeletion G G' e` holds when `e` is an edge present in `G` and `G'` is obtained from
`G` by deleting `e`. -/
def IsEdgeDeletion {V : Type*} (G G' : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ G'.edgeSet = G.edgeSet \ {e}

/-- `IsEdgeUpdate G G'` holds when `G'` is obtained from `G` by either inserting a single absent
edge or deleting a single present edge. -/
def IsEdgeUpdate {V : Type*} (G G' : SimpleGraph V) : Prop :=
  (∃ e : Sym2 V, IsEdgeInsertion G G' e) ∨ (∃ e : Sym2 V, IsEdgeDeletion G G' e)

/-- `IsUpdateStream G` holds when `G : Fin (T + 1) → SimpleGraph V` is the sequence of snapshots
`G_0, G_1, ..., G_T` of a simple undirected graph on `V` starting with no edges (`G_0 = ⊥`) and
undergoing `T ≥ 1` single-edge updates, each inserting an absent edge or deleting a present
edge. -/
structure IsUpdateStream {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) : Prop where
  /-- There is at least one update (`T ≥ 1`). -/
  hT : 1 ≤ T
  /-- The initial snapshot `G_0` has no edges. -/
  empty_init : G 0 = ⊥
  /-- Each update transforms `G_{t-1}` into `G_t` by inserting an absent edge or deleting a
  present edge. -/
  valid_update : ∀ t : Fin T, IsEdgeUpdate (G t.castSucc) (G t.succ)

/-- `IsBoundedArboricityStream G α` captures the standing problem setting: `V` is a finite
vertex set of `n = Fintype.card V` vertices, `G_0, ..., G_T` is a valid dynamic graph update
stream on `V` with `T ≥ 1` updates, and `a` is an integer with `1 ≤ α ≤ n` such that every
snapshot `G_t` has arboricity at most `α`. -/
structure IsBoundedArboricityStream {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) : Prop extends IsUpdateStream G where
  /-- Lower bound `1 ≤ α`. -/
  ha_pos : 1 ≤ a
  /-- Upper bound `α ≤ |V|`. -/
  ha_le : a ≤ Fintype.card V
  /-- Every snapshot `G_t` has arboricity at most `α`. -/
  arboricity_le : ∀ t : Fin (T + 1), arboricity (G t) ≤ (a : ℕ∞)

/-- Arboricity edge-density inequality (Eq. (1)): any forest has fewer than `|W|` edges
induced on a nonempty vertex subset `W`, and every snapshot `G_t` of a stream with arboricity
at most `α` satisfies `|E(G_t[W])| ≤ α |W|`. -/
theorem arboricity_edge_bound :
    ∀ (V : Type) [Fintype V],
      (∀ (F : SimpleGraph V), F.IsAcyclic → ∀ (W : Finset V), W.Nonempty →
        (F.induce (W : Set V)).edgeSet.ncard < W.card) ∧
      (∀ (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
        IsBoundedArboricityStream G α →
        ∀ (t : Fin (T + 1)) (W : Finset V),
          ((G t).induce (W : Set V)).edgeSet.ncard ≤ α * W.card) := by
  intro V _
  have hforest : ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ (W : Finset V), W.Nonempty →
      (F.induce (W : Set V)).edgeSet.ncard < W.card := by
    intro F hF W hW
    classical
    haveI : Nonempty ↥(W : Set V) := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    have hH : (F.induce (W : Set V)).IsAcyclic := hF.induce (W : Set V)
    obtain ⟨T, hHT, _, hT⟩ :=
      (SimpleGraph.connected_top (V := ↥(W : Set V))).exists_isTree_le_of_le_of_isAcyclic
        le_top hH
    have hcard_le : (F.induce (W : Set V)).edgeSet.ncard ≤ T.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hHT) (Set.toFinite _)
    have hT_ncard : T.edgeSet.ncard = T.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card' T.edgeSet, SimpleGraph.edgeFinset]
    have hT_tree : T.edgeFinset.card + 1 = Fintype.card ↥(W : Set V) := hT.card_edgeFinset
    have hW_card : Fintype.card ↥(W : Set V) = W.card := Fintype.card_coe W
    omega
  refine ⟨hforest, ?_⟩
  intro T G a hG t W
  by_cases hW : W.Nonempty
  · classical
    have hcov : ∃ k ≤ a, CoveredByForests (G t) k := by
      by_contra hnot
      have hle : ((a + 1 : ℕ) : ℕ∞) ≤ arboricity (G t) := by
        unfold arboricity
        refine le_iInf fun k => le_iInf fun hk => ?_
        have hlt : a < k := by
          by_contra hle'
          exact hnot ⟨k, Nat.le_of_not_lt hle', hk⟩
        exact_mod_cast Nat.succ_le_of_lt hlt
      have harb : arboricity (G t) ≤ (a : ℕ∞) := hG.arboricity_le t
      have hcontra : ((a + 1 : ℕ) : ℕ∞) ≤ (a : ℕ∞) := le_trans hle harb
      have hnat : a + 1 ≤ a := by exact_mod_cast hcontra
      omega
    obtain ⟨k, hka, F, hF_acyc, hF_cov⟩ := hcov
    have hind_sub : ((G t).induce (W : Set V)).edgeSet ⊆
        ⋃ i : Fin k, ((F i).induce (W : Set V)).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (G t).Adj u.1 v.1 := by
          simpa [SimpleGraph.mem_edgeSet] using he
        have he' : s(u.1, v.1) ∈ (G t).edgeSet := hadj
        have hmem := hF_cov he'
        rw [Set.mem_iUnion] at hmem ⊢
        obtain ⟨i, hi⟩ := hmem
        refine ⟨i, ?_⟩
        simpa [SimpleGraph.mem_edgeSet] using hi
    have hncard_union : ((G t).induce (W : Set V)).edgeSet.ncard ≤
        ∑ i : Fin k, ((F i).induce (W : Set V)).edgeSet.ncard := by
      calc
        ((G t).induce (W : Set V)).edgeSet.ncard
            ≤ (⋃ i : Fin k, ((F i).induce (W : Set V)).edgeSet).ncard :=
              Set.ncard_le_ncard hind_sub (Set.toFinite _)
        _ = (⋃ i : Fin k, ((F i).induce (W : Set V)).edgeSet).toFinset.card :=
              Set.ncard_eq_toFinset_card' _
        _ = (Finset.univ.biUnion fun i : Fin k =>
              ((F i).induce (W : Set V)).edgeSet.toFinset).card := by
              congr 1
              ext e
              simp
        _ ≤ ∑ i : Fin k, ((F i).induce (W : Set V)).edgeSet.toFinset.card :=
              Finset.card_biUnion_le
        _ = ∑ i : Fin k, ((F i).induce (W : Set V)).edgeSet.ncard := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (Set.ncard_eq_toFinset_card' _).symm
    have hsum_le : ∑ i : Fin k, ((F i).induce (W : Set V)).edgeSet.ncard ≤ k * W.card := by
      calc
        ∑ i : Fin k, ((F i).induce (W : Set V)).edgeSet.ncard
            ≤ ∑ _i : Fin k, W.card := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Nat.le_of_lt (hforest (F i) (hF_acyc i) W hW)
        _ = k * W.card := by simp
    exact le_trans hncard_union (le_trans hsum_le (Nat.mul_le_mul_right W.card hka))
  · have hempty : ((G t).induce (W : Set V)).edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        exact False.elim (hW ⟨u.1, u.2⟩)
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

end DynamicOrientation
