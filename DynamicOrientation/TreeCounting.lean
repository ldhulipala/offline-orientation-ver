import Mathlib
import DynamicOrientation.Peeling
set_option autoImplicit false

/-! # Tree Counting: Sibling Overlaps and Terminal Core Edges

Binary-tree counting identity and Lemma 6 bounding `∑_{I non-leaf} α |Y_I| ≤ 2T` and
`∑_I |N_I| ≤ 3T` (Section 3). -/

namespace DynamicOrientation

/-- Binary-tree counting identity (used in the proof of Lemma 6): if each interval `I` of a
hierarchy `H` carries a finite set `A I` nested down the tree (`A L ∪ A R ⊆ A I` at non-leaf
intervals), then `∑_I |A_I \ (A_L ∪ A_R)| = |A_root| + ∑_{I non-leaf} |A_L ∩ A_R|`. -/
theorem nested_tree_counting :
    ∀ (V : Type) (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ)
      (H : Hierarchy G α) (β : Type) [DecidableEq β] (A : H.Node → Finset β),
      (∀ (I : H.Node) (hI : I.IsNonLeaf),
        A (I.leftChild hI) ∪ A (I.rightChild hI) ⊆ A I) →
      let A_L (I : H.Node) : Finset β := I.leftChild?.elim ∅ A
      let A_R (I : H.Node) : Finset β := I.rightChild?.elim ∅ A
      ∑ I ∈ H.nodes, (A I \ (A_L I ∪ A_R I)).card =
        (A H.rootNode).card + ∑ I ∈ H.nonLeafNodes, (A_L I ∩ A_R I).card := by
  intro V T G a H α _
  have hsingle : ∀ (S L R : Finset α), L ∪ R ⊆ S →
      (S \ (L ∪ R)).card + L.card + R.card = S.card + (L ∩ R).card := by
    intro S L R hsub
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 := Finset.card_union_add_card_inter L R
    omega
  induction H with
  | leaf I B p =>
    intro A _
    dsimp only
    let H : Hierarchy G a := Hierarchy.leaf I B p
    have hnodes : H.nodes = {H.rootNode} := by
      ext ⟨path, hp⟩
      have hpath : path = [] := by
        simpa [H, Hierarchy.nodePaths] using hp
      subst hpath
      simp [H, Hierarchy.nodes, Hierarchy.rootNode, Hierarchy.nodePaths]
    have hnotint : ¬ H.rootNode.IsNonLeaf := by
      simp [H, Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.rootNode,
        Hierarchy.subtree, Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf]
    have hint : H.nonLeafNodes = ∅ := by
      ext n
      have hn : n = H.rootNode := by
        rcases n with ⟨path, hp⟩
        have hpath : path = [] := by
          simpa [H, Hierarchy.nodePaths] using hp
        subst hpath
        rfl
      subst hn
      simp [Hierarchy.nonLeafNodes, hnotint]
    have hL : H.rootNode.leftChild? = none := by
      simp [Hierarchy.Node.leftChild?, hnotint]
    have hR : H.rootNode.rightChild? = none := by
      simp [Hierarchy.Node.rightChild?, hnotint]
    change ∑ x ∈ H.nodes, (A x \ (x.leftChild?.elim ∅ A ∪ x.rightChild?.elim ∅ A)).card =
      (A H.rootNode).card +
        ∑ x ∈ H.nonLeafNodes, (x.leftChild?.elim ∅ A ∩ x.rightChild?.elim ∅ A).card
    rw [hnodes, hint, Finset.sum_singleton, Finset.sum_empty, hL, hR]
    simp
  | nonLeaf I B p L R ihL ihR =>
    classical
    intro A hnest
    dsimp only
    let H : Hierarchy G a := Hierarchy.nonLeaf I B p L R
    let embedL : L.Node ↪ H.Node :=
      ⟨fun n => ⟨.left :: n.path, by simp [H, Hierarchy.nodePaths, n.mem]⟩,
        fun ⟨p₁, _⟩ ⟨p₂, _⟩ h => by
          have hp : p₁ = p₂ := (List.cons.inj (congrArg Hierarchy.Node.path h)).2
          subst hp
          rfl⟩
    let embedR : R.Node ↪ H.Node :=
      ⟨fun n => ⟨.right :: n.path, by simp [H, Hierarchy.nodePaths, n.mem]⟩,
        fun ⟨p₁, _⟩ ⟨p₂, _⟩ h => by
          have hp : p₁ = p₂ := (List.cons.inj (congrArg Hierarchy.Node.path h)).2
          subst hp
          rfl⟩
    have hmem_nodes : ∀ {K : Hierarchy G a} (n : K.Node), n ∈ K.nodes := by
      intro K n
      simp only [Hierarchy.nodes, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨n.path, n.mem, rfl⟩
    have hnodes : H.nodes = insert H.rootNode (L.nodes.map embedL ∪ R.nodes.map embedR) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map]
      constructor
      · intro _
        rcases n with ⟨path, hp⟩
        cases path with
        | nil =>
          left; rfl
        | cons b q =>
          cases b with
          | left =>
            have hq : q ∈ L.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
            right; left
            exact ⟨⟨q, hq⟩, hmem_nodes _, rfl⟩
          | right =>
            have hq : q ∈ R.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
            right; right
            exact ⟨⟨q, hq⟩, hmem_nodes _, rfl⟩
      · intro _
        exact hmem_nodes n
    have hroot_not_mem : H.rootNode ∉ L.nodes.map embedL ∪ R.nodes.map embedR := by
      simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
      constructor
      · intro n _ heq
        have hpath := congrArg Hierarchy.Node.path heq
        exact List.cons_ne_nil _ _ hpath
      · intro n _ heq
        have hpath := congrArg Hierarchy.Node.path heq
        exact List.cons_ne_nil _ _ hpath
    have hdisj_LR : Disjoint (L.nodes.map embedL) (R.nodes.map embedR) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rcases Finset.mem_map.mp hxL with ⟨nL, _, rfl⟩
      rcases Finset.mem_map.mp hxR with ⟨nR, _, heq⟩
      have hpath : (embedR nR).path = (embedL nL).path := congrArg Hierarchy.Node.path heq
      have hhd : HierarchyBranch.right = HierarchyBranch.left := (List.cons.inj hpath).1
      cases hhd
    have hroot_int : H.rootNode.IsNonLeaf := rfl
    have hL_int : ∀ n : L.Node, (embedL n).IsNonLeaf ↔ n.IsNonLeaf := fun _ => Iff.rfl
    have hR_int : ∀ n : R.Node, (embedR n).IsNonLeaf ↔ n.IsNonLeaf := fun _ => Iff.rfl
    have hint : H.nonLeafNodes =
        insert H.rootNode (L.nonLeafNodes.map embedL ∪ R.nonLeafNodes.map embedR) := by
      ext n
      simp only [Hierarchy.nonLeafNodes, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨_, hnint⟩
        rcases n with ⟨path, hp⟩
        cases path with
        | nil =>
          left; rfl
        | cons b q =>
          cases b with
          | left =>
            have hq : q ∈ L.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
            right; left
            refine ⟨⟨q, hq⟩, ⟨hmem_nodes _, ?_⟩, rfl⟩
            exact (hL_int ⟨q, hq⟩).mp hnint
          | right =>
            have hq : q ∈ R.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
            right; right
            refine ⟨⟨q, hq⟩, ⟨hmem_nodes _, ?_⟩, rfl⟩
            exact (hR_int ⟨q, hq⟩).mp hnint
      · rintro (rfl | ⟨nL, ⟨_, hnL⟩, rfl⟩ | ⟨nR, ⟨_, hnR⟩, rfl⟩)
        · exact ⟨hmem_nodes _, hroot_int⟩
        · exact ⟨hmem_nodes _, (hL_int nL).mpr hnL⟩
        · exact ⟨hmem_nodes _, (hR_int nR).mpr hnR⟩
    have hroot_not_mem_int :
        H.rootNode ∉ L.nonLeafNodes.map embedL ∪ R.nonLeafNodes.map embedR := by
      intro hmem
      apply hroot_not_mem
      rcases Finset.mem_union.mp hmem with hmemL | hmemR
      · rcases Finset.mem_map.mp hmemL with ⟨n, hn, heq⟩
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, (Finset.mem_filter.mp hn).1, heq⟩)
      · rcases Finset.mem_map.mp hmemR with ⟨n, hn, heq⟩
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨n, (Finset.mem_filter.mp hn).1, heq⟩)
    have hdisj_LR_int : Disjoint (L.nonLeafNodes.map embedL) (R.nonLeafNodes.map embedR) := by
      refine Disjoint.mono ?_ ?_ hdisj_LR
      · exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)
      · exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)
    have hroot_left : H.rootNode.leftChild hroot_int = embedL L.rootNode := rfl
    have hroot_right : H.rootNode.rightChild hroot_int = embedR R.rootNode := rfl
    have hroot_left? : H.rootNode.leftChild? = some (embedL L.rootNode) := by
      simp [Hierarchy.Node.leftChild?, hroot_int, hroot_left]
    have hroot_right? : H.rootNode.rightChild? = some (embedR R.rootNode) := by
      simp [Hierarchy.Node.rightChild?, hroot_int, hroot_right]
    have hL_left : ∀ (n : L.Node) (hn : n.IsNonLeaf),
        (embedL n).leftChild ((hL_int n).mpr hn) = embedL (n.leftChild hn) := fun _ _ => rfl
    have hL_right : ∀ (n : L.Node) (hn : n.IsNonLeaf),
        (embedL n).rightChild ((hL_int n).mpr hn) = embedL (n.rightChild hn) := fun _ _ => rfl
    have hR_left : ∀ (n : R.Node) (hn : n.IsNonLeaf),
        (embedR n).leftChild ((hR_int n).mpr hn) = embedR (n.leftChild hn) := fun _ _ => rfl
    have hR_right : ∀ (n : R.Node) (hn : n.IsNonLeaf),
        (embedR n).rightChild ((hR_int n).mpr hn) = embedR (n.rightChild hn) := fun _ _ => rfl
    let A_left : L.Node → Finset α := fun n => A (embedL n)
    let A_right : R.Node → Finset α := fun n => A (embedR n)
    have hL_AL : ∀ n : L.Node, (embedL n).leftChild?.elim ∅ A = n.leftChild?.elim ∅ A_left := by
      intro n
      by_cases hn : n.IsNonLeaf
      · have hn' : (embedL n).IsNonLeaf := (hL_int n).mpr hn
        simp only [Hierarchy.Node.leftChild?, dif_pos hn', dif_pos hn, Option.elim_some]
        exact congrArg A (hL_left n hn)
      · have hn' : ¬ (embedL n).IsNonLeaf := mt (hL_int n).mp hn
        simp only [Hierarchy.Node.leftChild?, dif_neg hn', dif_neg hn, Option.elim_none]
    have hL_AR : ∀ n : L.Node, (embedL n).rightChild?.elim ∅ A = n.rightChild?.elim ∅ A_left := by
      intro n
      by_cases hn : n.IsNonLeaf
      · have hn' : (embedL n).IsNonLeaf := (hL_int n).mpr hn
        simp only [Hierarchy.Node.rightChild?, dif_pos hn', dif_pos hn, Option.elim_some]
        exact congrArg A (hL_right n hn)
      · have hn' : ¬ (embedL n).IsNonLeaf := mt (hL_int n).mp hn
        simp only [Hierarchy.Node.rightChild?, dif_neg hn', dif_neg hn, Option.elim_none]
    have hR_AL : ∀ n : R.Node, (embedR n).leftChild?.elim ∅ A = n.leftChild?.elim ∅ A_right := by
      intro n
      by_cases hn : n.IsNonLeaf
      · have hn' : (embedR n).IsNonLeaf := (hR_int n).mpr hn
        simp only [Hierarchy.Node.leftChild?, dif_pos hn', dif_pos hn, Option.elim_some]
        exact congrArg A (hR_left n hn)
      · have hn' : ¬ (embedR n).IsNonLeaf := mt (hR_int n).mp hn
        simp only [Hierarchy.Node.leftChild?, dif_neg hn', dif_neg hn, Option.elim_none]
    have hR_AR : ∀ n : R.Node, (embedR n).rightChild?.elim ∅ A = n.rightChild?.elim ∅ A_right := by
      intro n
      by_cases hn : n.IsNonLeaf
      · have hn' : (embedR n).IsNonLeaf := (hR_int n).mpr hn
        simp only [Hierarchy.Node.rightChild?, dif_pos hn', dif_pos hn, Option.elim_some]
        exact congrArg A (hR_right n hn)
      · have hn' : ¬ (embedR n).IsNonLeaf := mt (hR_int n).mp hn
        simp only [Hierarchy.Node.rightChild?, dif_neg hn', dif_neg hn, Option.elim_none]
    have hnestL : ∀ (n : L.Node) (hn : n.IsNonLeaf),
        A_left (n.leftChild hn) ∪ A_left (n.rightChild hn) ⊆ A_left n := by
      intro n hn
      simpa [A_left, hL_left n hn, hL_right n hn] using hnest (embedL n) ((hL_int n).mpr hn)
    have hnestR : ∀ (n : R.Node) (hn : n.IsNonLeaf),
        A_right (n.leftChild hn) ∪ A_right (n.rightChild hn) ⊆ A_right n := by
      intro n hn
      simpa [A_right, hR_left n hn, hR_right n hn] using hnest (embedR n) ((hR_int n).mpr hn)
    have hnest_root : A_left L.rootNode ∪ A_right R.rootNode ⊆ A H.rootNode := by
      simpa [A_left, A_right, hroot_left, hroot_right] using hnest H.rootNode hroot_int
    have hL_eq := ihL A_left hnestL
    have hR_eq := ihR A_right hnestR
    dsimp only at hL_eq hR_eq
    have hroot_card := hsingle (A H.rootNode) (A_left L.rootNode) (A_right R.rootNode) hnest_root
    change ∑ x ∈ H.nodes, (A x \ (x.leftChild?.elim ∅ A ∪ x.rightChild?.elim ∅ A)).card =
      (A H.rootNode).card +
        ∑ x ∈ H.nonLeafNodes, (x.leftChild?.elim ∅ A ∩ x.rightChild?.elim ∅ A).card
    rw [hnodes, Finset.sum_insert hroot_not_mem, Finset.sum_union hdisj_LR,
      Finset.sum_map, Finset.sum_map]
    rw [hint, Finset.sum_insert hroot_not_mem_int, Finset.sum_union hdisj_LR_int,
      Finset.sum_map, Finset.sum_map]
    simp only [hroot_left?, hroot_right?, Option.elim_some, hL_AL, hL_AR, hR_AL, hR_AR]
    change (A H.rootNode \ (A_left L.rootNode ∪ A_right R.rootNode)).card +
        ((∑ x ∈ L.nodes,
            (A_left x \ (x.leftChild?.elim ∅ A_left ∪ x.rightChild?.elim ∅ A_left)).card) +
         (∑ x ∈ R.nodes,
            (A_right x \ (x.leftChild?.elim ∅ A_right ∪ x.rightChild?.elim ∅ A_right)).card)) =
      (A H.rootNode).card +
        ((A_left L.rootNode ∩ A_right R.rootNode).card +
         ((∑ x ∈ L.nonLeafNodes,
            (x.leftChild?.elim ∅ A_left ∩ x.rightChild?.elim ∅ A_left).card) +
          (∑ x ∈ R.nonLeafNodes,
            (x.leftChild?.elim ∅ A_right ∩ x.rightChild?.elim ∅ A_right).card)))
    omega

namespace TreeCountingInternal

open Finset
open scoped Classical

/-! ### 1. Basic lifetime soundness and uniqueness -/

section Lifetimes

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}

lemma isInsertionAt_unique_edge {s : Fin T} {e₁ e₂ : Sym2 V}
    (h1 : IsInsertionAt G s e₁) (h2 : IsInsertionAt G s e₂) : e₁ = e₂ := by
  have hmem : e₁ ∈ (G s.succ).edgeSet := by
    rw [h1.2.2]
    exact Set.mem_insert _ _
  rw [h2.2.2] at hmem
  rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
  · rfl
  · exact False.elim (h1.2.1 hmem')

lemma mem_edgeSet_of_isLiveAt (hG : IsUpdateStream G) {s : Fin T} {e : Sym2 V} {t : ℕ}
    (hins : IsInsertionAt G s e) (hlive : IsLiveAt G s t) :
    e ∈ (G ⟨min t T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).edgeSet := by
  rcases hlive with ⟨e', hins', hle, _, hnodel⟩
  have heq : e' = e := isInsertionAt_unique_edge hins' hins
  subst e'
  have hstep : ∀ k (hk : k ≤ T), s.val + 1 ≤ k → k ≤ t →
      e ∈ (G ⟨k, Nat.lt_succ_of_le hk⟩).edgeSet := by
    intro k
    induction k with
    | zero => intro _ h1 _; omega
    | succ k ih =>
      intro hk h1 h2
      by_cases hbase : k = s.val
      · subst hbase
        change e ∈ (G s.succ).edgeSet
        rw [hins.2.2]
        exact Set.mem_insert _ _
      · have hk_lt : k < T := Nat.lt_of_succ_le hk
        have hprev : e ∈ (G ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk_lt)⟩).edgeSet :=
          ih (Nat.le_of_lt hk_lt) (by omega) (by omega)
        let d : Fin T := ⟨k, hk_lt⟩
        have hsd : s < d := by show s.val < k; omega
        have hnotdel : ¬ IsDeletionAt G d e := hnodel d hsd h2
        rcases hG.valid_update d with ⟨e₂, hupd⟩ | ⟨e₂, hupd⟩
        · change e ∈ (G d.succ).edgeSet
          rw [hupd.2.2]
          exact Set.mem_insert_of_mem e₂ hprev
        · change e ∈ (G d.succ).edgeSet
          rw [hupd.2]
          refine ⟨hprev, ?_⟩
          intro he
          rw [Set.mem_singleton_iff] at he
          subst he
          exact hnotdel hupd
  exact hstep (min t T) (Nat.min_le_right t T)
    (Nat.le_min.mpr ⟨hle, s.isLt⟩) (Nat.min_le_left t T)

lemma isLiveAt_unique_of_edge (hG : IsUpdateStream G) {s₁ s₂ : Fin T} {e : Sym2 V} {t : ℕ}
    (hins₁ : IsInsertionAt G s₁ e) (hlive₁ : IsLiveAt G s₁ t)
    (hins₂ : IsInsertionAt G s₂ e) (hlive₂ : IsLiveAt G s₂ t) :
    s₁ = s₂ := by
  have hnot_lt : ∀ {a b : Fin T},
      IsInsertionAt G a e → IsLiveAt G a t →
      IsInsertionAt G b e → IsLiveAt G b t → ¬ (a < b) := by
    intro a b ha_ins ha_live hb_ins hb_live hab
    rcases ha_live with ⟨ea, ha_ins', ha_le, ht_le, ha_nodel⟩
    have hea : ea = e := isInsertionAt_unique_edge ha_ins' ha_ins
    subst ea
    rcases hb_live with ⟨_, _, hb_le, _, _⟩
    have hab_val : a.val < b.val := hab
    have hlive_at_b : IsLiveAt G a b.val := by
      refine ⟨e, ha_ins, by omega, by omega, ?_⟩
      intro d had hdle
      exact ha_nodel d had (by omega)
    have hmem := mem_edgeSet_of_isLiveAt hG ha_ins hlive_at_b
    have hidx : (⟨min b.val T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)) =
        b.castSucc := Fin.ext (Nat.min_eq_left (Nat.le_of_lt b.isLt))
    rw [hidx] at hmem
    exact hb_ins.2.1 hmem
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exact False.elim (hnot_lt hins₁ hlive₁ hins₂ hlive₂ hlt)
  · exact heq
  · exact False.elim (hnot_lt hins₂ hlive₂ hins₁ hlive₁ hgt)

end Lifetimes

/-! ### 2. Structural well-formedness and children of `hierarchy G α` -/

section HierarchyWF

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

def WF : Hierarchy G a → Prop
  | .leaf _ _ _ => True
  | .nonLeaf I _ p L R =>
      L.avail = p.core ∧ R.avail = p.core ∧
      (∃ heven : Even I.length, L.interval = I.leftHalf heven ∧ R.interval = I.rightHalf heven) ∧
      WF L ∧ WF R

lemma buildHierarchy_interval (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V) :
    (buildHierarchy G a j I hlen B).interval = I := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold buildHierarchy
    dsimp only
    split_ifs <;> rfl

lemma buildHierarchy_avail (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V) :
    (buildHierarchy G a j I hlen B).avail = B := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold buildHierarchy
    dsimp only
    split_ifs <;> rfl

lemma wf_buildHierarchy : ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V),
    WF (buildHierarchy G a j I hlen B) := by
  intro j
  induction j with
  | zero =>
    intro I hlen B
    trivial
  | succ k ih =>
    intro I hlen B
    unfold buildHierarchy
    dsimp only
    split_ifs with hcard
    · trivial
    · refine ⟨buildHierarchy_avail _ _ _ _, buildHierarchy_avail _ _ _ _, ?_, ih _ _ _, ih _ _ _⟩
      have heven : Even I.length := ⟨2 ^ k, by rw [hlen, pow_succ]; omega⟩
      refine ⟨heven, ?_, ?_⟩
      · rw [buildHierarchy_interval]
      · rw [buildHierarchy_interval]

lemma wf_hierarchy [Fintype V] : WF (hierarchy G a) :=
  wf_buildHierarchy _ _ _ _

lemma wf_subtree : ∀ (X : Hierarchy G a), WF X → ∀ (p : List HierarchyBranch)
    (hp : p ∈ X.nodePaths), WF (X.subtree p hp) := by
  intro X
  induction X with
  | leaf I B pe =>
    intro hX p hp
    cases p with
    | nil => exact hX
    | cons _ _ => simp [Hierarchy.nodePaths] at hp
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p hp
    cases p with
    | nil => exact hX
    | cons b q =>
      rcases hX with ⟨_, _, _, hL, hR⟩
      cases b with
      | left => exact ihL hL q _
      | right => exact ihR hR q _

lemma subtree_nil (X : Hierarchy G a) (hmem : [] ∈ X.nodePaths) : X.subtree [] hmem = X := by
  cases X <;> rfl

lemma children_spec : ∀ (X : Hierarchy G a) (n : X.Node) (h : n.IsNonLeaf),
    ∃ (I : Interval T) (B : Finset V) (pe : Peeling (intervalMultigraph G I) B (3 * a))
      (L R : Hierarchy G a),
      n.subtree = .nonLeaf I B pe L R ∧
      (n.leftChild h).subtree = L ∧ (n.rightChild h).subtree = R := by
  intro X
  induction X with
  | leaf I B pe =>
    intro n h
    rcases n with ⟨path, mem⟩
    cases path with
    | nil =>
      simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
        Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h
    | cons _ _ => simp [Hierarchy.nodePaths] at mem
  | nonLeaf I B pe L R ihL ihR =>
    intro n h
    rcases n with ⟨path, mem⟩
    cases path with
    | nil =>
      exact ⟨I, B, pe, L, R, rfl, subtree_nil L _, subtree_nil R _⟩
    | cons b q =>
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        exact ihL ⟨q, hq⟩ h
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        exact ihR ⟨q, hq⟩ h

lemma core_subset_avail (t : Hierarchy G a) : t.core ⊆ t.avail := by
  intro v hv
  simp only [Hierarchy.core, Peeling.core, Finset.mem_filter] at hv
  exact hv.1

lemma newVertices_eq {H : Hierarchy G a} (I : H.Node) :
    I.terminalVertices =
      I.core \ (I.leftChild?.elim ∅ Hierarchy.Node.core ∪
        I.rightChild?.elim ∅ Hierarchy.Node.core) := by
  by_cases hI : I.IsNonLeaf
  · obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
    have hL? : I.leftChild? = some (I.leftChild hI) := dif_pos hI
    have hR? : I.rightChild? = some (I.rightChild hI) := dif_pos hI
    rw [hL?, hR?]
    simp only [Option.elim_some, Hierarchy.Node.terminalVertices, Hierarchy.Node.core, hL, hR, hsub,
      Hierarchy.terminalVertices]
    rfl
  · have hL? : I.leftChild? = none := dif_neg hI
    have hR? : I.rightChild? = none := dif_neg hI
    rw [hL?, hR?]
    cases hsub : I.subtree with
    | leaf iv B pe =>
      simp only [Option.elim_none, Finset.union_empty, Finset.sdiff_empty,
        Hierarchy.Node.terminalVertices, Hierarchy.Node.core, hsub]
      rfl
    | nonLeaf iv B pe L R =>
      exfalso
      apply hI
      simp [Hierarchy.Node.IsNonLeaf, Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf, hsub]

lemma siblingOverlap_eq {H : Hierarchy G a} (I : H.Node) (hI : I.IsNonLeaf) :
    I.siblingOverlap =
      (I.leftChild?.elim ∅ Hierarchy.Node.core) ∩
        (I.rightChild?.elim ∅ Hierarchy.Node.core) := by
  obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
  have hL? : I.leftChild? = some (I.leftChild hI) := dif_pos hI
  have hR? : I.rightChild? = some (I.rightChild hI) := dif_pos hI
  rw [hL?, hR?]
  simp only [Option.elim_some, Hierarchy.Node.siblingOverlap, Hierarchy.Node.core, hL, hR, hsub,
    Hierarchy.siblingOverlap]

lemma newLifetimes_eq {H : Hierarchy G a} (I : H.Node) :
    I.terminalEdges =
      I.coreEdges \ (I.leftChild?.elim ∅ Hierarchy.Node.coreEdges ∪
        I.rightChild?.elim ∅ Hierarchy.Node.coreEdges) := by
  by_cases hI : I.IsNonLeaf
  · obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
    have hL? : I.leftChild? = some (I.leftChild hI) := dif_pos hI
    have hR? : I.rightChild? = some (I.rightChild hI) := dif_pos hI
    rw [hL?, hR?]
    simp only [Option.elim_some, Hierarchy.Node.terminalEdges, Hierarchy.Node.coreEdges, hL, hR, hsub,
      Hierarchy.terminalEdges]
  · have hL? : I.leftChild? = none := dif_neg hI
    have hR? : I.rightChild? = none := dif_neg hI
    rw [hL?, hR?]
    cases hsub : I.subtree with
    | leaf iv B pe =>
      simp [Option.elim_none, Hierarchy.Node.terminalEdges, Hierarchy.Node.coreEdges, hsub,
        Hierarchy.terminalEdges]
    | nonLeaf iv B pe L R =>
      exfalso
      apply hI
      simp [Hierarchy.Node.IsNonLeaf, Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf, hsub]

end HierarchyWF

/-! ### 3. Step 1 (Nested cores) and Step 2 (Nested core edges & midpoint overlap) -/

section CountingSteps

variable {V : Type} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

lemma mem_lifetimeSubmultigraph_edgeSet_iff {I : Interval T} {X : Set V} {s : Fin T} :
    s ∈ (intervalSubmultigraph G I X).edgeSet ↔
      ∃ u v, IsInsertionAt G s s(u, v) ∧ IsLiveIn G s I ∧ u ∈ X ∧ v ∈ X := by
  constructor
  · intro hs
    obtain ⟨u, v, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet hs
    exact ⟨u, v, hlink.1.1, hlink.1.2, hlink.2.1, hlink.2.2⟩
  · rintro ⟨u, v, hins, hlive, hu, hv⟩
    have hlink : (intervalSubmultigraph G I X).IsLink s u v := ⟨⟨hins, hlive⟩, hu, hv⟩
    exact hlink.edge_mem

lemma core_nested {H : Hierarchy G a} (hWF : WF H) (I : H.Node) (hI : I.IsNonLeaf) :
    (I.leftChild hI).core ∪ (I.rightChild hI).core ⊆ I.core := by
  obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
  have hwfI : WF I.subtree := wf_subtree H hWF I.path I.mem
  rw [hsub] at hwfI
  rcases hwfI with ⟨hLa, hRa, _, _, _⟩
  apply Finset.union_subset
  · simp only [Hierarchy.Node.core, hL, hsub]
    calc L.core ⊆ L.avail := core_subset_avail L
      _ = pe.core := hLa
  · simp only [Hierarchy.Node.core, hR, hsub]
    calc R.core ⊆ R.avail := core_subset_avail R
      _ = pe.core := hRa

lemma coreEdges_nested (hG : IsBoundedArboricityStream G a)
    {H : Hierarchy G a} (hWF : WF H) (I : H.Node) (hI : I.IsNonLeaf) :
    (I.leftChild hI).coreEdges ∪ (I.rightChild hI).coreEdges ⊆ I.coreEdges := by
  obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
  have hwfI : WF I.subtree := wf_subtree H hWF I.path I.mem
  rw [hsub] at hwfI
  rcases hwfI with ⟨hLa, hRa, ⟨heven, hLiv, hRiv⟩, _, _⟩
  have hL2 := (interval_multigraph_properties V T G a hG iv).2 heven
  have hLc : L.core ⊆ pe.core := hLa ▸ core_subset_avail L
  have hRc : R.core ⊆ pe.core := hRa ▸ core_subset_avail R
  apply Finset.union_subset
  · intro s hs
    simp only [Hierarchy.Node.coreEdges, hL, hsub, Hierarchy.coreEdges, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_lifetimeSubmultigraph_edgeSet_iff] at hs ⊢
    rcases hs with ⟨u, v, hins, hlive, hu, hv⟩
    have hliveI : IsLiveIn G s iv := by
      have hsL : s ∈ (intervalMultigraph G (iv.leftHalf heven)).edgeSet := by
        rw [← hLiv]
        exact hlive
      exact hL2.1 s (Or.inl hsL)
    exact ⟨u, v, hins, hliveI, hLc hu, hLc hv⟩
  · intro s hs
    simp only [Hierarchy.Node.coreEdges, hR, hsub, Hierarchy.coreEdges, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_lifetimeSubmultigraph_edgeSet_iff] at hs ⊢
    rcases hs with ⟨u, v, hins, hlive, hu, hv⟩
    have hliveI : IsLiveIn G s iv := by
      have hsR : s ∈ (intervalMultigraph G (iv.rightHalf heven)).edgeSet := by
        rw [← hRiv]
        exact hlive
      exact hL2.1 s (Or.inr hsR)
    exact ⟨u, v, hins, hliveI, hRc hu, hRc hv⟩

lemma overlap_coreEdges_le
    (hG : IsBoundedArboricityStream G a) {H : Hierarchy G a} (hWF : WF H)
    (I : H.Node) (hI : I.IsNonLeaf) :
    ((I.leftChild?.elim ∅ Hierarchy.Node.coreEdges) ∩
      (I.rightChild?.elim ∅ Hierarchy.Node.coreEdges)).card ≤
      a * I.siblingOverlap.card := by
  obtain ⟨iv, B, pe, L, R, hsub, hL, hR⟩ := children_spec H I hI
  have hwfI : WF I.subtree := wf_subtree H hWF I.path I.mem
  rw [hsub] at hwfI
  rcases hwfI with ⟨_, _, ⟨heven, hLiv, hRiv⟩, _, _⟩
  have hL2 := (interval_multigraph_properties V T G a hG iv).2 heven
  have hL? : I.leftChild? = some (I.leftChild hI) := dif_pos hI
  have hR? : I.rightChild? = some (I.rightChild hI) := dif_pos hI
  rw [hL?, hR?]
  simp only [Option.elim_some, Hierarchy.Node.coreEdges, Hierarchy.Node.siblingOverlap, hL, hR, hsub,
    Hierarchy.siblingOverlap]
  set S : Finset (Fin T) := L.coreEdges ∩ R.coreEdges
  set Y : Finset V := L.core ∩ R.core
  set m : ℕ := iv.midpoint
  set mFin : Fin (T + 1) := ⟨min m T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hS_prop : ∀ s ∈ S,
      ∃ e : Sym2 V, IsInsertionAt G s e ∧ IsLiveAt G s m ∧ (∀ v ∈ e, v ∈ Y) := by
    intro s hs
    rcases Finset.mem_inter.mp hs with ⟨hsL, hsR⟩
    simp only [Hierarchy.coreEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_lifetimeSubmultigraph_edgeSet_iff] at hsL hsR
    rcases hsL with ⟨u₁, v₁, hins₁, hliveL, hu₁, hv₁⟩
    rcases hsR with ⟨u₂, v₂, hins₂, hliveR, hu₂, hv₂⟩
    have heq : s(u₁, v₁) = s(u₂, v₂) := isInsertionAt_unique_edge hins₁ hins₂
    have hlive_m : IsLiveAt G s m := by
      apply hL2.2 s
      refine ⟨?_, ?_⟩
      · rw [← hLiv]; exact hliveL
      · rw [← hRiv]; exact hliveR
    refine ⟨s(u₁, v₁), hins₁, hlive_m, ?_⟩
    intro w hw
    apply Finset.mem_inter.mpr
    constructor
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hu₁
      · exact hv₁
    · rw [heq] at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hu₂
      · exact hv₂
  let edgeOf : {s : Fin T // s ∈ S} → Sym2 V := fun s => (hS_prop s.1 s.2).choose
  have hedge_ins : ∀ s : {s : Fin T // s ∈ S}, IsInsertionAt G s.1 (edgeOf s) :=
    fun s => (hS_prop s.1 s.2).choose_spec.1
  have hedge_live : ∀ s : {s : Fin T // s ∈ S}, IsLiveAt G s.1 m :=
    fun s => (hS_prop s.1 s.2).choose_spec.2.1
  have hedge_ends : ∀ s : {s : Fin T // s ∈ S}, ∀ v ∈ edgeOf s, v ∈ Y :=
    fun s => (hS_prop s.1 s.2).choose_spec.2.2
  have hinj : Set.InjOn edgeOf (S.attach : Set {s : Fin T // s ∈ S}) := by
    intro s₁ _ s₂ _ heq
    apply Subtype.ext
    exact isLiveAt_unique_of_edge hG.toIsUpdateStream (hedge_ins s₁) (hedge_live s₁)
      (heq ▸ hedge_ins s₂) (hedge_live s₂)
  have hcard_le : S.card ≤ ((G mFin).induce (Y : Set V)).edgeFinset.card := by
    rw [← Finset.card_attach, ← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G mFin) Y]
    refine Finset.card_le_card_of_injOn edgeOf ?_ hinj
    intro s _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact mem_edgeSet_of_isLiveAt hG.toIsUpdateStream (hedge_ins s) (hedge_live s)
    · intro v hv
      exact hedge_ends s v (Sym2.mem_toFinset.mp hv)
  have hncard : ((G mFin).induce (Y : Set V)).edgeFinset.card =
      ((G mFin).induce (Y : Set V)).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  calc S.card ≤ ((G mFin).induce (Y : Set V)).edgeFinset.card := hcard_le
    _ = ((G mFin).induce (Y : Set V)).edgeSet.ncard := hncard
    _ ≤ a * Y.card := (arboricity_edge_bound V).2 T G a hG mFin Y

/-! ### 4. Step 3 (Node-level double counting: `3 * a * |X_I| ≤ 2 * |N_I|`) -/

lemma lifetime_induce_not_loop {I : Interval T} {X : Set V} :
    ∀ (s : Fin T) (u : V), ¬ ((intervalMultigraph G I).induce X).IsLink s u u := by
  intro s u h
  exact h.1.1.1 (Sym2.mk_isDiag_iff.mpr rfl)

lemma node_double_count (t : Hierarchy G a) :
    3 * a * t.terminalVertices.card ≤ 2 * t.terminalEdges.card := by
  set M := (intervalMultigraph G t.interval).induce (t.core : Set V)
  let r : V → Fin T → Prop := fun v s => M.Inc s v
  have hv_core : ∀ v ∈ t.terminalVertices, v ∈ t.core := by
    intro v hv
    cases t with
    | leaf iv B pe => exact hv
    | nonLeaf iv B pe L R =>
      simp only [Hierarchy.terminalVertices, Finset.mem_sdiff] at hv
      exact hv.1
  have hinc_mem_N : ∀ v ∈ t.terminalVertices, ∀ s : Fin T, M.Inc s v → s ∈ t.terminalEdges := by
    intro v hv s hs
    obtain ⟨w, hlink⟩ := hs
    have hins_s : IsInsertionAt G s s(v, w) := hlink.1.1
    have hs_core : s ∈ t.coreEdges :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlink.edge_mem⟩
    cases t with
    | leaf iv B pe => exact hs_core
    | nonLeaf iv B pe L R =>
      simp only [Hierarchy.terminalVertices, Finset.mem_sdiff, Finset.mem_union] at hv
      simp only [Hierarchy.terminalEdges, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨hs_core, ?_⟩
      rintro (hsL | hsR)
      · simp only [Hierarchy.coreEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_lifetimeSubmultigraph_edgeSet_iff] at hsL
        rcases hsL with ⟨x, y, hinsL, _, hx, hy⟩
        have heq : s(v, w) = s(x, y) := isInsertionAt_unique_edge hins_s hinsL
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hv.2 (Or.inl hx)
        · exact hv.2 (Or.inl hy)
      · simp only [Hierarchy.coreEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_lifetimeSubmultigraph_edgeSet_iff] at hsR
        rcases hsR with ⟨x, y, hinsR, _, hx, hy⟩
        have heq : s(v, w) = s(x, y) := isInsertionAt_unique_edge hins_s hinsR
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hv.2 (Or.inr hx)
        · exact hv.2 (Or.inr hy)
  have h1 : ∀ v ∈ t.terminalVertices, 3 * a ≤ (t.terminalEdges.bipartiteAbove r v).card := by
    intro v hv
    have hvc : v ∈ t.core := hv_core v hv
    simp only [Hierarchy.core, Peeling.core, Finset.mem_filter] at hvc
    have hdeg := t.peeling.core_deg_gt v hvc.1 hvc.2
    have hset : ((t.avail : Set V) \ {u : V | u ∈ t.peeling.order}) = (t.core : Set V) := by
      ext u
      simp [Hierarchy.core, Peeling.core]
    rw [hset] at hdeg
    unfold multigraphDegree at hdeg
    have hloop0 : (Finset.univ.filter (fun s : Fin T => M.IsLoopAt s v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      exact lifetime_induce_not_loop s v hs
    change 3 * a < (Finset.univ.filter (fun s : Fin T => M.Inc s v)).card +
      (Finset.univ.filter (fun s : Fin T => M.IsLoopAt s v)).card at hdeg
    rw [hloop0, add_zero] at hdeg
    refine Nat.le_of_lt (lt_of_lt_of_le hdeg ?_)
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.bipartiteAbove, Finset.mem_filter, r]
    exact ⟨hinc_mem_N v hv s hs, hs⟩
  have h2 : ∀ s ∈ t.terminalEdges, (t.terminalVertices.bipartiteBelow r s).card ≤ 2 := by
    intro s hs
    have hs_core : s ∈ t.coreEdges := by
      cases t with
      | leaf _ _ _ => exact hs
      | nonLeaf _ _ _ _ _ => exact (Finset.mem_sdiff.mp hs).1
    have hs_mem : s ∈ M.edgeSet := (Finset.mem_filter.mp hs_core).2
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet hs_mem
    calc (t.terminalVertices.bipartiteBelow r s).card
        ≤ ({x, y} : Finset V).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.bipartiteBelow, Finset.mem_filter, r] at hv
          rcases hv.2.eq_or_eq_of_isLink hxy with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two
  have h := Finset.card_mul_le_card_mul r h1 h2
  linarith

end CountingSteps

end TreeCountingInternal

/-- Lemma 6 (Overlaps and terminal core edges) (Section 3): summed over all intervals in the
peeling hierarchy, `∑_{I non-leaf} α |Y_I| ≤ 2 T` and `∑_I |N_I| ≤ 3 T`. -/
theorem overlaps_and_terminal_edges :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      (∑ I ∈ (hierarchy G α).nonLeafNodes, α * I.siblingOverlap.card) ≤ 2 * T ∧
        (∑ I ∈ (hierarchy G α).nodes, I.terminalEdges.card) ≤ 3 * T := by
  intro V _ T G a hG
  classical
  set H := hierarchy G a
  have hWF : TreeCountingInternal.WF H := TreeCountingInternal.wf_hierarchy
  set x : ℕ := ∑ I ∈ H.nodes, I.terminalVertices.card
  set y : ℕ := ∑ I ∈ H.nonLeafNodes, I.siblingOverlap.card
  set N : ℕ := ∑ I ∈ H.nodes, I.terminalEdges.card
  -- Step 1: y ≤ x from nested cores C_I.
  have hcount_P := nested_tree_counting V T G a H V (fun I => I.core)
    (TreeCountingInternal.core_nested hWF)
  dsimp only at hcount_P
  have hx_eq : x = ∑ I ∈ H.nodes,
      (I.core \ (I.leftChild?.elim ∅ Hierarchy.Node.core ∪
        I.rightChild?.elim ∅ Hierarchy.Node.core)).card := by
    apply Finset.sum_congr rfl
    intro I _
    rw [TreeCountingInternal.newVertices_eq]
  have hy_eq : y = ∑ I ∈ H.nonLeafNodes,
      ((I.leftChild?.elim ∅ Hierarchy.Node.core) ∩
        (I.rightChild?.elim ∅ Hierarchy.Node.core)).card := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [TreeCountingInternal.siblingOverlap_eq I (Finset.mem_filter.mp hI).2]
  have hyx : y ≤ x := by
    rw [hx_eq, hcount_P, ← hy_eq]
    exact Nat.le_add_left _ _
  -- Step 2: N ≤ T + a * y from nested core edges E_I and midpoint overlap bound.
  have hcount_E := nested_tree_counting V T G a H (Fin T) (fun I => I.coreEdges)
    (TreeCountingInternal.coreEdges_nested hG hWF)
  dsimp only at hcount_E
  have hN_eq : N = ∑ I ∈ H.nodes,
      (I.coreEdges \ (I.leftChild?.elim ∅ Hierarchy.Node.coreEdges ∪
        I.rightChild?.elim ∅ Hierarchy.Node.coreEdges)).card := by
    apply Finset.sum_congr rfl
    intro I _
    rw [TreeCountingInternal.newLifetimes_eq]
  have hEroot_le : H.rootNode.coreEdges.card ≤ T := by
    simpa [Fintype.card_fin] using (Finset.card_le_univ H.rootNode.coreEdges)
  have hoverlap_sum :
      (∑ I ∈ H.nonLeafNodes,
        ((I.leftChild?.elim ∅ Hierarchy.Node.coreEdges) ∩
          (I.rightChild?.elim ∅ Hierarchy.Node.coreEdges)).card) ≤
        a * y := by
    calc (∑ I ∈ H.nonLeafNodes,
          ((I.leftChild?.elim ∅ Hierarchy.Node.coreEdges) ∩
            (I.rightChild?.elim ∅ Hierarchy.Node.coreEdges)).card)
        ≤ ∑ I ∈ H.nonLeafNodes, a * I.siblingOverlap.card := by
          apply Finset.sum_le_sum
          intro I hI
          exact TreeCountingInternal.overlap_coreEdges_le hG hWF I
            (Finset.mem_filter.mp hI).2
      _ = a * y := (Finset.mul_sum H.nonLeafNodes (fun I => I.siblingOverlap.card) a).symm
  have hN_le : N ≤ T + a * y := by
    rw [hN_eq, hcount_E]
    exact Nat.add_le_add hEroot_le hoverlap_sum
  -- Step 3: 3 * a * x ≤ 2 * N from node-level double counting.
  have h3ax_le : 3 * a * x ≤ 2 * N := by
    calc 3 * a * x
        = ∑ I ∈ H.nodes, 3 * a * I.terminalVertices.card :=
          Finset.mul_sum H.nodes (fun I => I.terminalVertices.card) (3 * a)
      _ ≤ ∑ I ∈ H.nodes, 2 * I.terminalEdges.card := by
          apply Finset.sum_le_sum
          intro I _
          exact TreeCountingInternal.node_double_count I.subtree
      _ = 2 * N := (Finset.mul_sum H.nodes (fun I => I.terminalEdges.card) 2).symm
  -- Step 4: Pure Nat arithmetic.
  have hay_le_ax : a * y ≤ a * x := Nat.mul_le_mul_left a hyx
  have hsum_ay : (∑ I ∈ H.nonLeafNodes, a * I.siblingOverlap.card) = a * y :=
    (Finset.mul_sum H.nonLeafNodes (fun I => I.siblingOverlap.card) a).symm
  rw [hsum_ay]
  have h3ax : 3 * (a * x) ≤ 2 * N := by linarith
  constructor <;> omega

end DynamicOrientation
