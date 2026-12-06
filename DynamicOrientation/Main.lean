import Mathlib
import DynamicOrientation.CoreSize
import DynamicOrientation.EntryBounds
set_option autoImplicit false

/-! # Offline Orientation Flip Bound (Proposition 3)

Combines the sweep correctness (Lemma 8), repair-path length distribution (Lemma 9), entry bounds
(Lemma 10), and total core size bound (Lemma 7) to prove Proposition 3: the existence of an offline
sequence `O_0, ..., O_T` of `4α`-orientations with at most `T (118 + 23 ⌈log_1.3333333333333333 H⌉)` flips,
and hence `O(T (1 + log₂ H))` flips (Section 4.4). -/

namespace DynamicOrientation

namespace MainInternal

/-! ### Step 1: Properties of `visitNode` and `runSweep` -/

lemma orientation_cast_rfl {V : Type*} {G : SimpleGraph V} (h : G = G) (O : Orientation G) :
    O.cast h = O := by
  rfl

lemma child_size_lt {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    ∀ (H : Hierarchy G a) (n : H.Node) (h : n.IsNonLeaf),
      (H.leftChild n h).subtree.size < n.subtree.size ∧
      (H.rightChild n h).subtree.size < n.subtree.size := by
  intro H
  induction H with
  | leaf I B p =>
    intro n h
    rcases n with ⟨path, mem⟩
    cases path with
    | nil =>
      simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
        Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h
    | cons _ _ =>
      simp [Hierarchy.nodePaths] at mem
  | nonLeaf I B p L R ihL ihR =>
    intro n h
    rcases n with ⟨path, mem⟩
    cases path with
    | nil =>
      have hsub_nil : ∀ (T' : Hierarchy G a) (hmem : [] ∈ T'.nodePaths),
          T'.subtree [] hmem = T' := fun T' _ => by cases T' <;> rfl
      have hLsub :
          ((Hierarchy.nonLeaf I B p L R).leftChild ⟨[], mem⟩ h).subtree = L := by
        change L.subtree [] _ = L
        exact hsub_nil L _
      have hRsub :
          ((Hierarchy.nonLeaf I B p L R).rightChild ⟨[], mem⟩ h).subtree = R := by
        change R.subtree [] _ = R
        exact hsub_nil R _
      have hNsub :
          (⟨[], mem⟩ : (Hierarchy.nonLeaf I B p L R).Node).subtree =
            Hierarchy.nonLeaf I B p L R := rfl
      rw [hLsub, hRsub, hNsub]
      dsimp [Hierarchy.size]
      omega
    | cons b q =>
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        exact ihL ⟨q, hq⟩ h
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        exact ihR ⟨q, hq⟩ h

lemma leaf_prefix_eq {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    ∀ (H : Hierarchy G a) (n K : H.Node),
      ¬n.IsNonLeaf → n.path <+: K.path → K = n := by
  intro H
  induction H with
  | leaf I B p =>
    intro n K _ _
    rcases n with ⟨pn, mn⟩
    rcases K with ⟨pk, mk⟩
    have hpn : pn = [] := by simpa [Hierarchy.nodePaths] using mn
    have hpk : pk = [] := by simpa [Hierarchy.nodePaths] using mk
    cases hpn
    cases hpk
    rfl
  | nonLeaf I B p L R ihL ihR =>
    intro n K hnotInt hpre
    rcases n with ⟨pn, mn⟩
    rcases K with ⟨pk, mk⟩
    cases pn with
    | nil =>
      exfalso
      exact hnotInt rfl
    | cons b q =>
      rcases hpre with ⟨rest, hpk⟩
      dsimp only at hpk
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using mn
        have hpk' : q ++ rest ∈ L.nodePaths := by
          rw [← hpk] at mk
          simpa [Hierarchy.nodePaths] using mk
        have heq := ihL ⟨q, hq⟩ ⟨q ++ rest, hpk'⟩ hnotInt ⟨rest, rfl⟩
        have hpath : q ++ rest = q := congrArg Hierarchy.Node.path heq
        simp only [Hierarchy.Node.mk.injEq]
        rw [← hpk, List.cons_append, hpath]
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using mn
        have hpk' : q ++ rest ∈ R.nodePaths := by
          rw [← hpk] at mk
          simpa [Hierarchy.nodePaths] using mk
        have heq := ihR ⟨q, hq⟩ ⟨q ++ rest, hpk'⟩ hnotInt ⟨rest, rfl⟩
        have hpath : q ++ rest = q := congrArg Hierarchy.Node.path heq
        simp only [Hierarchy.Node.mk.injEq]
        rw [← hpk, List.cons_append, hpath]

lemma visitNode_plan_and_afterStep1 {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (hAligned : H.IsAligned)
    (choosePlan : ValidOrientChooser H)
    (arb : UnreservedDirChooser G) :
    ∀ (m : ℕ) (n : H.Node), n.subtree.size = m →
      ∀ (O_in : Orientation (extendedSeq G n.interval.leftFin))
        (ancPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
        (K : H.Node) (hpre : n.path <+: K.path),
        (visitNode hAligned choosePlan arb n O_in ancPlans).reservedOrient K hpre =
          choosePlan K ((visitNode hAligned choosePlan arb n O_in ancPlans).entryOrient K hpre) ∧
        (visitNode hAligned choosePlan arb n O_in ancPlans).afterStep1 K hpre =
          K.step1Orient ((visitNode hAligned choosePlan arb n O_in ancPlans).entryOrient K hpre)
            ((visitNode hAligned choosePlan arb n O_in ancPlans).reservedOrient K hpre) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hsz O_in ancPlans K hpre
    rw [visitNode]
    dsimp only
    split_ifs with h
    · have hlt := child_size_lt H n h
      by_cases hEq : K = n
      · subst hEq
        simp only [dif_pos rfl]
        exact ⟨rfl, rfl⟩
      · by_cases hL : (n.leftChild h).path <+: K.path
        · simp only [dif_neg hEq, dif_pos hL]
          exact ih _ (hsz ▸ hlt.1) (n.leftChild h) rfl _ _ K hL
        · simp only [dif_neg hEq, dif_neg hL]
          exact ih _ (hsz ▸ hlt.2) (n.rightChild h) rfl _ _ K _
    · have hEq : K = n := leaf_prefix_eq H n K h hpre
      subst hEq
      exact ⟨rfl, rfl⟩

lemma runSweep_plan_eq {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ)
    (choosePlan : ValidOrientChooser (hierarchy G a))
    (arb : UnreservedDirChooser G)
    (I : (hierarchy G a).Node) :
    (runSweep G a choosePlan arb).reservedOrient I =
      choosePlan I ((runSweep G a choosePlan arb).entryOrient I) := by
  unfold runSweep
  dsimp only
  exact (visitNode_plan_and_afterStep1 _ choosePlan arb _ _ rfl _ _ I List.nil_prefix).1

lemma runSweep_afterStep1_eq {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ)
    (choosePlan : ValidOrientChooser (hierarchy G a))
    (arb : UnreservedDirChooser G)
    (I : (hierarchy G a).Node) :
    (runSweep G a choosePlan arb).afterStep1 I =
      I.step1Orient ((runSweep G a choosePlan arb).entryOrient I)
        ((runSweep G a choosePlan arb).reservedOrient I) := by
  unfold runSweep
  dsimp only
  exact (visitNode_plan_and_afterStep1 _ choosePlan arb _ _ rfl _ _ I List.nil_prefix).2

/-! ### Step 2: Eq. (4) — bounding `step1FlipCount` by forced crossing edges and repair paths -/

lemma isInsertionAt_unique {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    {s : Fin T} {e₁ e₂ : Sym2 V}
    (h1 : IsInsertionAt G s e₁) (h2 : IsInsertionAt G s e₂) : e₁ = e₂ := by
  have hmem : e₁ ∈ (G s.succ).edgeSet := by
    rw [h1.2.2]
    exact Set.mem_insert _ _
  rw [h2.2.2] at hmem
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact h
  · exact False.elim (h1.2.1 h)

lemma liveReservedLifetime_some_spec {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {e : Sym2 V} {r : t.reservedMultigraph.edgeSet}
    (hres : t.liveReservedEdge e = some r) :
    IsLiveAt G r.1 t.interval.left ∧ IsInsertionAt G r.1 e := by
  unfold Hierarchy.liveReservedEdge at hres
  split_ifs at hres with hex
  · cases hres
    exact ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩

lemma repairOrientAfter_unchanged_of_not_mem {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π₀ : GraphOrientation t.reservedMultigraph)
    (r : t.reservedMultigraph.edgeSet) :
    ∀ k : ℕ, (∀ i < k, r ∉ t.repairPathAt π₀ i) →
      (t.repairOrientAfter π₀ k).tail r = π₀.tail r ∧
      (t.repairOrientAfter π₀ k).head r = π₀.head r := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hnot
    have hk := ih (fun i hi => hnot i (Nat.lt_succ_of_lt hi))
    have hrk : r ∉ t.repairPathAt π₀ k := hnot k (Nat.lt_succ_self k)
    have hstep : t.repairOrientAfter π₀ (k + 1) =
        (t.repairOrientAfter π₀ k).flipEdges (t.repairPathAt π₀ k) := by
      simp [Hierarchy.repairOrientAfter, Hierarchy.repairStep, Hierarchy.repairPathAt,
        Function.iterate_succ_apply']
    rw [hstep]
    simp [GraphOrientation.flipEdges, hrk, hk.1, hk.2]

lemma repairPlan_unchanged_of_not_mem_flatten {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (r : t.reservedMultigraph.edgeSet)
    (hnot : r ∉ (t.repairPaths O).flatten) :
    (t.repairOrient O).tail r = (t.initialOrientation O).tail r ∧
    (t.repairOrient O).head r = (t.initialOrientation O).head r := by
  apply repairOrientAfter_unchanged_of_not_mem
  intro i hi hmem
  apply hnot
  rw [List.mem_flatten]
  refine ⟨t.repairPathAt (t.initialOrientation O) i, ?_, hmem⟩
  unfold Hierarchy.repairPaths
  rw [List.mem_map]
  exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩

lemma reservedMultigraph_isLink_ne {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {s : Fin T} {u v : V} (hlink : t.reservedMultigraph.IsLink s u v) : u ≠ v := by
  have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink s u v ∧
      s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
    simpa [Hierarchy.reservedMultigraph] using hlink
  have hind : (intervalMultigraph G t.interval).IsLink s u v ∧
      u ∈ (t.avail : Set V) ∧ v ∈ (t.avail : Set V) := by
    simpa [intervalSubmultigraph] using hdel.1
  intro hEq
  exact hind.1.1.1 (by simpa [hEq])

lemma reservedMultigraph_isLink_eq_or_swap {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {s : Fin T} {x y u v : V}
    (h1 : t.reservedMultigraph.IsLink s x y)
    (h2 : t.reservedMultigraph.IsLink s u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hxy : x ≠ y := reservedMultigraph_isLink_ne h1
  have hx := t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink h1 h2
  have hy := t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink h1.symm h2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hxy rfl)

lemma step1_changed_edge_mem_forced_or_repair {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (e : Sym2 V)
    (hchg : HasOppositeDirection O (t.step1Orient O (t.repairOrient O)) e) :
    ∃ r : t.reservedMultigraph.edgeSet,
      t.liveReservedEdge e = some r ∧
      (r.1 ∈ t.forcedCrossingEdges O ∨ r ∈ (t.repairPaths O).flatten) := by
  rcases hchg with ⟨u, v, rfl, huv, hvu⟩
  unfold Hierarchy.step1Orient at hvu
  dsimp only at hvu
  rcases hvu with ⟨hadj_vu, hmatch⟩
  rw [Sym2.eq_swap (a := v) (b := u)] at hmatch
  cases hres : t.liveReservedEdge s(u, v) with
  | none =>
    rw [hres] at hmatch
    exact False.elim (O.asymm huv hmatch)
  | some r =>
    rw [hres] at hmatch
    rcases hmatch with ⟨hπ_tail, hπ_head⟩
    obtain ⟨hlive, _⟩ := liveReservedLifetime_some_spec hres
    refine ⟨r, rfl, ?_⟩
    by_cases hmem : r ∈ (t.repairPaths O).flatten
    · exact Or.inr hmem
    · left
      have h0 := repairPlan_unchanged_of_not_mem_flatten t O r hmem
      have h0_tail : (t.initialOrientation O).tail r = v := h0.1.symm.trans hπ_tail
      have h0_head : (t.initialOrientation O).head r = u := h0.2.symm.trans hπ_head
      have hlink_vu : t.reservedMultigraph.IsLink r.1 v u := by
        simpa [hπ_tail, hπ_head] using (t.repairOrient O).isLink r
      have hne_vu : v ≠ u := hadj_vu.ne
      by_cases hins_peeled : t.IsInsidePeeled r.1
      · exfalso
        have hP := reservedMultigraph_isLink_eq_or_swap (t.peelingOrientation.isLink r) hlink_vu
        unfold Hierarchy.initialOrientation at h0_tail
        dsimp only at h0_tail
        rw [if_pos ⟨hins_peeled, hlive⟩] at h0_tail
        rcases hP with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh, if_pos huv] at h0_tail
          exact hne_vu h0_tail.symm
        · rw [ht, hh, if_neg (O.asymm huv)] at h0_tail
          exact hne_vu h0_tail.symm
      · unfold Hierarchy.initialOrientation at h0_tail h0_head
        dsimp only at h0_tail h0_head
        rw [if_neg (fun h => hins_peeled h.1)] at h0_tail h0_head
        have hrem : t.peeling.RemovedBefore v u := by
          have h := (t.peelingEndpoints r).2.2
          change t.peeling.RemovedBefore (t.peelingOrientation.tail r) (t.peelingOrientation.head r) at h
          rwa [h0_tail, h0_head] at h
        rcases hrem with ⟨hvB, huB, ⟨hv_ord, hu_not⟩ | ⟨i, j, hi, hj, _, hiu, hjv⟩⟩
        · have hv_peeled : v ∈ t.peeled := by
            simp [Hierarchy.peeled, Peeling.peeled, hvB, hv_ord]
          have hu_core : u ∈ t.core := by
            simp [Hierarchy.core, Peeling.core, huB, hu_not]
          simp only [Hierarchy.forcedCrossingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨v, u, hlink_vu, hv_peeled, hu_core⟩, hlive,
            u, v, hlink_vu.symm, hu_core, hv_peeled, huv⟩
        · exfalso
          apply hins_peeled
          have hv_peeled : v ∈ t.peeled := by
            simp [Hierarchy.peeled, Peeling.peeled, hvB, hiu ▸ List.getElem_mem hi]
          have hu_peeled : u ∈ t.peeled := by
            simp [Hierarchy.peeled, Peeling.peeled, huB, hjv ▸ List.getElem_mem hj]
          exact ⟨v, u, hlink_vu, hv_peeled, hu_peeled⟩

lemma step1FlipCount_le {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (hT : 1 ≤ T)
    (I : (hierarchy G a).Node) :
    (repairSweep G a).step1FlipCount I ≤
      (repairSweep G a).forcedCrossingCount I +
        (((repairSweep G a).repairPaths I).map List.length).sum := by
  classical
  let S := repairSweep G a
  let O := S.entryOrient I
  have hplan : S.reservedOrient I = I.repairOrient O :=
    runSweep_plan_eq G a (repairOrientChooser (hierarchy G a)) (defaultUnreservedDirChooser G) I
  have hafter : S.afterStep1 I = I.step1Orient O (I.repairOrient O) := by
    rw [← hplan]
    exact runSweep_afterStep1_eq G a (repairOrientChooser (hierarchy G a))
      (defaultUnreservedDirChooser G) I
  let C := S.step1ChangedEdges I
  let A := C.filter (fun e => ∃ r, I.liveReservedEdge e = some r ∧ r.1 ∈ I.forcedCrossingEdges O)
  let B := C.filter (fun e => ∃ r, I.liveReservedEdge e = some r ∧ r ∈ (I.repairPaths O).flatten)
  have hsub : C ⊆ A ∪ B := by
    intro e he
    have hchg : HasOppositeDirection O (I.step1Orient O (I.repairOrient O)) e := by
      have h := (Finset.mem_filter.mp he).2
      simpa [S, O, hafter] using h
    obtain ⟨r, hres, hfor | hrep⟩ := step1_changed_edge_mem_forced_or_repair I.subtree O e hchg
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨he, ⟨r, hres, hfor⟩⟩)
    · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨he, ⟨r, hres, hrep⟩⟩)
  let f : Sym2 V → Fin T := fun e =>
    match I.liveReservedEdge e with
    | some r => r.1
    | none => ⟨0, hT⟩
  have hf_inj : ∀ e₁ e₂ : Sym2 V,
      (∃ r₁, I.liveReservedEdge e₁ = some r₁) →
      (∃ r₂, I.liveReservedEdge e₂ = some r₂) →
      f e₁ = f e₂ → e₁ = e₂ := by
    rintro e₁ e₂ ⟨r₁, h1⟩ ⟨r₂, h2⟩ heq
    have hval : r₁.1 = r₂.1 := by simpa [f, h1, h2] using heq
    have hins1 := (liveReservedLifetime_some_spec h1).2
    have hins2 := (liveReservedLifetime_some_spec h2).2
    rw [hval] at hins1
    exact isInsertionAt_unique hins1 hins2
  have hA_le : A.card ≤ (I.forcedCrossingEdges O).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨r, hres, hfor⟩
      simpa [f, hres] using hfor
    · intro e₁ he₁ e₂ he₂ heq
      rcases (Finset.mem_filter.mp he₁).2 with ⟨r₁, h1, _⟩
      rcases (Finset.mem_filter.mp he₂).2 with ⟨r₂, h2, _⟩
      exact hf_inj e₁ e₂ ⟨r₁, h1⟩ ⟨r₂, h2⟩ heq
  have hB_le : B.card ≤ ((I.repairPaths O).map List.length).sum := by
    let Tset : Finset (Fin T) := (((I.repairPaths O).flatten).map Subtype.val).toFinset
    have hB_Tset : B.card ≤ Tset.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨r, hres, hrep⟩
        change f e ∈ (((I.repairPaths O).flatten).map Subtype.val).toFinset
        rw [List.mem_toFinset, List.mem_map]
        simp only [f, hres]
        exact ⟨r, hrep, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        rcases (Finset.mem_filter.mp he₁).2 with ⟨r₁, h1, _⟩
        rcases (Finset.mem_filter.mp he₂).2 with ⟨r₂, h2, _⟩
        exact hf_inj e₁ e₂ ⟨r₁, h1⟩ ⟨r₂, h2⟩ heq
    calc B.card
        ≤ Tset.card := hB_Tset
      _ ≤ (((I.repairPaths O).flatten).map Subtype.val).length := List.toFinset_card_le _
      _ = ((I.repairPaths O).flatten).length := List.length_map _
      _ = ((I.repairPaths O).map List.length).sum := List.length_flatten
  calc (repairSweep G a).step1FlipCount I
      = C.card := rfl
    _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ (I.forcedCrossingEdges O).card + ((I.repairPaths O).map List.length).sum :=
        Nat.add_le_add hA_le hB_le
    _ = (repairSweep G a).forcedCrossingCount I +
          (((repairSweep G a).repairPaths I).map List.length).sum := rfl

/-! ### Step 3: Double counting path lengths and geometric sum -/

lemma list_sum_eq_sum_countP :
    ∀ (L : List ℕ) (M : ℕ), (∀ m ∈ L, m ≤ M) →
      L.sum = ∑ h ∈ Finset.range M, L.countP (fun m => decide (h < m)) := by
  intro L
  induction L with
  | nil =>
    intro M _
    simp
  | cons x xs ih =>
    intro M hM
    have hx : x ≤ M := hM x (List.mem_cons_self ..)
    have hxs : ∀ m ∈ xs, m ≤ M := fun m hm => hM m (List.mem_cons_of_mem x hm)
    have hfilter : (Finset.range M).filter (fun h => h < x) = Finset.range x := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hx_sum : x = ∑ h ∈ Finset.range M, if h < x then 1 else 0 := by
      calc x
          = (Finset.range x).card := (Finset.card_range x).symm
        _ = ((Finset.range M).filter (fun h => h < x)).card := by rw [hfilter]
        _ = ∑ h ∈ Finset.range M, if h < x then 1 else 0 := Finset.card_filter _ _
    have hstep : ∀ h : ℕ,
        (x :: xs).countP (fun m => decide (h < m)) =
          (if h < x then 1 else 0) + xs.countP (fun m => decide (h < m)) := by
      intro h
      simp only [List.countP_cons, decide_eq_true_eq]
      split_ifs <;> omega
    simp only [List.sum_cons, hstep, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx_sum (ih M hxs)

lemma geom_sum_three_fourths (N : ℕ) :
    ∑ i ∈ Finset.range N, (3 / 4 : ℝ) ^ i = 4 * (1 - (3 / 4 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma geom_sum_three_fourths_le_four (N : ℕ) :
    ∑ i ∈ Finset.range N, (3 / 4 : ℝ) ^ i ≤ 4 := by
  rw [geom_sum_three_fourths]
  have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
  linarith

/-! ### Step 4: Hierarchy invariants — child availability, peeled-to-core bound, and root excess -/

def hasChildAvail {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Prop
  | .leaf _ _ _ => True
  | .nonLeaf _ _ p L R =>
      L.avail = p.core ∧ R.avail = p.core ∧ hasChildAvail L ∧ hasChildAvail R

lemma buildHierarchy_invariants {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V),
      (buildHierarchy G a j I hlen B).interval = I ∧
      (buildHierarchy G a j I hlen B).avail = B ∧
      hasChildAvail (buildHierarchy G a j I hlen B) := by
  intro j
  induction j with
  | zero =>
    intro I hlen B
    exact ⟨rfl, rfl, trivial⟩
  | succ k ih =>
    intro I hlen B
    unfold buildHierarchy
    dsimp only
    split_ifs with hcard
    · exact ⟨rfl, rfl, trivial⟩
    · exact ⟨rfl, rfl, (ih _ _ _).2.1, (ih _ _ _).2.1, (ih _ _ _).2.2, (ih _ _ _).2.2⟩

lemma hierarchy_hasChildAvail {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    hasChildAvail (hierarchy G a) :=
  (buildHierarchy_invariants G a (Nat.clog 2 T) (Interval.full T) _ Finset.univ).2.2

lemma hierarchy_interval {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    (hierarchy G a).interval = Interval.full T :=
  (buildHierarchy_invariants G a (Nat.clog 2 T) (Interval.full T) _ Finset.univ).1

lemma root_subtree_eq {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : t.rootNode.subtree = t := by
  cases t <;> rfl

lemma peeled_card_le_avail_card {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : t.peeled.card ≤ t.avail.card := by
  classical
  unfold Hierarchy.peeled Peeling.peeled
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma mem_nodes_iff {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (n : t.Node) : n ∈ t.nodes := by
  unfold Hierarchy.nodes
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  exact ⟨⟨n.path, n.mem⟩, rfl⟩

scoped instance instDecidableEqHierarchyNode {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} : DecidableEq H.Node :=
  fun x y => decidable_of_iff (x.path = y.path)
    ⟨fun h => by cases x; cases y; cases h; rfl, fun h => by rw [h]⟩

lemma sum_peeled_nonroot_le {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    ∀ (t : Hierarchy G a), hasChildAvail t →
      ∑ I ∈ t.nodes.erase t.rootNode, I.peeled.card ≤
        2 * ∑ J ∈ t.nonLeafNodes, J.core.card := by
  intro t
  induction t with
  | leaf I B p =>
    intro _
    have hempty : (Hierarchy.leaf I B p).nodes.erase (Hierarchy.leaf I B p).rootNode = ∅ := by
      ext n
      simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hne _
      apply hne
      rcases n with ⟨path, mem⟩
      have hp : path = [] := by simpa [Hierarchy.nodePaths] using mem
      subst hp
      rfl
    rw [hempty]
    simp
  | nonLeaf I B p L R ihL ihR =>
    rintro ⟨hLa, hRa, hLha, hRha⟩
    let t := Hierarchy.nonLeaf I B p L R
    let liftL : L.Node ↪ t.Node :=
      ⟨fun n => ⟨.left :: n.path, by simp [t, Hierarchy.nodePaths, n.mem]⟩,
        fun n₁ n₂ h => by
          rcases n₁ with ⟨p₁, m₁⟩
          rcases n₂ with ⟨p₂, m₂⟩
          have hp : HierarchyBranch.left :: p₁ = HierarchyBranch.left :: p₂ :=
            congrArg Hierarchy.Node.path h
          injection hp with _ hp'
          subst hp'
          rfl⟩
    let liftR : R.Node ↪ t.Node :=
      ⟨fun n => ⟨.right :: n.path, by simp [t, Hierarchy.nodePaths, n.mem]⟩,
        fun n₁ n₂ h => by
          rcases n₁ with ⟨p₁, m₁⟩
          rcases n₂ with ⟨p₂, m₂⟩
          have hp : HierarchyBranch.right :: p₁ = HierarchyBranch.right :: p₂ :=
            congrArg Hierarchy.Node.path h
          injection hp with _ hp'
          subst hp'
          rfl⟩
    have hdisj_all : Disjoint (L.nodes.map liftL) (R.nodes.map liftR) := by
      rw [Finset.disjoint_left]
      intro n hnL hnR
      rcases Finset.mem_map.mp hnL with ⟨aL, _, rfl⟩
      rcases Finset.mem_map.mp hnR with ⟨aR, _, hEq⟩
      have hpath : HierarchyBranch.right :: aR.path = HierarchyBranch.left :: aL.path :=
        congrArg Hierarchy.Node.path hEq
      cases hpath
    have herase : t.nodes.erase t.rootNode = L.nodes.map liftL ∪ R.nodes.map liftR := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_map, mem_nodes_iff,
        and_true, true_and]
      constructor
      · intro hne
        rcases n with ⟨path, mem⟩
        cases path with
        | nil => exact False.elim (hne rfl)
        | cons b q =>
          cases b with
          | left =>
            have hq : q ∈ L.nodePaths := by simpa [t, Hierarchy.nodePaths] using mem
            exact Or.inl ⟨⟨q, hq⟩, rfl⟩
          | right =>
            have hq : q ∈ R.nodePaths := by simpa [t, Hierarchy.nodePaths] using mem
            exact Or.inr ⟨⟨q, hq⟩, rfl⟩
      · rintro (⟨aL, rfl⟩ | ⟨aR, rfl⟩)
        · intro hEq
          have hpath : HierarchyBranch.left :: aL.path = [] := congrArg Hierarchy.Node.path hEq
          cases hpath
        · intro hEq
          have hpath : HierarchyBranch.right :: aR.path = [] := congrArg Hierarchy.Node.path hEq
          cases hpath
    have hdisj_int : Disjoint (L.nonLeafNodes.map liftL) (R.nonLeafNodes.map liftR) :=
      hdisj_all.mono
        (Finset.map_subset_map.mpr (Finset.filter_subset _ _))
        (Finset.map_subset_map.mpr (Finset.filter_subset _ _))
    have hroot_not_mem : t.rootNode ∉ L.nonLeafNodes.map liftL ∪ R.nonLeafNodes.map liftR := by
      simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
      constructor
      · intro m _ hEq
        have hpath : HierarchyBranch.left :: m.path = [] := congrArg Hierarchy.Node.path hEq
        cases hpath
      · intro m _ hEq
        have hpath : HierarchyBranch.right :: m.path = [] := congrArg Hierarchy.Node.path hEq
        cases hpath
    have hint : t.nonLeafNodes =
        insert t.rootNode (L.nonLeafNodes.map liftL ∪ R.nonLeafNodes.map liftR) := by
      ext n
      simp only [Hierarchy.nonLeafNodes, Finset.mem_filter, mem_nodes_iff, true_and,
        Finset.mem_insert, Finset.mem_union, Finset.mem_map]
      rcases n with ⟨path, mem⟩
      cases path with
      | nil =>
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | cons b q =>
        cases b with
        | left =>
          have hq : q ∈ L.nodePaths := by simpa [t, Hierarchy.nodePaths] using mem
          have hne : (⟨.left :: q, mem⟩ : t.Node) ≠ t.rootNode := by
            intro hEq
            have hp : HierarchyBranch.left :: q = [] := congrArg Hierarchy.Node.path hEq
            cases hp
          constructor
          · intro hInt
            right; left
            exact ⟨⟨q, hq⟩, hInt, rfl⟩
          · rintro (hEq | ⟨aL, haL, hEq⟩ | ⟨aR, _, hEq⟩)
            · exact False.elim (hne hEq)
            · have hp : HierarchyBranch.left :: aL.path = HierarchyBranch.left :: q :=
                congrArg Hierarchy.Node.path hEq
              injection hp with _ hp'
              have haL_eq : aL = ⟨q, hq⟩ := by cases aL; cases hp'; rfl
              subst haL_eq
              exact haL
            · have hp : HierarchyBranch.right :: aR.path = HierarchyBranch.left :: q :=
                congrArg Hierarchy.Node.path hEq
              cases hp
        | right =>
          have hq : q ∈ R.nodePaths := by simpa [t, Hierarchy.nodePaths] using mem
          have hne : (⟨.right :: q, mem⟩ : t.Node) ≠ t.rootNode := by
            intro hEq
            have hp : HierarchyBranch.right :: q = [] := congrArg Hierarchy.Node.path hEq
            cases hp
          constructor
          · intro hInt
            right; right
            exact ⟨⟨q, hq⟩, hInt, rfl⟩
          · rintro (hEq | ⟨aL, _, hEq⟩ | ⟨aR, haR, hEq⟩)
            · exact False.elim (hne hEq)
            · have hp : HierarchyBranch.left :: aL.path = HierarchyBranch.right :: q :=
                congrArg Hierarchy.Node.path hEq
              cases hp
            · have hp : HierarchyBranch.right :: aR.path = HierarchyBranch.right :: q :=
                congrArg Hierarchy.Node.path hEq
              injection hp with _ hp'
              have haR_eq : aR = ⟨q, hq⟩ := by cases aR; cases hp'; rfl
              subst haR_eq
              exact haR
    have hL_sum : ∑ n ∈ L.nodes, n.peeled.card =
        L.rootNode.peeled.card + ∑ n ∈ L.nodes.erase L.rootNode, n.peeled.card :=
      (Finset.add_sum_erase L.nodes (fun n => n.peeled.card) (mem_nodes_iff L L.rootNode)).symm
    have hR_sum : ∑ n ∈ R.nodes, n.peeled.card =
        R.rootNode.peeled.card + ∑ n ∈ R.nodes.erase R.rootNode, n.peeled.card :=
      (Finset.add_sum_erase R.nodes (fun n => n.peeled.card) (mem_nodes_iff R R.rootNode)).symm
    have hL_root_le : L.rootNode.peeled.card ≤ t.rootNode.core.card := by
      have h1 : L.rootNode.peeled.card = L.peeled.card := by
        simp [Hierarchy.Node.peeled, root_subtree_eq]
      have h2 : t.rootNode.core.card = p.core.card := rfl
      rw [h1, h2, ← hLa]
      exact peeled_card_le_avail_card L
    have hR_root_le : R.rootNode.peeled.card ≤ t.rootNode.core.card := by
      have h1 : R.rootNode.peeled.card = R.peeled.card := by
        simp [Hierarchy.Node.peeled, root_subtree_eq]
      have h2 : t.rootNode.core.card = p.core.card := rfl
      rw [h1, h2, ← hRa]
      exact peeled_card_le_avail_card R
    have hliftL_peeled : ∀ n : L.Node, (liftL n).peeled.card = n.peeled.card := fun _ => rfl
    have hliftR_peeled : ∀ n : R.Node, (liftR n).peeled.card = n.peeled.card := fun _ => rfl
    have hliftL_core : ∀ n : L.Node, (liftL n).core.card = n.core.card := fun _ => rfl
    have hliftR_core : ∀ n : R.Node, (liftR n).core.card = n.core.card := fun _ => rfl
    have hlhs : ∑ n ∈ t.nodes.erase t.rootNode, n.peeled.card =
        (∑ n ∈ L.nodes, n.peeled.card) + (∑ n ∈ R.nodes, n.peeled.card) := by
      rw [herase, Finset.sum_union hdisj_all, Finset.sum_map, Finset.sum_map]
      simp [hliftL_peeled, hliftR_peeled]
    have hrhs : ∑ J ∈ t.nonLeafNodes, J.core.card =
        t.rootNode.core.card + (∑ J ∈ L.nonLeafNodes, J.core.card) +
          (∑ J ∈ R.nonLeafNodes, J.core.card) := by
      rw [hint, Finset.sum_insert hroot_not_mem, Finset.sum_union hdisj_int,
        Finset.sum_map, Finset.sum_map]
      simp [hliftL_core, hliftR_core, add_assoc]
    have hihL := ihL hLha
    have hihR := ihR hRha
    rw [hlhs, hL_sum, hR_sum, hrhs]
    omega

lemma root_initialExcess_eq_zero {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a) 
    (O : Orientation (extendedSeq G (hierarchy G a).rootNode.interval.leftFin)) :
    (hierarchy G a).rootNode.initialExcess O = 0 := by
  classical
  let H := hierarchy G a
  let root := H.rootNode
  have hroot_left : root.subtree.interval.left = 0 := by
    have hsub : root.subtree = H := root_subtree_eq H
    rw [hsub, hierarchy_interval]
    rfl
  have hnot_live : ∀ s : Fin T, ¬IsLiveAt G s root.subtree.interval.left := by
    intro s hs
    rw [hroot_left] at hs
    rcases hs with ⟨_, _, hle, _, _⟩
    omega
  have htail_eq : ∀ e : root.reservedMultigraph.edgeSet,
      (root.initialOrientation O).tail e = root.peelingOrientation.tail e := by
    intro e
    unfold Hierarchy.Node.initialOrientation Hierarchy.initialOrientation
    dsimp only
    rw [if_neg (fun h => hnot_live e.1 h.2)]
    rfl
  have hout_eq : ∀ v : V,
      (root.initialOrientation O).outdegree v = root.peelingOrientation.outdegree v := by
    intro v
    unfold GraphOrientation.outdegree
    congr 1
    ext e
    simp [htail_eq e]
  have hpeel_le : ∀ v ∈ root.peeled, root.peelingOrientation.outdegree v ≤ 3 * a :=
    (single_interval_properties V T G a hG root).2.2.2.1
  unfold Hierarchy.Node.initialExcess Hierarchy.initialExcess Hierarchy.excess
  apply Finset.sum_eq_zero
  intro v hv
  have hle : (root.initialOrientation O).outdegree v ≤ 3 * a := by
    rw [hout_eq v]
    exact hpeel_le v hv
  change (root.initialOrientation O).outdegree v - 4 * a = 0
  omega

/-! ### Step 5: Real logarithm and ceiling bound -/

lemma H_ge_one {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a) :
    (1 : ℝ) ≤ 1 + Real.logb 2 ((Fintype.card V : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := hG.ha_pos; omega)
  have ha_le : (a : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hG.ha_le
  have hdiv : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (a : ℝ) := (one_le_div ha_pos).mpr ha_le
  have hlog : (0 : ℝ) ≤ Real.logb 2 ((Fintype.card V : ℝ) / (a : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hdiv
  linarith

lemma H_mul_three_fourths_pow_ceil_le_one {H : ℝ} (hH : (1 : ℝ) ≤ H) :
    H * (3 / 4 : ℝ) ^ (Nat.ceil (Real.logb (4 / 3 : ℝ) H)) ≤ 1 := by
  set h₀ : ℕ := Nat.ceil (Real.logb (4 / 3 : ℝ) H)
  have hH_pos : (0 : ℝ) < H := by linarith
  have hceil : Real.logb (4 / 3 : ℝ) H ≤ (h₀ : ℝ) := Nat.le_ceil _
  have hrpow : (4 / 3 : ℝ) ^ (Real.logb (4 / 3 : ℝ) H) ≤ (4 / 3 : ℝ) ^ (h₀ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4 / 3) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) hH_pos, Real.rpow_natCast] at hrpow
  have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ h₀ := by positivity
  calc H * (3 / 4 : ℝ) ^ h₀
      ≤ (4 / 3 : ℝ) ^ h₀ * (3 / 4 : ℝ) ^ h₀ := mul_le_mul_of_nonneg_right hrpow hnonneg
    _ = ((4 / 3 : ℝ) * (3 / 4 : ℝ)) ^ h₀ := (mul_pow _ _ _).symm
    _ = 1 := by norm_num

end MainInternal

open MainInternal

/-- Proposition 3 (explicit constants, Section 2 and Section 4.4): letting `H = 1 + log₂(n/α)`,
for any dynamic simple-graph stream `G_0, ..., G_T` on `n` vertices of arboricity at most
`1 ≤ α ≤ n`, there exists an offline sequence `O_0, ..., O_T` of `4α`-orientations with at most
`T * (118 + 23 * ⌈log_{4/3} H⌉)` flips. -/
theorem offline_orientation_explicit :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      let H : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ))
      ∃ O : OfflineSequence G,
        (∀ t : Fin (T + 1), (O t).IsKOrientation (4 * α)) ∧
        O.flipCount ≤ T * (118 + 23 * Nat.ceil (Real.logb (4 / 3 : ℝ) H)) := by
  intro V _ T G a hG
  dsimp only
  set Hval : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (a : ℝ))
  set h₀ : ℕ := Nat.ceil (Real.logb (4 / 3 : ℝ) Hval)
  let Htree := hierarchy G a
  let S := repairSweep G a
  -- Step 1: Every orientation produced by the repair sweep is valid (Lemma 9)
  have hplans : ∀ I : Htree.Node, I.IsValidOrientation (S.reservedOrient I) := by
    intro I
    have hplan_eq : S.reservedOrient I = I.repairOrient (S.entryOrient I) :=
      runSweep_plan_eq G a (repairOrientChooser (hierarchy G a)) (defaultUnreservedDirChooser G) I
    rw [hplan_eq]
    exact ((batched_repair_paths V T G a hG I).2 (S.entryOrient I)).1
  -- Step 2: Apply Lemma 8 to obtain 4α-orientations and flipCount ≤ ∑_I ρ_I
  have h8 := sweep_correctness V T G a hG (repairOrientChooser (hierarchy G a))
    (defaultUnreservedDirChooser G) hplans
  refine ⟨S.offlineSeq, h8.1.2, ?_⟩
  -- Step 3: Apply Lemma 10 for forced crossing edges and initial excess bounds
  have h10 := forced_crossings_and_excess_explicit V T G a hG (defaultUnreservedDirChooser G)
  have h_forced_sum : ∑ I ∈ Htree.nodes, S.forcedCrossingCount I ≤ 22 * T := h10.2.1
  have h_excess_sum : ∑ I ∈ Htree.nodes, S.initialExcess I ≤ 23 * T := h10.2.2
  -- Step 4: Total repair path length Λ and per-threshold counts λ_h
  let Λ : ℕ := ∑ I ∈ Htree.nodes, ((S.repairPaths I).map List.length).sum
  let lam : ℕ → ℕ := fun h =>
    ∑ I ∈ Htree.nodes, (S.repairPaths I).countP (fun p => decide (h < p.length))
  have h_flips_le_Λ : S.offlineSeq.flipCount ≤ 22 * T + Λ := by
    calc S.offlineSeq.flipCount
        ≤ ∑ I ∈ Htree.nodes, S.step1FlipCount I := h8.2
      _ ≤ ∑ I ∈ Htree.nodes,
            (S.forcedCrossingCount I + ((S.repairPaths I).map List.length).sum) :=
            Finset.sum_le_sum fun I _ => step1FlipCount_le hG.hT I
      _ = (∑ I ∈ Htree.nodes, S.forcedCrossingCount I) + Λ := Finset.sum_add_distrib
      _ ≤ 22 * T + Λ := Nat.add_le_add_right h_forced_sum Λ
  -- Step 5: Double counting Λ = ∑_{h < h₀ + Λ} λ_h
  have hΛ_eq : Λ = ∑ h ∈ Finset.range (h₀ + Λ), lam h := by
    have hnode : ∀ I ∈ Htree.nodes,
        ((S.repairPaths I).map List.length).sum =
          ∑ h ∈ Finset.range (h₀ + Λ),
            (S.repairPaths I).countP (fun p => decide (h < p.length)) := by
      intro I hI
      have hle_M : ∀ m ∈ (S.repairPaths I).map List.length, m ≤ h₀ + Λ := by
        intro m hm
        have hm1 : m ≤ ((S.repairPaths I).map List.length).sum := List.le_sum_of_mem hm
        have hm2 : ((S.repairPaths I).map List.length).sum ≤ Λ :=
          Finset.single_le_sum (f := fun J => ((S.repairPaths J).map List.length).sum)
            (fun _ _ => Nat.zero_le _) hI
        omega
      rw [list_sum_eq_sum_countP _ (h₀ + Λ) hle_M]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [List.countP_map]
      rfl
    calc Λ
        = ∑ I ∈ Htree.nodes, ((S.repairPaths I).map List.length).sum := rfl
      _ = ∑ I ∈ Htree.nodes, ∑ h ∈ Finset.range (h₀ + Λ),
            (S.repairPaths I).countP (fun p => decide (h < p.length)) :=
            Finset.sum_congr rfl hnode
      _ = ∑ h ∈ Finset.range (h₀ + Λ), lam h := Finset.sum_comm
  -- Step 6: First bound λ_h ≤ 23 * T
  have hlen_eq : ∀ I : Htree.Node, (S.repairPaths I).length = S.initialExcess I := by
    intro I
    exact (List.length_map _).trans List.length_finRange
  have hlam_bound1 : ∀ h : ℕ, lam h ≤ 23 * T := by
    intro h
    calc lam h
        ≤ ∑ I ∈ Htree.nodes, (S.repairPaths I).length :=
            Finset.sum_le_sum fun I _ => List.countP_le_length
      _ = ∑ I ∈ Htree.nodes, S.initialExcess I :=
            Finset.sum_congr rfl fun I _ => hlen_eq I
      _ ≤ 23 * T := h_excess_sum
  -- Step 7: Second bound (λ_h : ℝ) ≤ 24 * T * H * (3/4)^h
  have hroot_countP_zero : ∀ h : ℕ,
      (S.repairPaths Htree.rootNode).countP (fun p => decide (h < p.length)) = 0 := by
    intro h
    have hex0 : S.initialExcess Htree.rootNode = 0 :=
      root_initialExcess_eq_zero hG (S.entryOrient Htree.rootNode)
    have hlen0 : (S.repairPaths Htree.rootNode).length = 0 := by
      rw [hlen_eq, hex0]
    have hnil : S.repairPaths Htree.rootNode = [] := List.eq_nil_of_length_eq_zero hlen0
    simp [hnil]
  have h7 := total_core_size_explicit V T G a hG
  have h7_le : ((∑ I ∈ Htree.nonLeafNodes, a * I.core.card : ℕ) : ℝ) ≤
      4 * (T : ℝ) * Hval :=
    le_of_lt (lt_of_le_of_lt h7.1 h7.2)
  have hpeeled_le_core :
      ∑ I ∈ Htree.nodes.erase Htree.rootNode, I.peeled.card ≤
        2 * ∑ J ∈ Htree.nonLeafNodes, J.core.card :=
    sum_peeled_nonroot_le Htree (hierarchy_hasChildAvail G a)
  have hlam_bound2 : ∀ h : ℕ,
      (lam h : ℝ) ≤ 24 * (T : ℝ) * Hval * (3 / 4 : ℝ) ^ h := by
    intro h
    have hlam_erase : lam h =
        ∑ I ∈ Htree.nodes.erase Htree.rootNode,
          (S.repairPaths I).countP (fun p => decide (h < p.length)) := by
      have hsplit := Finset.add_sum_erase Htree.nodes
        (fun I => (S.repairPaths I).countP (fun p => decide (h < p.length)))
        (mem_nodes_iff Htree Htree.rootNode)
      rw [hroot_countP_zero h, zero_add] at hsplit
      exact hsplit.symm
    have hnonneg_c : (0 : ℝ) ≤ 3 * (a : ℝ) * (3 / 4 : ℝ) ^ h := by positivity
    have hnonneg_6 : (0 : ℝ) ≤ 6 * (3 / 4 : ℝ) ^ h := by positivity
    have hpeel_real :
        (∑ I ∈ Htree.nodes.erase Htree.rootNode, (I.peeled.card : ℝ)) ≤
          2 * ∑ J ∈ Htree.nonLeafNodes, (J.core.card : ℝ) := by
      exact_mod_cast hpeeled_le_core
    have hcore_mul :
        (a : ℝ) * (∑ J ∈ Htree.nonLeafNodes, (J.core.card : ℝ)) =
          ((∑ J ∈ Htree.nonLeafNodes, a * J.core.card : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    calc (lam h : ℝ)
        = ∑ I ∈ Htree.nodes.erase Htree.rootNode,
            ((S.repairPaths I).countP (fun p => decide (h < p.length)) : ℝ) := by
            rw [hlam_erase]; push_cast; rfl
      _ ≤ ∑ I ∈ Htree.nodes.erase Htree.rootNode,
            3 * (a : ℝ) * (I.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h := by
            refine Finset.sum_le_sum fun I _ => ?_
            exact ((batched_repair_paths V T G a hG I).2 (S.entryOrient I)).2 h
      _ = 3 * (a : ℝ) * (3 / 4 : ℝ) ^ h *
            (∑ I ∈ Htree.nodes.erase Htree.rootNode, (I.peeled.card : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ => by ring
      _ ≤ 3 * (a : ℝ) * (3 / 4 : ℝ) ^ h *
            (2 * ∑ J ∈ Htree.nonLeafNodes, (J.core.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hpeel_real hnonneg_c
      _ = 6 * (3 / 4 : ℝ) ^ h *
            ((a : ℝ) * ∑ J ∈ Htree.nonLeafNodes, (J.core.card : ℝ)) := by ring
      _ = 6 * (3 / 4 : ℝ) ^ h *
            ((∑ J ∈ Htree.nonLeafNodes, a * J.core.card : ℕ) : ℝ) := by
            rw [hcore_mul]
      _ ≤ 6 * (3 / 4 : ℝ) ^ h * (4 * (T : ℝ) * Hval) :=
            mul_le_mul_of_nonneg_left h7_le hnonneg_6
      _ = 24 * (T : ℝ) * Hval * (3 / 4 : ℝ) ^ h := by ring
  -- Step 8: Split the sum at h₀ and bound Λ ≤ 23 * T * h₀ + 96 * T
  have hH_ge_1 : (1 : ℝ) ≤ Hval := H_ge_one hG
  have hH_decay : Hval * (3 / 4 : ℝ) ^ h₀ ≤ 1 := H_mul_three_fourths_pow_ceil_le_one hH_ge_1
  have hΛ_real : (Λ : ℝ) ≤ 23 * (T : ℝ) * (h₀ : ℝ) + 96 * (T : ℝ) := by
    have hsplit_nat : Λ =
        (∑ h ∈ Finset.range h₀, lam h) + (∑ i ∈ Finset.range Λ, lam (h₀ + i)) := by
      conv_lhs => rw [hΛ_eq]
      exact Finset.sum_range_add lam h₀ Λ
    have hpart1 : (∑ h ∈ Finset.range h₀, (lam h : ℝ)) ≤ 23 * (T : ℝ) * (h₀ : ℝ) := by
      calc ∑ h ∈ Finset.range h₀, (lam h : ℝ)
          ≤ ∑ _h ∈ Finset.range h₀, (23 * (T : ℝ)) := by
              refine Finset.sum_le_sum fun h _ => ?_
              exact_mod_cast hlam_bound1 h
        _ = (h₀ : ℝ) * (23 * (T : ℝ)) := by simp
        _ = 23 * (T : ℝ) * (h₀ : ℝ) := by ring
    have hpart2 : (∑ i ∈ Finset.range Λ, (lam (h₀ + i) : ℝ)) ≤ 96 * (T : ℝ) := by
      calc ∑ i ∈ Finset.range Λ, (lam (h₀ + i) : ℝ)
          ≤ ∑ i ∈ Finset.range Λ, 24 * (T : ℝ) * (3 / 4 : ℝ) ^ i := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hnonneg_Ti : (0 : ℝ) ≤ 24 * (T : ℝ) * (3 / 4 : ℝ) ^ i := by positivity
              calc (lam (h₀ + i) : ℝ)
                  ≤ 24 * (T : ℝ) * Hval * (3 / 4 : ℝ) ^ (h₀ + i) := hlam_bound2 (h₀ + i)
                _ = 24 * (T : ℝ) * (3 / 4 : ℝ) ^ i * (Hval * (3 / 4 : ℝ) ^ h₀) := by
                    rw [pow_add]; ring
                _ ≤ 24 * (T : ℝ) * (3 / 4 : ℝ) ^ i * 1 :=
                    mul_le_mul_of_nonneg_left hH_decay hnonneg_Ti
                _ = 24 * (T : ℝ) * (3 / 4 : ℝ) ^ i := mul_one _
        _ = 24 * (T : ℝ) * ∑ i ∈ Finset.range Λ, (3 / 4 : ℝ) ^ i := by
              rw [Finset.mul_sum]
        _ ≤ 24 * (T : ℝ) * 4 :=
              mul_le_mul_of_nonneg_left (geom_sum_three_fourths_le_four Λ) (by positivity)
        _ = 96 * (T : ℝ) := by ring
    calc (Λ : ℝ)
        = (∑ h ∈ Finset.range h₀, (lam h : ℝ)) +
            (∑ i ∈ Finset.range Λ, (lam (h₀ + i) : ℝ)) := by
            conv_lhs => rw [hsplit_nat]
            push_cast
            rfl
      _ ≤ 23 * (T : ℝ) * (h₀ : ℝ) + 96 * (T : ℝ) := add_le_add hpart1 hpart2
  have hΛ_nat : Λ ≤ 23 * T * h₀ + 96 * T := by
    have hcast : (Λ : ℝ) ≤ ((23 * T * h₀ + 96 * T : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hcast
  calc S.offlineSeq.flipCount
      ≤ 22 * T + Λ := h_flips_le_Λ
    _ ≤ 22 * T + (23 * T * h₀ + 96 * T) := Nat.add_le_add_left hΛ_nat (22 * T)
    _ = T * (118 + 23 * h₀) := by ring

/-- Proposition 3 (asymptotic statement, Section 2): letting `H = 1 + log₂(n/α)`, there exists
an offline sequence `O_0, ..., O_T` of `4α`-orientations with `O(T (1 + log₂ H))` flips, with a
universal constant `C > 0` independent of `V, T, G, α`. -/
theorem offline_orientation :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
        IsBoundedArboricityStream G α →
        let H : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ))
        ∃ O : OfflineSequence G,
          (∀ t : Fin (T + 1), (O t).IsKOrientation (4 * α)) ∧
          (O.flipCount : ℝ) ≤ C * (T : ℝ) * (1 + Real.logb 2 H) := by
  have h_explicit := offline_orientation_explicit
  refine ⟨141, by norm_num, ?_⟩
  intro V _ T G α hG
  dsimp only
  set Hval : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ))
  obtain ⟨O, hO_orient, hO_flips⟩ := h_explicit V T G α hG
  refine ⟨O, hO_orient, ?_⟩
  have hH_ge_1 : (1 : ℝ) ≤ Hval := H_ge_one hG
  have hlogH_nonneg : (0 : ℝ) ≤ Real.log Hval := Real.log_nonneg hH_ge_1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : (0 : ℝ) < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ 3 * Real.log (4 / 3 : ℝ) := by
    have hpow : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
    have h := Real.log_le_log (by norm_num) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogb_le : Real.logb (4 / 3 : ℝ) Hval ≤ 3 * Real.logb 2 Hval := by
    unfold Real.logb
    rw [div_le_iff₀ hlog43_pos]
    have hmul : 3 * (Real.log Hval / Real.log 2) * Real.log (4 / 3 : ℝ) =
        Real.log Hval * ((3 * Real.log (4 / 3 : ℝ)) / Real.log 2) := by ring
    rw [hmul]
    have hratio : (1 : ℝ) ≤ (3 * Real.log (4 / 3 : ℝ)) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_le
    nlinarith
  have hlogb43_nonneg : (0 : ℝ) ≤ Real.logb (4 / 3 : ℝ) Hval :=
    Real.logb_nonneg (by norm_num) hH_ge_1
  have hlogb2_nonneg : (0 : ℝ) ≤ Real.logb 2 Hval :=
    Real.logb_nonneg (by norm_num) hH_ge_1
  have hceil_le : (Nat.ceil (Real.logb (4 / 3 : ℝ) Hval) : ℝ) ≤
      1 + 3 * Real.logb 2 Hval := by
    have h1 := (Nat.ceil_lt_add_one hlogb43_nonneg).le
    linarith
  have hflips_real : (O.flipCount : ℝ) ≤
      (T : ℝ) * (118 + 23 * (Nat.ceil (Real.logb (4 / 3 : ℝ) Hval) : ℝ)) := by
    exact_mod_cast hO_flips
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

end DynamicOrientation
