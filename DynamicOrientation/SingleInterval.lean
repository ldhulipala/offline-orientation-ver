import Mathlib
import DynamicOrientation.Peeling
set_option autoImplicit false

/-! # Single-Interval Properties and Unique Reservation

Lemma 4 (core size bound and peeling-orientation sparsity) and Observation 5 (every edge of `𝒢_I`
is reserved at most once along the root-to-`I` path) (Section 3). -/

namespace DynamicOrientation

section Lem4Helpers

private lemma lifetimeSubmultigraph_not_isLoopAt {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (J : Interval T) (S : Set V) (s : Fin T) (v : V) :
    ¬(intervalSubmultigraph G J S).IsLoopAt s v := by
  intro hloop
  change ((intervalMultigraph G J).induce S).IsLink s v v at hloop
  rw [Graph.induce_isLink] at hloop
  exact hloop.1.1.1 (by simp)

private lemma multigraphDegree_lifetimeSubmultigraph {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (J : Interval T) (S : Set V) (v : V) :
    open scoped Classical in
    multigraphDegree (intervalSubmultigraph G J S) v =
      (Finset.univ.filter (fun s : Fin T => (intervalSubmultigraph G J S).Inc s v)).card := by
  classical
  unfold multigraphDegree
  have hzero :
      (Finset.univ.filter (fun s : Fin T => (intervalSubmultigraph G J S).IsLoopAt s v)) = ∅ := by
    ext s
    simp [lifetimeSubmultigraph_not_isLoopAt]
  rw [hzero, Finset.card_empty, add_zero]

private lemma avail_sdiff_order_eq_core {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} (p : Peeling M B k) :
    ((B : Set V) \ {u : V | u ∈ p.order}) = (p.core : Set V) := by
  classical
  ext v
  simp [Peeling.core]

private lemma coreEdges_card_eq_ncard {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) :
    t.coreEdges.card =
      (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet.ncard := by
  classical
  have hset : (t.coreEdges : Set (Fin T)) =
      (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
    ext s
    simp [Hierarchy.coreEdges]
  rw [← hset, Set.ncard_coe_finset]

private lemma core_edge_lb {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (hne : t.core ≠ ∅) :
    3 * a * t.core.card < 2 * t.coreEdges.card := by
  classical
  let U := intervalSubmultigraph G t.interval (t.core : Set V)
  let inc : V → Fin T → Prop := fun v s => U.Inc s v
  have hP : t.core.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hdeg : ∀ v ∈ t.core, 3 * a < (t.coreEdges.filter (fun s => inc v s)).card := by
    intro v hv
    have hv' : v ∈ t.avail ∧ v ∉ t.peeling.order := by
      simpa [Hierarchy.core, Peeling.core] using hv
    have hgt := t.peeling.core_deg_gt v hv'.1 hv'.2
    rw [avail_sdiff_order_eq_core] at hgt
    change 3 * a < multigraphDegree U v at hgt
    rw [multigraphDegree_lifetimeSubmultigraph] at hgt
    have hfilt :
        (Finset.univ.filter (fun s : Fin T => U.Inc s v)).card =
          (t.coreEdges.filter (fun s : Fin T => inc v s)).card := by
      refine Finset.card_bij (fun s _ => s) ?_ (fun _ _ _ _ h => h) ?_
      · intro s hs
        have hinc : U.Inc s v := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, Hierarchy.coreEdges, Finset.mem_univ, true_and, inc]
        exact ⟨hinc.edge_mem, hinc⟩
      · intro s hs
        have hinc : U.Inc s v := (Finset.mem_filter.mp hs).2
        exact ⟨s, by simp [hinc], rfl⟩
    rw [← hfilt]
    convert hgt using 2
  have hends : ∀ s ∈ t.coreEdges, (t.core.filter (fun v => inc v s)).card ≤ 2 := by
    intro s hs
    have hmem : s ∈ U.edgeSet := by
      simpa [Hierarchy.coreEdges, U] using hs
    obtain ⟨u, w, hlink⟩ := (U.edge_mem_iff_exists_isLink s).mp hmem
    have hsub : t.core.filter (fun v => inc v s) ⊆ {u, w} := by
      intro v hv
      have hinc : U.Inc s v := (Finset.mem_filter.mp hv).2
      obtain ⟨x, hx⟩ := hinc
      have heq : v = u ∨ v = w := U.eq_or_eq_of_isLink_of_isLink hx hlink
      simpa using heq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h := Finset.card_nsmul_lt_card_nsmul_of_lt_of_le inc hP hdeg hends
  simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h

private lemma removedBefore_tail_mem_peeled {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} {p : Peeling M B k} {u v : V}
    (h : p.RemovedBefore u v) : u ∈ p.peeled := by
  classical
  rcases h with ⟨huB, _, ⟨huO, _⟩ | ⟨i, _, hi, _, _, hiu, _⟩⟩
  · simp [Peeling.peeled, huB, huO]
  · have huO : u ∈ p.order := hiu ▸ List.getElem_mem hi
    simp [Peeling.peeled, huB, huO]

private lemma not_mem_core_of_mem_peeled {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} {p : Peeling M B k} {v : V}
    (hv : v ∈ p.peeled) : v ∉ p.core := by
  classical
  simp [Peeling.peeled, Peeling.core] at hv ⊢
  intro _
  exact hv.2

private lemma reservedMultigraph_isLink_ne {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {s : Fin T} {u v : V} (h : t.reservedMultigraph.IsLink s u v) : u ≠ v := by
  have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink s u v := by
    exact (by simpa [Hierarchy.reservedMultigraph] using h : _ ∧ _).1
  have hind : (intervalMultigraph G t.interval).IsLink s u v := by
    exact (by simpa [intervalSubmultigraph] using hdel : _ ∧ _ ∧ _).1
  intro heq
  exact hind.1.1 (by simp [heq])

private lemma reservedMultigraph_eq_and_eq_or_eq_and_eq {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {s : Fin T} {u v x y : V}
    (h₁ : t.reservedMultigraph.IsLink s u v) (h₂ : t.reservedMultigraph.IsLink s x y) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hne : u ≠ v := reservedMultigraph_isLink_ne h₁
  rcases t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink h₁ h₂ with rfl | rfl
  · rcases t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink h₁.symm h₂ with h | rfl
    · exact False.elim (hne h.symm)
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink h₁.symm h₂ with rfl | h
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hne h.symm)

private lemma peelingOrientation_outdegree_le {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    [Fintype t.reservedMultigraph.edgeSet]
    {v : V} (hv : v ∈ t.peeled) :
    t.peelingOrientation.outdegree v ≤ 3 * a := by
  classical
  have hv' : v ∈ t.avail ∧ v ∈ t.peeling.order := by
    simpa [Hierarchy.peeled, Peeling.peeled] using hv
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv'.2
  have hstep := t.peeling.step_deg_le i hi
  rw [hiv] at hstep
  let S_i : Set V := (t.avail : Set V) \ {u : V | u ∈ t.peeling.order.take i}
  let U_i := intervalSubmultigraph G t.interval S_i
  change multigraphDegree U_i v ≤ 3 * a at hstep
  rw [multigraphDegree_lifetimeSubmultigraph] at hstep
  have hv_not_take : v ∉ t.peeling.order.take i := by
    intro hmem
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
    have hki : k < i := by
      have : k < min i t.peeling.order.length := by simpa [List.length_take] using hk
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hget : t.peeling.order[k]'(lt_trans hki hi) = v := by
      simpa [List.getElem_take] using hkv
    have hkeq : k = i :=
      (List.Nodup.getElem_inj_iff t.peeling.nodup).mp (hget.trans hiv.symm)
    omega
  have hv_Si : v ∈ S_i := ⟨hv'.1, hv_not_take⟩
  let A : Finset t.reservedMultigraph.edgeSet :=
    Finset.univ.filter (fun e : t.reservedMultigraph.edgeSet => t.peelingOrientation.tail e = v)
  let B : Finset (Fin T) := Finset.univ.filter (fun s : Fin T => U_i.Inc s v)
  have hmaps : ∀ e ∈ A, e.1 ∈ B := by
    intro e he
    have htail : t.peelingOrientation.tail e = v := (Finset.mem_filter.mp he).2
    have hlink : t.reservedMultigraph.IsLink e.1 v (t.peelingOrientation.head e) := by
      simpa [htail] using t.peelingOrientation.isLink e
    have hrem : t.peeling.RemovedBefore v (t.peelingOrientation.head e) :=
      htail ▸ (t.peelingEndpoints e).2.2
    have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink e.1 v
        (t.peelingOrientation.head e) :=
      (by simpa [Hierarchy.reservedMultigraph] using hlink : _ ∧ _).1
    have hind : (intervalMultigraph G t.interval).IsLink e.1 v (t.peelingOrientation.head e) ∧
        v ∈ (t.avail : Set V) ∧ t.peelingOrientation.head e ∈ (t.avail : Set V) := by
      simpa [intervalSubmultigraph] using hdel
    have hhead_not_take : t.peelingOrientation.head e ∉ t.peeling.order.take i := by
      rcases hrem with ⟨_, _, ⟨_, hnot⟩ | ⟨i', j', hi', hj', hij', hi'v, hj'h⟩⟩
      · exact fun hmem => hnot (List.mem_of_mem_take hmem)
      · have hi'eq : i' = i :=
          (List.Nodup.getElem_inj_iff t.peeling.nodup).mp (hi'v.trans hiv.symm)
        subst hi'eq
        intro hmem
        obtain ⟨k, hk, hkh⟩ := List.mem_iff_getElem.mp hmem
        have hki : k < i' := by
          have : k < min i' t.peeling.order.length := by simpa [List.length_take] using hk
          exact lt_of_lt_of_le this (min_le_left _ _)
        have hget : t.peeling.order[k]'(lt_trans hki hi') = t.peelingOrientation.head e := by
          simpa [List.getElem_take] using hkh
        have hkeq : k = j' :=
          (List.Nodup.getElem_inj_iff t.peeling.nodup).mp (hget.trans hj'h.symm)
        omega
    have hhead_Si : t.peelingOrientation.head e ∈ S_i := ⟨hind.2.2, hhead_not_take⟩
    have hUi_link : U_i.IsLink e.1 v (t.peelingOrientation.head e) := by
      simpa [U_i, intervalSubmultigraph] using And.intro hind.1 (And.intro hv_Si hhead_Si)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t.peelingOrientation.head e, hUi_link⟩
  have hcard : A.card ≤ B.card :=
    Finset.card_le_card_of_injOn Subtype.val hmaps
      (fun _ _ _ _ h => Subtype.ext h)
  exact hcard.trans hstep

end Lem4Helpers

/-- Lemma 4 (Properties of a single interval) (Section 3):
(i) If `C_I ≠ ∅`, then `α |C_I| < 2 t_I`.
(ii) The peeling orientation directs every crossing edge from `P_I` into `C_I` and gives every
vertex of `P_I` outdegree at most `3α`. In particular, for every `Z ⊆ P_I`, at most `3α |Z|` edges
of `M_I` have both endpoints in `Z ∪ C_I` (Eq. (2)). -/
theorem single_interval_properties :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (I : (hierarchy G α).Node),
        (I.core ≠ ∅ → α * I.core.card < 2 * I.interval.length) ∧
        (open scoped Classical in
          let O := I.peelingOrientation
          I.IsPeelingOrientation O ∧
          (∀ e : I.reservedMultigraph.edgeSet, I.IsCrossingEdge e.1 →
            O.tail e ∈ I.peeled ∧ O.head e ∈ I.core) ∧
          (∀ v ∈ I.peeled, O.outdegree v ≤ 3 * α) ∧
          (∀ Z : Finset V, Z ⊆ I.peeled →
            (I.reservedMultigraph.induce ((Z : Set V) ∪ (I.core : Set V))).edgeSet.ncard ≤
              3 * α * Z.card)) := by
  have h_clm_L1_L2 := interval_multigraph_properties
  intro V _ T G a hG I
  have hL1 := (h_clm_L1_L2 V T G a hG I.interval).1 I.core
  have hcore_eq : I.coreEdges.card =
      (intervalSubmultigraph G I.interval (I.core : Set V)).edgeSet.ncard :=
    coreEdges_card_eq_ncard I.subtree
  have hcore_le_L1 : I.coreEdges.card ≤ a * I.core.card + I.interval.length := by
    rw [hcore_eq]
    exact hL1
  have hpart1_ne : I.core ≠ ∅ → a * I.core.card < 2 * I.interval.length := by
    intro hne
    have hlb : 3 * a * I.core.card < 2 * I.coreEdges.card := core_edge_lb I.subtree hne
    rw [mul_assoc] at hlb
    omega
  refine ⟨hpart1_ne, ?_⟩
  · -- Part (ii)
    classical
    dsimp only
    let O := I.peelingOrientation
    have h_isPeel : I.IsPeelingOrientation O := fun e => (I.subtree.peelingEndpoints e).2.2
    have h_outdeg : ∀ v ∈ I.peeled, O.outdegree v ≤ 3 * a := fun v hv =>
      peelingOrientation_outdegree_le I.subtree hv
    refine ⟨h_isPeel, ?_, h_outdeg, ?_⟩
    · -- Crossing edges point from P_I into C_I
      intro e hcross
      rcases hcross with ⟨u, v, hlink_uv, huD, hvP⟩
      have hlink_O : I.reservedMultigraph.IsLink e.1 (O.tail e) (O.head e) := O.isLink e
      have htailD : O.tail e ∈ I.peeled := removedBefore_tail_mem_peeled (h_isPeel e)
      have htail_notP : O.tail e ∉ I.core := not_mem_core_of_mem_peeled htailD
      rcases reservedMultigraph_eq_and_eq_or_eq_and_eq hlink_O hlink_uv with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ huD, h2 ▸ hvP⟩
      · exact False.elim (htail_notP (h1 ▸ hvP))
    · -- Sparsity: for Z ⊆ P_I, at most 3α|Z| edges of M_I have both endpoints in Z ∪ C_I
      intro Z hZ
      let S_set : Set (Fin T) :=
        (I.reservedMultigraph.induce ((Z : Set V) ∪ (I.core : Set V))).edgeSet
      let S_fin : Finset I.reservedMultigraph.edgeSet :=
        Finset.univ.filter (fun e : I.reservedMultigraph.edgeSet => e.1 ∈ S_set)
      have hncard : S_set.ncard = S_fin.card := by
        have hbij : Set.ncard (S_fin : Set I.reservedMultigraph.edgeSet) = S_set.ncard := by
          apply Set.ncard_congr (fun e _ => e.1)
          · intro e he
            exact (Finset.mem_filter.mp he).2
          · intro e₁ e₂ _ _ h
            exact Subtype.ext h
          · intro s hs
            obtain ⟨u, v, hlink⟩ :=
              ((I.reservedMultigraph.induce
                ((Z : Set V) ∪ (I.core : Set V))).edge_mem_iff_exists_isLink s).mp hs
            have hMlink : I.reservedMultigraph.IsLink s u v :=
              (by simpa using hlink : _ ∧ _ ∧ _).1
            refine ⟨⟨s, hMlink.edge_mem⟩, ?_, rfl⟩
            simp [S_fin, hs]
        rw [← hbij, Set.ncard_coe_finset]
      rw [hncard]
      have htail_in_Z : ∀ e ∈ S_fin, O.tail e ∈ Z := by
        intro e he
        have hs : e.1 ∈ S_set := (Finset.mem_filter.mp he).2
        obtain ⟨u, v, hlink⟩ :=
          ((I.reservedMultigraph.induce
            ((Z : Set V) ∪ (I.core : Set V))).edge_mem_iff_exists_isLink e.1).mp hs
        have hind : I.reservedMultigraph.IsLink e.1 u v ∧
            u ∈ (Z : Set V) ∪ (I.core : Set V) ∧ v ∈ (Z : Set V) ∪ (I.core : Set V) := by
          simpa using hlink
        have htail_eq : O.tail e = u ∨ O.tail e = v :=
          I.reservedMultigraph.eq_or_eq_of_isLink_of_isLink (O.isLink e) hind.1
        have htail_union : O.tail e ∈ (Z : Set V) ∪ (I.core : Set V) := by
          rcases htail_eq with h | h
          · exact h ▸ hind.2.1
          · exact h ▸ hind.2.2
        have htail_notP : O.tail e ∉ I.core :=
          not_mem_core_of_mem_peeled (removedBefore_tail_mem_peeled (h_isPeel e))
        rcases htail_union with hmemZ | hmemP
        · exact hmemZ
        · exact False.elim (htail_notP hmemP)
      exact Finset.card_le_mul_card_image_of_maps_to htail_in_Z (3 * a) fun v hv =>
        (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_univ S_fin))).trans (h_outdeg v (hZ hv))

private lemma isInsertionAt_unique {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {s : Fin T} {e₁ e₂ : Sym2 V}
    (h₁ : IsInsertionAt G s e₁) (h₂ : IsInsertionAt G s e₂) : e₁ = e₂ := by
  have hmem : e₁ ∈ (G s.succ).edgeSet := by
    rw [h₁.2.2]
    exact Set.mem_insert _ _
  rw [h₂.2.2] at hmem
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact h
  · exact False.elim (h₁.2.1 h)

private lemma mem_lifetimeSubmultigraph_edgeSet_imp {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {J : Interval T} {B : Finset V}
    {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v))
    (hmem : s ∈ (intervalSubmultigraph G J (B : Set V)).edgeSet) :
    u ∈ B ∧ v ∈ B := by
  obtain ⟨x, y, hlink⟩ :=
    ((intervalSubmultigraph G J (B : Set V)).edge_mem_iff_exists_isLink s).mp hmem
  rw [intervalSubmultigraph, Graph.induce_isLink] at hlink
  obtain ⟨⟨hins', _⟩, hx, hy⟩ := hlink
  have heq : s(u, v) = s(x, y) := isInsertionAt_unique hins hins'
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

private lemma mem_lifetimeSubmultigraph_edgeSet_iff {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {J : Interval T} {B : Finset V}
    {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v)) (hlive : IsLiveIn G s J) :
    s ∈ (intervalSubmultigraph G J (B : Set V)).edgeSet ↔ u ∈ B ∧ v ∈ B := by
  constructor
  · exact mem_lifetimeSubmultigraph_edgeSet_imp hins
  · rintro ⟨hu, hv⟩
    refine ((intervalSubmultigraph G J (B : Set V)).edge_mem_iff_exists_isLink s).mpr ⟨u, v, ?_⟩
    rw [intervalSubmultigraph, Graph.induce_isLink]
    exact ⟨⟨hins, hlive⟩, hu, hv⟩

private lemma not_isReserved_of_not_both_avail {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v))
    (hnot : ¬(u ∈ t.avail ∧ v ∈ t.avail)) :
    ¬t.IsReserved s := by
  intro hres
  have hmem : s ∈ (intervalSubmultigraph G t.interval (t.avail : Set V)).edgeSet := by
    simp only [Hierarchy.IsReserved, Hierarchy.reservedMultigraph] at hres
    exact (by simpa using hres : s ∈ (intervalSubmultigraph G t.interval (t.avail : Set V)).edgeSet ∧
      s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet).1
  exact hnot (mem_lifetimeSubmultigraph_edgeSet_imp hins hmem)

private lemma isReserved_iff {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v)) (hlive : IsLiveIn G s t.interval) :
    t.IsReserved s ↔ (u ∈ t.avail ∧ v ∈ t.avail) ∧ ¬(u ∈ t.core ∧ v ∈ t.core) := by
  have h1 : t.IsReserved s ↔
      s ∈ (intervalSubmultigraph G t.interval (t.avail : Set V)).edgeSet ∧
        s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
    simp [Hierarchy.IsReserved, Hierarchy.reservedMultigraph]
  rw [h1, mem_lifetimeSubmultigraph_edgeSet_iff hins hlive,
    mem_lifetimeSubmultigraph_edgeSet_iff hins hlive]

private lemma hierarchy_core_subset_avail {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) :
    t.core ⊆ t.avail := by
  simpa [Hierarchy.core, Peeling.core] using Finset.filter_subset (fun v => v ∉ t.peeling.order) t.avail

private def ValidHierarchy {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    Hierarchy G a → Prop
  | .leaf _ _ _ => True
  | .nonLeaf I _ p L R =>
      L.avail = p.core ∧ R.avail = p.core ∧
      L.interval.snapshots ⊆ I.snapshots ∧ R.interval.snapshots ⊆ I.snapshots ∧
      ValidHierarchy G a L ∧ ValidHierarchy G a R

private lemma buildHierarchy_spec {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V),
      let H := buildHierarchy G a j I hlen B
      ValidHierarchy G a H ∧ H.interval = I ∧ H.avail = B
  | 0, I, _, B => by
      simp [buildHierarchy, ValidHierarchy, Hierarchy.interval, Hierarchy.avail]
  | k + 1, I, hlen, B => by
      dsimp only [buildHierarchy]
      split_ifs with hcard
      · simp [ValidHierarchy, Hierarchy.interval, Hierarchy.avail]
      · have heven : Even I.length := ⟨2 ^ k, by rw [hlen, pow_succ]; omega⟩
        have hlenL : (I.leftHalf heven).length = 2 ^ k := by
          have hlt := I.lt
          dsimp [Interval.leftHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        have hlenR : (I.rightHalf heven).length = 2 ^ k := by
          have hlt := I.lt
          dsimp [Interval.rightHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        have hL := buildHierarchy_spec G a k (I.leftHalf heven) hlenL (peelInterval G I B a).core
        have hR := buildHierarchy_spec G a k (I.rightHalf heven) hlenR (peelInterval G I B a).core
        have hsnapL : (I.leftHalf heven).snapshots ⊆ I.snapshots := by
          intro x hx
          simp only [Interval.snapshots, Finset.mem_Icc, Interval.leftHalf,
            Interval.midpoint] at hx ⊢
          have hlt := I.lt
          omega
        have hsnapR : (I.rightHalf heven).snapshots ⊆ I.snapshots := by
          intro x hx
          simp only [Interval.snapshots, Finset.mem_Icc, Interval.rightHalf,
            Interval.midpoint] at hx ⊢
          have hlt := I.lt
          omega
        refine ⟨⟨hL.2.2, hR.2.2, ?_, ?_, hL.1, hR.1⟩, rfl, rfl⟩
        · rw [hL.2.1]; exact hsnapL
        · rw [hR.2.1]; exact hsnapR

private lemma node_subset_root {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    ∀ (H : Hierarchy G a), ValidHierarchy G a H → ∀ (n : H.Node),
      n.avail ⊆ H.avail ∧ n.interval.snapshots ⊆ H.interval.snapshots
  | .leaf I B p, _, ⟨[], hp⟩ => ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | .leaf _ _ _, _, ⟨_ :: _, hp⟩ => False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf I B p L R, _, ⟨[], hp⟩ => ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | .nonLeaf I B p L R, hV, ⟨.left :: q, hp⟩ => by
      obtain ⟨hLa, _, hLs, _, hVL, _⟩ := hV
      have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp
      have ih := node_subset_root L hVL ⟨q, hq⟩
      have hcore_sub : p.core ⊆ B := by
        simpa [Peeling.core] using Finset.filter_subset (fun v => v ∉ p.order) B
      refine ⟨ih.1.trans (hLa.symm ▸ hcore_sub), ih.2.trans hLs⟩
  | .nonLeaf I B p L R, hV, ⟨.right :: q, hp⟩ => by
      obtain ⟨_, hRa, _, hRs, _, hVR⟩ := hV
      have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp
      have ih := node_subset_root R hVR ⟨q, hq⟩
      have hcore_sub : p.core ⊆ B := by
        simpa [Peeling.core] using Finset.filter_subset (fun v => v ∉ p.order) B
      refine ⟨ih.1.trans (hRa.symm ▸ hcore_sub), ih.2.trans hRs⟩

private lemma isLiveIn_mono {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {s : Fin T} {I J : Interval T}
    (hsub : I.snapshots ⊆ J.snapshots) (hlive : IsLiveIn G s I) :
    IsLiveIn G s J := by
  obtain ⟨t, ht, hliveAt⟩ := hlive
  exact ⟨t, hsub ht, hliveAt⟩

private lemma obs_5_step {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H C : Hierarchy G a) (nH : H.Node) (nC : C.Node)
    (lift : C.Node → H.Node)
    (hVC : ValidHierarchy G a C)
    (hCa : C.avail = H.core)
    (hpath : H.pathFromRoot nH = H.rootNode :: (C.pathFromRoot nC).map lift)
    (hsub_n : nH.subtree = nC.subtree)
    (hsub_lift : ∀ m : C.Node, (lift m).subtree = m.subtree)
    {e : Fin T} {u v : V}
    (hins : IsInsertionAt G e s(u, v))
    (hliveH : IsLiveIn G e H.interval)
    (havailH : u ∈ H.avail ∧ v ∈ H.avail)
    (ihC : (u ∈ C.avail ∧ v ∈ C.avail) →
      ((u ∈ nC.core ∧ v ∈ nC.core) ∧ ∀ K ∈ C.pathFromRoot nC, ¬K.IsReserved e) ∨
        (¬(u ∈ nC.core ∧ v ∈ nC.core) ∧ ∃! K : C.Node, K ∈ C.pathFromRoot nC ∧ K.IsReserved e)) :
    ((u ∈ nH.core ∧ v ∈ nH.core) ∧ ∀ K ∈ H.pathFromRoot nH, ¬K.IsReserved e) ∨
      (¬(u ∈ nH.core ∧ v ∈ nH.core) ∧ ∃! K : H.Node, K ∈ H.pathFromRoot nH ∧ K.IsReserved e) := by
  have hnH_core : nH.core = nC.core := by
    simp [Hierarchy.Node.core, hsub_n]
  have hroot_sub : H.rootNode.subtree = H := by
    cases H <;> rfl
  have hroot_res : H.rootNode.IsReserved e ↔ ¬(u ∈ H.core ∧ v ∈ H.core) := by
    rw [Hierarchy.Node.IsReserved, hroot_sub, isReserved_iff H hins hliveH]
    exact and_iff_right havailH
  by_cases hcoreH : u ∈ H.core ∧ v ∈ H.core
  · have hnot_root : ¬H.rootNode.IsReserved e := fun h => hroot_res.mp h hcoreH
    have havailC : u ∈ C.avail ∧ v ∈ C.avail := hCa.symm ▸ hcoreH
    rcases ihC havailC with ⟨hcoreC, hnoneC⟩ | ⟨hnotcoreC, K₀, ⟨hK₀mem, hK₀res⟩, hK₀uniq⟩
    · left
      refine ⟨hnH_core ▸ hcoreC, ?_⟩
      intro K hK
      rw [hpath, List.mem_cons] at hK
      rcases hK with rfl | hKmap
      · exact hnot_root
      · rcases List.mem_map.mp hKmap with ⟨m, hm, rfl⟩
        change ¬(lift m).subtree.IsReserved e
        rw [hsub_lift m]
        exact hnoneC m hm
    · right
      refine ⟨hnH_core ▸ hnotcoreC, lift K₀, ⟨?_, ?_⟩, ?_⟩
      · rw [hpath]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨K₀, hK₀mem, rfl⟩)
      · change (lift K₀).subtree.IsReserved e
        rw [hsub_lift K₀]
        exact hK₀res
      · rintro K ⟨hKmem, hKres⟩
        rw [hpath, List.mem_cons] at hKmem
        rcases hKmem with rfl | hKmap
        · exact False.elim (hnot_root hKres)
        · rcases List.mem_map.mp hKmap with ⟨m, hm, rfl⟩
          have hmres : m.IsReserved e := by
            change (lift m).subtree.IsReserved e at hKres
            rwa [hsub_lift m] at hKres
          exact congrArg lift (hK₀uniq m ⟨hm, hmres⟩)
  · right
    have hnot_availC : ¬(u ∈ C.avail ∧ v ∈ C.avail) := hCa.symm ▸ hcoreH
    have hnC_core_sub : nC.core ⊆ C.avail :=
      (hierarchy_core_subset_avail nC.subtree).trans (node_subset_root C hVC nC).1
    have hnot_coreH : ¬(u ∈ nH.core ∧ v ∈ nH.core) := by
      rw [hnH_core]
      rintro ⟨hu, hv⟩
      exact hnot_availC ⟨hnC_core_sub hu, hnC_core_sub hv⟩
    refine ⟨hnot_coreH, H.rootNode, ⟨?_, hroot_res.mpr hcoreH⟩, ?_⟩
    · rw [hpath]
      exact List.mem_cons_self
    · rintro K ⟨hKmem, hKres⟩
      rw [hpath, List.mem_cons] at hKmem
      rcases hKmem with rfl | hKmap
      · rfl
      · rcases List.mem_map.mp hKmap with ⟨m, _, rfl⟩
        have hm_avail : m.avail ⊆ C.avail := (node_subset_root C hVC m).1
        have hnot_m : ¬(u ∈ m.avail ∧ v ∈ m.avail) := fun ⟨hu, hv⟩ =>
          hnot_availC ⟨hm_avail hu, hm_avail hv⟩
        have hnot_m_res : ¬m.subtree.IsReserved e :=
          not_isReserved_of_not_both_avail m.subtree hins hnot_m
        change (lift m).subtree.IsReserved e at hKres
        rw [hsub_lift m] at hKres
        exact False.elim (hnot_m_res hKres)

private lemma obs_5_aux {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    ∀ (H : Hierarchy G a), ValidHierarchy G a H →
      ∀ (n : H.Node) (e : Fin T) (u v : V),
        IsInsertionAt G e s(u, v) →
        IsLiveIn G e n.interval →
        (u ∈ H.avail ∧ v ∈ H.avail) →
        ((u ∈ n.core ∧ v ∈ n.core) ∧ ∀ K ∈ H.pathFromRoot n, ¬K.IsReserved e) ∨
          (¬(u ∈ n.core ∧ v ∈ n.core) ∧ ∃! K : H.Node, K ∈ H.pathFromRoot n ∧ K.IsReserved e)
  | .leaf I B p, _, ⟨[], hp⟩, e, u, v, hins, hlive, havail => by
      by_cases hcore : u ∈ p.core ∧ v ∈ p.core
      · left
        refine ⟨hcore, ?_⟩
        intro K hK
        simp only [Hierarchy.pathFromRoot, List.mem_singleton] at hK
        subst hK
        change ¬(Hierarchy.leaf I B p).IsReserved e
        rw [isReserved_iff (Hierarchy.leaf I B p) hins hlive]
        exact fun h => h.2 hcore
      · right
        refine ⟨hcore, (Hierarchy.leaf I B p).rootNode, ⟨?_, ?_⟩, ?_⟩
        · simp [Hierarchy.pathFromRoot]
        · change (Hierarchy.leaf I B p).IsReserved e
          rw [isReserved_iff (Hierarchy.leaf I B p) hins hlive]
          exact ⟨havail, hcore⟩
        · rintro K ⟨hKmem, _⟩
          simpa [Hierarchy.pathFromRoot] using hKmem
  | .leaf _ _ _, _, ⟨_ :: _, hp⟩, _, _, _, _, _, _ =>
      False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf I B p L R, _, ⟨[], hp⟩, e, u, v, hins, hlive, havail => by
      by_cases hcore : u ∈ p.core ∧ v ∈ p.core
      · left
        refine ⟨hcore, ?_⟩
        intro K hK
        simp only [Hierarchy.pathFromRoot, List.mem_singleton] at hK
        subst hK
        change ¬(Hierarchy.nonLeaf I B p L R).IsReserved e
        rw [isReserved_iff (Hierarchy.nonLeaf I B p L R) hins hlive]
        exact fun h => h.2 hcore
      · right
        refine ⟨hcore, (Hierarchy.nonLeaf I B p L R).rootNode, ⟨?_, ?_⟩, ?_⟩
        · simp [Hierarchy.pathFromRoot]
        · change (Hierarchy.nonLeaf I B p L R).IsReserved e
          rw [isReserved_iff (Hierarchy.nonLeaf I B p L R) hins hlive]
          exact ⟨havail, hcore⟩
        · rintro K ⟨hKmem, _⟩
          simpa [Hierarchy.pathFromRoot] using hKmem
  | .nonLeaf I B p L R, hV, ⟨.left :: q, hp⟩, e, u, v, hins, hlive, havail => by
      obtain ⟨hLa, _, hLs, _, hVL, _⟩ := hV
      have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp
      let nL : L.Node := ⟨q, hq⟩
      let H := Hierarchy.nonLeaf I B p L R
      let liftL : L.Node → H.Node := fun m => ⟨.left :: m.path, by simp [H, Hierarchy.nodePaths, m.mem]⟩
      have hliveL : IsLiveIn G e nL.interval := hlive
      have hliveH : IsLiveIn G e H.interval :=
        isLiveIn_mono ((node_subset_root L hVL nL).2.trans hLs) hliveL
      exact obs_5_step H L ⟨.left :: q, hp⟩ nL liftL hVL hLa rfl rfl (fun _ => rfl)
        hins hliveH havail (obs_5_aux L hVL nL e u v hins hliveL)
  | .nonLeaf I B p L R, hV, ⟨.right :: q, hp⟩, e, u, v, hins, hlive, havail => by
      obtain ⟨_, hRa, _, hRs, _, hVR⟩ := hV
      have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp
      let nR : R.Node := ⟨q, hq⟩
      let H := Hierarchy.nonLeaf I B p L R
      let liftR : R.Node → H.Node := fun m => ⟨.right :: m.path, by simp [H, Hierarchy.nodePaths, m.mem]⟩
      have hliveR : IsLiveIn G e nR.interval := hlive
      have hliveH : IsLiveIn G e H.interval :=
        isLiveIn_mono ((node_subset_root R hVR nR).2.trans hRs) hliveR
      exact obs_5_step H R ⟨.right :: q, hp⟩ nR liftR hVR hRa rfl rfl (fun _ => rfl)
        hins hliveH havail (obs_5_aux R hVR nR e u v hins hliveR)

/-- Observation 5 (Each edge is reserved at most once per path) (Section 3): for any interval
`I` in the hierarchy and any edge `e` of `𝒢_I`, either both endpoints of `e` lie in `C_I` and `e`
is not reserved on the root-to-`I` path, or at least one endpoint lies outside `C_I` and `e` is
reserved at a unique interval on the root-to-`I` path (inclusive). -/
theorem reserved_at_most_once_per_path :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (I : (hierarchy G α).Node) (e : Fin T),
        e ∈ (intervalMultigraph G I.interval).edgeSet →
        let bothInCore : Prop :=
          ∃ u v : V, (intervalMultigraph G I.interval).IsLink e u v ∧ u ∈ I.core ∧ v ∈ I.core
        (bothInCore ∧ ∀ K ∈ I.pathFromRoot, ¬K.IsReserved e) ∨
          (¬bothInCore ∧ ∃! K : (hierarchy G α).Node, K ∈ I.pathFromRoot ∧ K.IsReserved e) := by
  intro V _ T G a _ I e he
  obtain ⟨u, v, hlink⟩ := ((intervalMultigraph G I.interval).edge_mem_iff_exists_isLink e).mp he
  have hins : IsInsertionAt G e s(u, v) := hlink.1
  have hlive : IsLiveIn G e I.interval := hlink.2
  have hspec :=
    buildHierarchy_spec G a (Nat.clog 2 T) (Interval.full T)
      (by simp [Interval.length, Interval.full, extendedLen]) Finset.univ
  have hvalid : ValidHierarchy G a (hierarchy G a) := hspec.1
  have havail : u ∈ (hierarchy G a).avail ∧ v ∈ (hierarchy G a).avail := by
    have hEq : (hierarchy G a).avail = Finset.univ := hspec.2.2
    rw [hEq]
    exact ⟨Finset.mem_univ u, Finset.mem_univ v⟩
  have hboth :
      (∃ x y : V, (intervalMultigraph G I.interval).IsLink e x y ∧ x ∈ I.core ∧ y ∈ I.core) ↔
        (u ∈ I.core ∧ v ∈ I.core) := by
    constructor
    · rintro ⟨x, y, hlink', hx, hy⟩
      have heq : s(u, v) = s(x, y) := isInsertionAt_unique hins hlink'.1
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    · rintro ⟨hu, hv⟩
      exact ⟨u, v, hlink, hu, hv⟩
  dsimp only
  rw [hboth]
  exact obs_5_aux (hierarchy G a) hvalid I e u v hins hlive havail

end DynamicOrientation
