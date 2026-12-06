import Mathlib
import DynamicOrientation.SingleInterval
set_option autoImplicit false

/-! # Recursive Pre-Order Sweep and Sweep Correctness

The recursive sweep `Visit(I)` parameterized by any valid orientation chooser for Step 1 and
arbitrary direction chooser for unreserved leaf insertions, together with Lemma 8 proving that the
sweep maintains `4α`-orientations and performs at most `∑_I ρ_I` flips (Section 4.1). -/

namespace DynamicOrientation

/-- Transport an orientation across an equality of simple graphs without altering the underlying
direction relation `dir`. -/
def Orientation.cast {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (O : Orientation G₁) : Orientation G₂ where
  dir := O.dir
  dir_imp_adj := h ▸ O.dir_imp_adj
  asymm := O.asymm
  total := h ▸ O.total

/-- An arbitrary fixed ordered endpoint pair `(u, v)` for an unordered pair `e = s(u, v)`. -/
noncomputable def defaultEdgeDir {V : Type*} (e : Sym2 V) :
    { p : V × V // s(p.1, p.2) = e } :=
  have hex : ∃ p : V × V, s(p.1, p.2) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl⟩
  ⟨hex.choose, hex.choose_spec⟩

/-- The unique (empty) orientation of the edgeless graph `⊥`. -/
def emptyOrientation {V : Type*} : Orientation (⊥ : SimpleGraph V) where
  dir _ _ := False
  dir_imp_adj := fun _ _ h => False.elim h
  asymm := fun _ _ h => False.elim h
  total := fun _ _ h => False.elim h

/-- The initial orientation of `G_0` at the start of the sweep. When `G_0 = ⊥` (as in every valid
update stream), this is the empty orientation (`dir u v ↔ False`). -/
noncomputable def initSweepOrient {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) : Orientation (extendedSeq G 0) where
  dir u v := (extendedSeq G 0).Adj u v ∧ (defaultEdgeDir s(u, v)).1 = (u, v)
  dir_imp_adj := fun _ _ h => h.1
  asymm := fun u v h1 h2 => by
    have hne : u ≠ v := h1.1.ne
    have hswap : (defaultEdgeDir s(u, v)).1 = (defaultEdgeDir s(v, u)).1 := by
      have hsym : ∀ (e₁ e₂ : Sym2 V), e₁ = e₂ → (defaultEdgeDir e₁).1 = (defaultEdgeDir e₂).1 := by
        rintro e _ rfl; rfl
      exact hsym _ _ Sym2.eq_swap
    have heq : (u, v) = (v, u) := h1.2.symm.trans (hswap.trans h2.2)
    exact hne (Prod.mk.inj heq).1
  total := fun u v hadj => by
    have hspec : s((defaultEdgeDir s(u, v)).1.1, (defaultEdgeDir s(u, v)).1.2) = s(u, v) :=
      (defaultEdgeDir s(u, v)).2
    have hswap : (defaultEdgeDir s(v, u)).1 = (defaultEdgeDir s(u, v)).1 := by
      have hsym : ∀ (e₁ e₂ : Sym2 V), e₁ = e₂ → (defaultEdgeDir e₁).1 = (defaultEdgeDir e₂).1 := by
        rintro e _ rfl; rfl
      exact hsym _ _ Sym2.eq_swap
    rcases Sym2.eq_iff.mp hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hadj, Prod.ext h1 h2⟩
    · exact Or.inr ⟨hadj.symm, hswap.trans (Prod.ext h1 h2)⟩

/-- A orientation-choosing function for Step 1 of `Visit`: given a node `I = [ℓ, r]` of `H` and the
current orientation of `G_ℓ`, returns an orientation `π_I` of the reserved multigraph `M_I`. -/
abbrev ValidOrientChooser {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) : Type _ :=
  (I : H.Node) → Orientation (extendedSeq G I.interval.leftFin) →
    GraphOrientation I.reservedMultigraph

/-- An arbitrary-direction function for unreserved insertions in Step 2 of a leaf: given the
0-based insertion step `s : Fin T` (representing the `(s.val + 1)`-th update), the current
orientation of `G s.castSucc` immediately before that step, and the inserted non-loop edge
`e = {u, v}`, chooses one of the two ordered directions `(u, v)` or `(v, u)` with `s(u, v) = e`. -/
abbrev UnreservedDirChooser {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) : Type _ :=
  (s : Fin T) → Orientation (G s.castSucc) → (e : Sym2 V) → ¬e.IsDiag →
    { p : V × V // s(p.1, p.2) = e }

/-- A fixed arbitrary-direction function for unreserved leaf insertions. -/
noncomputable def defaultUnreservedDirChooser {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) : UnreservedDirChooser G :=
  fun _ _ e _ => defaultEdgeDir e

/-- Look up a lifetime reserved at subtree `t` that is live at `G_ℓ` (`ℓ = t.interval.left`) and
inserts the undirected edge `e : Sym2 V`. Under `IsUpdateStream G`, at most one lifetime of `e` is
live at `G_ℓ`. -/
noncomputable def Hierarchy.liveReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) (e : Sym2 V) :
    Option t.reservedMultigraph.edgeSet :=
  open scoped Classical in
  if h : ∃ s : Fin T, IsLiveAt G s t.interval.left ∧ IsInsertionAt G s e ∧ t.IsReserved s then
    some ⟨h.choose, h.choose_spec.2.2⟩
  else
    none

/-- Look up a lifetime reserved at node `n` that is live at `G_ℓ` and inserts `e`. -/
noncomputable def Hierarchy.Node.liveReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) (e : Sym2 V) :
    Option n.reservedMultigraph.edgeSet :=
  n.subtree.liveReservedEdge e

/-- Step 1 of `Visit(I)`: given the current orientation `O` of `G_ℓ` and the chosen orientation `π`
of `M_I`, flip every edge of `G_ℓ` that is reserved at `I` and disagrees with `π` (keeping all
other edges of `G_ℓ` unchanged). -/
noncomputable def Hierarchy.step1Orient {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (π : GraphOrientation t.reservedMultigraph) :
    Orientation (extendedSeq G t.interval.leftFin) where
  dir u v :=
    (extendedSeq G t.interval.leftFin).Adj u v ∧
      match t.liveReservedEdge s(u, v) with
      | some e => π.tail e = u ∧ π.head e = v
      | none => O.dir u v
  dir_imp_adj := fun _ _ h => h.1
  asymm := fun u v h1 h2 => by
    have hne : u ≠ v := h1.1.ne
    have h1' := h1.2
    have h2' := h2.2
    rw [Sym2.eq_swap (a := v) (b := u)] at h2'
    cases hres : t.liveReservedEdge s(u, v) with
    | none =>
      rw [hres] at h1' h2'
      exact O.asymm h1' h2'
    | some e =>
      rw [hres] at h1' h2'
      exact hne (h1'.1.symm.trans h2'.1)
  total := fun u v hadj => by
    cases hres : t.liveReservedEdge s(u, v) with
    | none =>
      rcases O.total hadj with huv | hvu
      · exact Or.inl ⟨hadj, by simp [huv]⟩
      · refine Or.inr ⟨hadj.symm, ?_⟩
        rw [Sym2.eq_swap]
        simp [hres, hvu]
    | some e =>
      have hins_uv : IsInsertionAt G e.1 s(u, v) := by
        unfold Hierarchy.liveReservedEdge at hres
        split_ifs at hres with hex
        cases hres
        exact hex.choose_spec.2.1
      have hins_th : IsInsertionAt G e.1 s(π.tail e, π.head e) := by
        have hlink := π.isLink e
        have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink
            e.1 (π.tail e) (π.head e) ∧
            e.1 ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
          simpa [Hierarchy.reservedMultigraph] using hlink
        have hind : (intervalMultigraph G t.interval).IsLink e.1 (π.tail e) (π.head e) ∧
            π.tail e ∈ (t.avail : Set V) ∧ π.head e ∈ (t.avail : Set V) := by
          simpa [intervalSubmultigraph] using hdel.1
        exact hind.1.1
      have heq : s(π.tail e, π.head e) = s(u, v) := by
        have hmem : s(π.tail e, π.head e) ∈ (G e.1.succ).edgeSet := by
          rw [hins_th.2.2]
          exact Set.mem_insert _ _
        rw [hins_uv.2.2] at hmem
        rcases Set.mem_insert_iff.mp hmem with h | h
        · exact h
        · exact False.elim (hins_th.2.1 h)
      rcases Sym2.eq_iff.mp heq with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨hadj, by simp [ht, hh]⟩
      · refine Or.inr ⟨hadj.symm, ?_⟩
        rw [Sym2.eq_swap]
        simp [hres, ht, hh]

/-- Step 1 of `Visit(n)` for a node `n` of a hierarchy `H`. -/
noncomputable def Hierarchy.Node.step1Orient {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin))
    (π : GraphOrientation n.reservedMultigraph) :
    Orientation (extendedSeq G n.interval.leftFin) :=
  n.subtree.step1Orient O π

/-- Look up the first (shallowest) ancestor `(K, π_K)` in `pathPlans` (ordered from the root to the
current leaf) such that lifetime `s` inserting `e` is reserved at `K`, returning its directed
endpoints `(tail, head)` under `π_K`. -/
noncomputable def findAncestorOrient {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (pathPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (s : Fin T) (e : Sym2 V) :
    Option { p : V × V // s(p.1, p.2) = e } :=
  open scoped Classical in
  match pathPlans with
  | [] => none
  | ⟨K, π⟩ :: rest =>
      if h : K.IsReserved s ∧ IsInsertionAt G s e then
        some ⟨(π.tail ⟨s, h.1⟩, π.head ⟨s, h.1⟩), by
          have hlink := π.isLink ⟨s, h.1⟩
          have hdel : (intervalSubmultigraph G K.interval (K.avail : Set V)).IsLink
              s (π.tail ⟨s, h.1⟩) (π.head ⟨s, h.1⟩) ∧
              s ∉ (intervalSubmultigraph G K.interval (K.core : Set V)).edgeSet := by
            simpa [Hierarchy.Node.reservedMultigraph, Hierarchy.reservedMultigraph,
              Hierarchy.Node.interval, Hierarchy.Node.avail, Hierarchy.Node.core] using hlink
          have hind : (intervalMultigraph G K.interval).IsLink
              s (π.tail ⟨s, h.1⟩) (π.head ⟨s, h.1⟩) ∧
              π.tail ⟨s, h.1⟩ ∈ (K.avail : Set V) ∧ π.head ⟨s, h.1⟩ ∈ (K.avail : Set V) := by
            simpa [intervalSubmultigraph] using hdel.1
          have hins_th : IsInsertionAt G s s(π.tail ⟨s, h.1⟩, π.head ⟨s, h.1⟩) := hind.1.1
          have hmem : s(π.tail ⟨s, h.1⟩, π.head ⟨s, h.1⟩) ∈ (G s.succ).edgeSet := by
            rw [hins_th.2.2]
            exact Set.mem_insert _ _
          rw [h.2.2.2] at hmem
          rcases Set.mem_insert_iff.mp hmem with hEq | hOld
          · exact hEq
          · exact False.elim (hins_th.2.1 hOld)⟩
      else
        findAncestorOrient rest s e

/-- Choose the direction of a newly inserted non-loop edge `e` at step `s` in Step 2 of a leaf:
use the first ancestor orientation `π_K` in `pathPlans` reserving `s`, or `arb` if unreserved. -/
noncomputable def leafInsertedDir {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (pathPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (arb : UnreservedDirChooser G)
    (s : Fin T) (Oprev : Orientation (G s.castSucc))
    (e : Sym2 V) (hnd : ¬e.IsDiag) : { p : V × V // s(p.1, p.2) = e } :=
  match findAncestorOrient pathPlans s e with
  | some p => p
  | none => arb s Oprev e hnd

/-- Execute a single step `t = s₀.val + 1` in Step 2 of a leaf:
- on an idle step (`t > T`), do nothing;
- on a non-idle step (`t ≤ T`), preserve the direction of every edge already in `G_{t-1}` (so a
  deletion removes the deleted edge and preserves all other edges), and direct any newly inserted
  lifetime `s = ⟨s₀.val, _⟩` according to the first ancestor orientation `π_K` on `pathPlans` reserving
  `s`, or arbitrarily via `arb` if unreserved. -/
noncomputable def leafStep {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (pathPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (arb : UnreservedDirChooser G)
    (s₀ : Fin (extendedLen T))
    (O : Orientation (extendedSeq G s₀.castSucc)) :
    Orientation (extendedSeq G s₀.succ) :=
  open scoped Classical in
  if hs : s₀.val < T then
    let s : Fin T := ⟨s₀.val, hs⟩
    have hprev : extendedSeq G s₀.castSucc = G s.castSucc := by
      simp [extendedSeq, s, Nat.min_eq_left (Nat.le_of_lt hs)]
    let Oprev : Orientation (G s.castSucc) := O.cast hprev
    { dir := fun u v =>
        (extendedSeq G s₀.succ).Adj u v ∧
          if (extendedSeq G s₀.castSucc).Adj u v then
            O.dir u v
          else
            ∃ hnd : ¬s(u, v).IsDiag, (leafInsertedDir pathPlans arb s Oprev s(u, v) hnd).1 = (u, v)
      dir_imp_adj := fun _ _ h => h.1
      asymm := fun u v h1 h2 => by
        have hne : u ≠ v := h1.1.ne
        have h1' := h1.2
        have h2' := h2.2
        by_cases hadj : (extendedSeq G s₀.castSucc).Adj u v
        · rw [if_pos hadj] at h1'
          rw [if_pos hadj.symm] at h2'
          exact O.asymm h1' h2'
        · rw [if_neg hadj] at h1'
          rw [if_neg (fun h => hadj h.symm)] at h2'
          rcases h1' with ⟨hnd1, hEq1⟩
          rcases h2' with ⟨hnd2, hEq2⟩
          have hsym : ∀ (e₁ e₂ : Sym2 V) (hd1 : ¬e₁.IsDiag) (hd2 : ¬e₂.IsDiag), e₁ = e₂ →
              (leafInsertedDir pathPlans arb s Oprev e₁ hd1).1 =
                (leafInsertedDir pathPlans arb s Oprev e₂ hd2).1 := by
            rintro e _ hd1 hd2 rfl; rfl
          have hswap := hsym s(u, v) s(v, u) hnd1 hnd2 Sym2.eq_swap
          exact hne (Prod.mk.inj (hEq1.symm.trans (hswap.trans hEq2))).1
      total := fun u v hadj => by
        by_cases hold : (extendedSeq G s₀.castSucc).Adj u v
        · rcases O.total hold with huv | hvu
          · exact Or.inl ⟨hadj, by rw [if_pos hold]; exact huv⟩
          · exact Or.inr ⟨hadj.symm, by rw [if_pos hold.symm]; exact hvu⟩
        · have hnd1 : ¬s(u, v).IsDiag := by simpa using hadj.ne
          have hnd2 : ¬s(v, u).IsDiag := by simpa using hadj.ne.symm
          have hsym : ∀ (e₁ e₂ : Sym2 V) (hd1 : ¬e₁.IsDiag) (hd2 : ¬e₂.IsDiag), e₁ = e₂ →
              (leafInsertedDir pathPlans arb s Oprev e₁ hd1).1 =
                (leafInsertedDir pathPlans arb s Oprev e₂ hd2).1 := by
            rintro e _ hd1 hd2 rfl; rfl
          have hswap := hsym s(v, u) s(u, v) hnd2 hnd1 Sym2.eq_swap
          rcases Sym2.eq_iff.mp (leafInsertedDir pathPlans arb s Oprev s(u, v) hnd1).2 with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hadj, by rw [if_neg hold]; exact ⟨hnd1, Prod.ext h1 h2⟩⟩
          · exact Or.inr ⟨hadj.symm, by
              rw [if_neg (fun h => hold h.symm)]
              exact ⟨hnd2, hswap.trans (Prod.ext h1 h2)⟩⟩ }
  else
    O.cast (by
      have hge : T ≤ s₀.val := Nat.le_of_not_lt hs
      simp [extendedSeq, Nat.min_eq_right hge, Nat.min_eq_right (Nat.le_succ_of_le hge)])

/-- Output of executing `len` consecutive leaf steps `start + 1, ..., start + len`. -/
structure LeafStepsResult {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (start len : ℕ) (hle : start + len ≤ extendedLen T) where
  /-- Current orientation of `G_{start + len}` after all `len` steps have been performed. -/
  exitOrient : Orientation (extendedSeq G ⟨start + len, Nat.lt_succ_of_le hle⟩)
  /-- Current orientation of `G_{s.val + 1}` immediately after step `s.val + 1`, for each
  `start ≤ s.val < start + len`. -/
  afterStep : (s : Fin (extendedLen T)) →
    start ≤ s.val → s.val < start + len → Orientation (extendedSeq G s.succ)

/-- Perform the leaf steps `start + 1, ..., start + len` in order, starting from `O_curr` at
snapshot `G_{start}`. -/
noncomputable def runLeafSteps {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (pathPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (arb : UnreservedDirChooser G) :
    (start len : ℕ) → (hle : start + len ≤ extendedLen T) →
    Orientation (extendedSeq G ⟨start, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)⟩) →
    LeafStepsResult G start len hle
  | _, 0, _, O_curr =>
      { exitOrient := O_curr
        afterStep := fun _ h1 h2 => False.elim (by omega) }
  | start, k + 1, hle, O_curr =>
      let s₀ : Fin (extendedLen T) := ⟨start, by omega⟩
      let O_next : Orientation (extendedSeq G s₀.succ) := leafStep pathPlans arb s₀ O_curr
      let rest := runLeafSteps pathPlans arb (start + 1) k (by omega) O_next
      { exitOrient := rest.exitOrient.cast (by congr 1; ext; dsimp; omega)
        afterStep := fun s h1 h2 =>
          if hEq : s.val = start then
            O_next.cast (by congr 1; ext; dsimp [s₀]; omega)
          else
            rest.afterStep s (by omega) (by omega) }

/-- Total number of nodes in a hierarchy tree (used as the termination measure for `Visit`). -/
def Hierarchy.size {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → ℕ
  | .leaf _ _ _ => 1
  | .nonLeaf _ _ _ L R => 1 + L.size + R.size

/-- Interval-alignment invariant of a hierarchy tree: at every non-leaf interval `I = [ℓ, r]` with
children `L` and `R`, `L.left = ℓ`, `L.right = R.left`, and `R.right = r`. -/
def Hierarchy.IsAligned {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Prop
  | .leaf _ _ _ => True
  | .nonLeaf I _ _ L R =>
      L.interval.left = I.left ∧
      L.interval.right = R.interval.left ∧
      R.interval.right = I.right ∧
      L.IsAligned ∧ R.IsAligned

/-- Output of executing `Visit(n)` on a node `n` of an aligned hierarchy `H`. -/
structure VisitResult {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) where
  /-- Current orientation of `G_r` when `Visit(n)` returns. -/
  exitOrient : Orientation (extendedSeq G n.interval.rightFin)
  /-- Current orientation of `G_{ℓ_K}` when `Visit(K)` is called, for every descendant `K` of `n`. -/
  entryOrient : (K : H.Node) → n.path <+: K.path →
    Orientation (extendedSeq G K.interval.leftFin)
  /-- Orientation `π_K` chosen in Step 1 of `Visit(K)`, for every descendant `K` of `n`. -/
  reservedOrient : (K : H.Node) → n.path <+: K.path → GraphOrientation K.reservedMultigraph
  /-- Current orientation of `G_{ℓ_K}` immediately after Step 1 of `Visit(K)`, for every
  descendant `K` of `n`. -/
  afterStep1 : (K : H.Node) → n.path <+: K.path →
    Orientation (extendedSeq G K.interval.leftFin)
  /-- Current orientation of `G_{s.val + 1}` immediately after step `s.val + 1`, for every step
  executed in Step 2 of a leaf descendant of `n`. -/
  afterStep : (s : Fin (extendedLen T)) →
    n.interval.left ≤ s.val → s.val < n.interval.right →
    Orientation (extendedSeq G s.succ)

/-- Recursive procedure `Visit(n)` for a node `n` of an aligned hierarchy `H`, called with current
orientation `O_in` of `G_ℓ` and ancestor orientations `ancPlans` (ordered from the root down to the parent
of `n`). -/
noncomputable def visitNode {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
    (hAligned : H.IsAligned)
    (choosePlan : ValidOrientChooser H)
    (arb : UnreservedDirChooser G)
    (n : H.Node)
    (O_in : Orientation (extendedSeq G n.interval.leftFin))
    (ancPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)) :
    VisitResult n :=
  open scoped Classical in
  let π_n : GraphOrientation n.reservedMultigraph := choosePlan n O_in
  let O_step1 : Orientation (extendedSeq G n.interval.leftFin) := n.step1Orient O_in π_n
  let pathPlans : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph) :=
    ancPlans ++ [⟨n, π_n⟩]
  if h : n.IsNonLeaf then
    have hsub_nil : ∀ (T' : Hierarchy G a) (hmem : [] ∈ T'.nodePaths),
        T'.subtree [] hmem = T' := fun T' _ => by cases T' <;> rfl
    have hchild :
        ∀ (H' : Hierarchy G a), H'.IsAligned →
          ∀ (n' : H'.Node) (h' : n'.IsNonLeaf),
            (H'.leftChild n' h').subtree.size < n'.subtree.size ∧
            (H'.rightChild n' h').subtree.size < n'.subtree.size ∧
            (H'.leftChild n' h').interval.left = n'.interval.left ∧
            (H'.leftChild n' h').interval.right = (H'.rightChild n' h').interval.left ∧
            (H'.rightChild n' h').interval.right = n'.interval.right ∧
            (H'.leftChild n' h').path = n'.path ++ [.left] ∧
            (H'.rightChild n' h').path = n'.path ++ [.right] := by
      intro H'
      induction H' with
      | leaf I B p =>
        intro _ n' h'
        rcases n' with ⟨path, mem⟩
        cases path with
        | nil =>
          simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
            Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h'
        | cons _ _ =>
          simp [Hierarchy.nodePaths] at mem
      | nonLeaf I B p L R ihL ihR =>
        intro hA n' h'
        rcases hA with ⟨hLl, hLR, hRr, hAL, hAR⟩
        rcases n' with ⟨path, mem⟩
        cases path with
        | nil =>
          have hLsub :
              ((Hierarchy.nonLeaf I B p L R).leftChild ⟨[], mem⟩ h').subtree = L := by
            change L.subtree [] _ = L
            exact hsub_nil L _
          have hRsub :
              ((Hierarchy.nonLeaf I B p L R).rightChild ⟨[], mem⟩ h').subtree = R := by
            change R.subtree [] _ = R
            exact hsub_nil R _
          have hNsub :
              (⟨[], mem⟩ : (Hierarchy.nonLeaf I B p L R).Node).subtree =
                Hierarchy.nonLeaf I B p L R := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
          · rw [hLsub, hNsub]; dsimp [Hierarchy.size]; omega
          · rw [hRsub, hNsub]; dsimp [Hierarchy.size]; omega
          · simp only [Hierarchy.Node.interval, hLsub, hNsub]; exact hLl
          · simp only [Hierarchy.Node.interval, hLsub, hRsub]; exact hLR
          · simp only [Hierarchy.Node.interval, hRsub, hNsub]; exact hRr
        | cons b q =>
          cases b with
          | left =>
            have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using mem
            have h'L : (⟨q, hq⟩ : L.Node).IsNonLeaf := h'
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihL hAL ⟨q, hq⟩ h'L
            refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
            · change HierarchyBranch.left :: (L.leftChild ⟨q, hq⟩ h'L).path =
                HierarchyBranch.left :: (q ++ [.left])
              rw [h6]
            · change HierarchyBranch.left :: (L.rightChild ⟨q, hq⟩ h'L).path =
                HierarchyBranch.left :: (q ++ [.right])
              rw [h7]
          | right =>
            have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using mem
            have h'R : (⟨q, hq⟩ : R.Node).IsNonLeaf := h'
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihR hAR ⟨q, hq⟩ h'R
            refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
            · change HierarchyBranch.right :: (R.leftChild ⟨q, hq⟩ h'R).path =
                HierarchyBranch.right :: (q ++ [.left])
              rw [h6]
            · change HierarchyBranch.right :: (R.rightChild ⟨q, hq⟩ h'R).path =
                HierarchyBranch.right :: (q ++ [.right])
              rw [h7]
    have hc := hchild H hAligned n h
    let L := n.leftChild h
    let R := n.rightChild h
    have _hL_size : L.subtree.size < n.subtree.size := hc.1
    have _hR_size : R.subtree.size < n.subtree.size := hc.2.1
    have hL_left : L.interval.left = n.interval.left := hc.2.2.1
    have hLR : L.interval.right = R.interval.left := hc.2.2.2.1
    have hR_right : R.interval.right = n.interval.right := hc.2.2.2.2.1
    have hL_path : L.path = n.path ++ [.left] := hc.2.2.2.2.2.1
    have hR_path : R.path = n.path ++ [.right] := hc.2.2.2.2.2.2
    have hsplit : ∀ (K : H.Node), n.path <+: K.path → K ≠ n → ¬(L.path <+: K.path) →
        R.path <+: K.path := by
      intro K hpre hne hnotL
      rcases hpre with ⟨rest, hK⟩
      cases rest with
      | nil =>
        exfalso
        apply hne
        cases K
        cases n
        simp only [Hierarchy.Node.mk.injEq]
        simpa using hK.symm
      | cons b rest' =>
        cases b with
        | left =>
          exfalso
          apply hnotL
          rw [hL_path]
          exact ⟨rest', by simpa [List.append_assoc] using hK⟩
        | right =>
          rw [hR_path]
          exact ⟨rest', by simpa [List.append_assoc] using hK⟩
    let resL := visitNode hAligned choosePlan arb L
      (O_step1.cast (by congr 1; ext; exact hL_left.symm)) pathPlans
    let resR := visitNode hAligned choosePlan arb R
      (resL.exitOrient.cast (by congr 1; ext; exact hLR)) pathPlans
    { exitOrient := resR.exitOrient.cast (by congr 1; ext; exact hR_right)
      entryOrient := fun K hpre =>
        if hEq : K = n then
          O_in.cast (by cases hEq; rfl)
        else if hL : L.path <+: K.path then
          resL.entryOrient K hL
        else
          resR.entryOrient K (hsplit K hpre hEq hL)
      reservedOrient := fun K hpre =>
        if hEq : K = n then
          hEq.symm ▸ π_n
        else if hL : L.path <+: K.path then
          resL.reservedOrient K hL
        else
          resR.reservedOrient K (hsplit K hpre hEq hL)
      afterStep1 := fun K hpre =>
        if hEq : K = n then
          O_step1.cast (by cases hEq; rfl)
        else if hL : L.path <+: K.path then
          resL.afterStep1 K hL
        else
          resR.afterStep1 K (hsplit K hpre hEq hL)
      afterStep := fun s h1 h2 =>
        if hs : s.val < L.interval.right then
          resL.afterStep s (by omega) hs
        else
          resR.afterStep s (by omega) (by omega) }
  else
    have hleaf_eq : ∀ (H' : Hierarchy G a) (n' K' : H'.Node),
        ¬n'.IsNonLeaf → n'.path <+: K'.path → K' = n' := by
      intro H'
      induction H' with
      | leaf I B p =>
        intro n' K' _ _
        rcases n' with ⟨pn, mn⟩
        rcases K' with ⟨pk, mk⟩
        have hpn : pn = [] := by simpa [Hierarchy.nodePaths] using mn
        have hpk : pk = [] := by simpa [Hierarchy.nodePaths] using mk
        cases hpn
        cases hpk
        rfl
      | nonLeaf I B p L R ihL ihR =>
        intro n' K' hnotInt hpre
        rcases n' with ⟨pn, mn⟩
        rcases K' with ⟨pk, mk⟩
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
    have hle : n.interval.left + n.interval.length ≤ extendedLen T := by
      have := n.interval.lt
      have := n.interval.right_le
      dsimp [Interval.length]
      omega
    let leafRes := runLeafSteps pathPlans arb n.interval.left n.interval.length hle O_step1
    { exitOrient := leafRes.exitOrient.cast (by
        congr 1; ext
        have := n.interval.lt
        dsimp [Interval.rightFin, Interval.length]
        omega)
      entryOrient := fun K hpre =>
        O_in.cast (by cases hleaf_eq H n K h hpre; rfl)
      reservedOrient := fun K hpre =>
        (hleaf_eq H n K h hpre).symm ▸ π_n
      afterStep1 := fun K hpre =>
        O_step1.cast (by cases hleaf_eq H n K h hpre; rfl)
      afterStep := fun s h1 h2 =>
        leafRes.afterStep s h1 (by
          have := n.interval.lt
          dsimp [Interval.length]
          omega) }
termination_by n.subtree.size

/-- A checkpoint of the recursive sweep:
- `start`: the start of the sweep (at `G_0`),
- `afterStep1 I`: the point immediately after Step 1 of `Visit(I)` for a node `I`,
- `afterStep s`: the point immediately after step `s.val + 1` (`1 ≤ s.val + 1 ≤ T'`) executed in
  Step 2 of a leaf. -/
inductive SweepCheckpoint {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) where
  /-- The start of the sweep, at `G_0`. -/
  | start
  /-- The point immediately after Step 1 of `Visit(node)`. -/
  | afterStep1 (node : H.Node)
  /-- The point immediately after step `step.val + 1` executed in Step 2 of a leaf. -/
  | afterStep (step : Fin (extendedLen T))

/-- The extended-sequence snapshot index `t ∈ {0, ..., T'}` of the current graph at a checkpoint of
the sweep. -/
def SweepCheckpoint.snapshot {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} : SweepCheckpoint H → Fin (extendedLen T + 1)
  | .start => 0
  | .afterStep1 I => I.interval.leftFin
  | .afterStep s => s.succ

/-- The complete trace of an execution of the recursive sweep on `hierarchy G α`, tracking the
current orientation at every checkpoint, the entry orientation and chosen orientation at every node `I`, the
recorded offline orientation sequence `O_0, ..., O_T`, and the Step 1 direction-change counts `ρ_I`. -/
structure SweepExecution {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) where
  /-- The initial orientation of `G_0` at the start of the sweep (empty when `G_0 = ⊥`). -/
  initOrient : Orientation (extendedSeq G 0)
  /-- The current orientation of `G_ℓ` when `Visit(I)` is called (right before Step 1). -/
  entryOrient : (I : (hierarchy G a).Node) →
    Orientation (extendedSeq G I.interval.leftFin)
  /-- The orientation `π_I` of `M_I` chosen in Step 1 of `Visit(I)`. -/
  reservedOrient : (I : (hierarchy G a).Node) → GraphOrientation I.reservedMultigraph
  /-- The current orientation of `G_ℓ` immediately after Step 1 of `Visit(I)`. -/
  afterStep1 : (I : (hierarchy G a).Node) →
    Orientation (extendedSeq G I.interval.leftFin)
  /-- The current orientation of `G_{s.val + 1}` immediately after step `s.val + 1` is executed in
  Step 2 of a leaf. -/
  afterStep : (s : Fin (extendedLen T)) → Orientation (extendedSeq G s.succ)

/-- The current orientation at any checkpoint `m` of the sweep execution `S`. -/
def SweepExecution.orientAt {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) :
    (m : SweepCheckpoint (hierarchy G a)) → Orientation (extendedSeq G m.snapshot)
  | .start => S.initOrient
  | .afterStep1 I => S.afterStep1 I
  | .afterStep s => S.afterStep s

/-- The recorded offline orientation sequence `O_0, O_1, ..., O_T` produced by the sweep: `O_0` is
the initial (empty) orientation of `G_0`, and after each step `t ≤ T` in Step 2 of a leaf, the
current orientation is recorded as `O_t`. -/
def SweepExecution.offlineSeq {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) : OfflineSequence G :=
  fun t =>
    match t with
    | ⟨0, _⟩ =>
        S.initOrient.cast (by simp [extendedSeq])
    | ⟨k + 1, hk⟩ =>
        have hkT : k < T := Nat.lt_of_succ_lt_succ hk
        have hkExt : k < extendedLen T :=
          lt_of_lt_of_le hkT (Nat.le_pow_clog (by decide : 1 < 2) T)
        (S.afterStep ⟨k, hkExt⟩).cast (by
          simp [extendedSeq, Nat.min_eq_left (Nat.le_of_lt_succ hk)])

/-- The finite set of live edges of `G_ℓ` (reserved at `I`) whose direction changes in Step 1 of
`Visit(I)`. -/
noncomputable def SweepExecution.step1ChangedEdges {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : Finset (Sym2 V) :=
  open scoped Classical in
  Finset.univ.filter (fun e : Sym2 V =>
    HasOppositeDirection (S.entryOrient I) (S.afterStep1 I) e)

/-- The count `ρ_I` of live edges of `G_ℓ` reserved at `I` whose direction changes in Step 1 of
`Visit(I)`. -/
noncomputable def SweepExecution.step1FlipCount {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : ℕ :=
  (S.step1ChangedEdges I).card

/-- Execute the recursive sweep on `hierarchy G α`: initialize `O_0` to the initial (empty)
orientation of `G_0` and execute `Visit([0, T'])` parameterized by the orientation-choosing function
`choosePlan` and the unreserved-insertion direction function `arb`. -/
noncomputable def runSweep {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ)
    (choosePlan : ValidOrientChooser (hierarchy G a))
    (arb : UnreservedDirChooser G) : SweepExecution G a :=
  have hbuild : ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V),
      (buildHierarchy G a j I hlen B).interval = I ∧
      (buildHierarchy G a j I hlen B).IsAligned := by
    intro j
    induction j with
    | zero =>
      intro I hlen B
      exact ⟨rfl, trivial⟩
    | succ k ih =>
      intro I hlen B
      unfold buildHierarchy
      dsimp only
      split_ifs with hcard
      · exact ⟨rfl, trivial⟩
      · have heven : Even I.length := ⟨2 ^ k, by rw [hlen, pow_succ]; omega⟩
        have hlenL : (I.leftHalf heven).length = 2 ^ k := by
          have := I.lt
          dsimp [Interval.leftHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        have hlenR : (I.rightHalf heven).length = 2 ^ k := by
          have := I.lt
          dsimp [Interval.rightHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        have hL := ih (I.leftHalf heven) hlenL (peelInterval G I B a).core
        have hR := ih (I.rightHalf heven) hlenR (peelInterval G I B a).core
        refine ⟨rfl, ?_, ?_, ?_, hL.2, hR.2⟩
        · rw [hL.1]; rfl
        · rw [hL.1, hR.1]; rfl
        · rw [hR.1]; rfl
  have hroot : (hierarchy G a).interval = Interval.full T ∧ (hierarchy G a).IsAligned :=
    hbuild (Nat.clog 2 T) (Interval.full T) _ Finset.univ
  let H := hierarchy G a
  have hsub_nil : ∀ (T' : Hierarchy G a) (hmem : [] ∈ T'.nodePaths),
      T'.subtree [] hmem = T' := fun T' _ => by cases T' <;> rfl
  have hroot_sub : H.rootNode.subtree = H := hsub_nil H _
  have hroot_left : H.rootNode.interval.left = 0 := by
    simp only [Hierarchy.Node.interval, hroot_sub, H]
    rw [hroot.1]
    rfl
  have hroot_right : H.rootNode.interval.right = extendedLen T := by
    simp only [Hierarchy.Node.interval, hroot_sub, H]
    rw [hroot.1]
    rfl
  let O₀ := initSweepOrient G
  let rootRes := visitNode hroot.2 choosePlan arb H.rootNode
    (O₀.cast (by congr 1; ext; exact hroot_left.symm)) []
  { initOrient := O₀
    entryOrient := fun I => rootRes.entryOrient I (List.nil_prefix)
    reservedOrient := fun I => rootRes.reservedOrient I (List.nil_prefix)
    afterStep1 := fun I => rootRes.afterStep1 I (List.nil_prefix)
    afterStep := fun s => rootRes.afterStep s (by omega) (by have := s.isLt; omega) }

namespace SweepInternal

open scoped Classical

section Lifetimes

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}

lemma le_extendedLen (T : ℕ) : T ≤ extendedLen T :=
  Nat.le_pow_clog (by decide) T

lemma isInsertionAt_unique_edge {s : Fin T} {e₁ e₂ : Sym2 V}
    (h1 : IsInsertionAt G s e₁) (h2 : IsInsertionAt G s e₂) : e₁ = e₂ := by
  have hmem : e₁ ∈ (G s.succ).edgeSet := by rw [h1.2.2]; exact Set.mem_insert _ _
  rw [h2.2.2] at hmem
  rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
  · rfl
  · exact (h1.2.1 hmem').elim

lemma isDeletionAt_unique_edge {d : Fin T} {e₁ e₂ : Sym2 V}
    (h1 : IsDeletionAt G d e₁) (h2 : IsDeletionAt G d e₂) : e₁ = e₂ := by
  by_contra hne
  have hmem : e₁ ∈ (G d.succ).edgeSet := by
    rw [h2.2]; exact ⟨h1.1, hne⟩
  rw [h1.2] at hmem
  exact hmem.2 rfl

/-- Soundness: a live lifetime's edge is present. -/
lemma mem_edgeSet_of_isLiveAt (hG : IsUpdateStream G) {s : Fin T} {e : Sym2 V} {t : ℕ}
    (ht : t ≤ extendedLen T) (hins : IsInsertionAt G s e) (hlive : IsLiveAt G s t) :
    e ∈ (extendedSeq G ⟨t, Nat.lt_succ_of_le ht⟩).edgeSet := by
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
        have hmem : e ∈ (G s.succ).edgeSet := by rw [hins.2.2]; exact Set.mem_insert _ _
        exact hmem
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
          rintro rfl
          exact hnotdel hupd
  exact hstep (min t T) (Nat.min_le_right t T)
    (Nat.le_min.mpr ⟨hle, s.isLt⟩) (Nat.min_le_left t T)

/-- Existence: every present edge has a live lifetime. -/
lemma exists_isLiveAt_of_mem_edgeSet (hG : IsUpdateStream G) (t : Fin (extendedLen T + 1))
    {e : Sym2 V} (he : e ∈ (extendedSeq G t).edgeSet) :
    ∃ s : Fin T, IsInsertionAt G s e ∧ IsLiveAt G s t.val := by
  have ht_le : t.val ≤ extendedLen T := Nat.lt_succ_iff.mp t.isLt
  have haux : ∀ k (hk : k ≤ T), e ∈ (G ⟨k, Nat.lt_succ_of_le hk⟩).edgeSet →
      ∃ s : Fin T, IsInsertionAt G s e ∧ s.val + 1 ≤ k ∧
        ∀ d : Fin T, s < d → d.val + 1 ≤ k → ¬ IsDeletionAt G d e := by
    intro k
    induction k with
    | zero =>
      intro _ he0
      have h0 : (G ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩) = ⊥ := hG.empty_init
      rw [h0, SimpleGraph.edgeSet_bot] at he0
      exact he0.elim
    | succ k ih =>
      intro hk hek
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      let d₀ : Fin T := ⟨k, hk_lt⟩
      rcases hG.valid_update d₀ with ⟨e₂, hupd⟩ | ⟨e₂, hupd⟩
      · change e ∈ (G d₀.succ).edgeSet at hek
        rw [hupd.2.2] at hek
        rcases Set.mem_insert_iff.mp hek with rfl | hprev
        · refine ⟨d₀, hupd, le_rfl, ?_⟩
          intro d hlt hle
          exfalso
          have h1 : k < d.val := hlt
          omega
        · rcases ih (Nat.le_of_lt hk_lt) hprev with ⟨s, hins, hle, hnodel⟩
          refine ⟨s, hins, by omega, ?_⟩
          intro d hsd hdle hdel
          by_cases hdk : d.val = k
          · have hdeq : d = d₀ := Fin.ext hdk
            subst hdeq
            have he₂_mem : e₂ ∈ (G d₀.succ).edgeSet := by
              rw [hupd.2.2]; exact Set.mem_insert _ _
            rw [hdel.2] at he₂_mem
            exact hupd.2.1 he₂_mem.1
          · exact hnodel d hsd (by omega) hdel
      · change e ∈ (G d₀.succ).edgeSet at hek
        rw [hupd.2] at hek
        rcases hek with ⟨hprev, hne⟩
        rcases ih (Nat.le_of_lt hk_lt) hprev with ⟨s, hins, hle, hnodel⟩
        refine ⟨s, hins, by omega, ?_⟩
        intro d hsd hdle hdel
        by_cases hdk : d.val = k
        · have hdeq : d = d₀ := Fin.ext hdk
          subst hdeq
          exact hne (isDeletionAt_unique_edge hdel hupd)
        · exact hnodel d hsd (by omega) hdel
  rcases haux (min t.val T) (Nat.min_le_right _ _) he with ⟨s, hins, hle, hnodel⟩
  refine ⟨s, hins, e, hins, le_trans hle (Nat.min_le_left _ _), ht_le, ?_⟩
  intro d hsd hdle
  exact hnodel d hsd (Nat.le_min.mpr ⟨hdle, d.isLt⟩)

/-- Uniqueness: at a fixed snapshot an edge has at most one live lifetime. -/
lemma isLiveAt_unique_of_edge (hG : IsUpdateStream G) {s₁ s₂ : Fin T} {e : Sym2 V} {t : ℕ}
    (hins₁ : IsInsertionAt G s₁ e) (hlive₁ : IsLiveAt G s₁ t)
    (hins₂ : IsInsertionAt G s₂ e) (hlive₂ : IsLiveAt G s₂ t) :
    s₁ = s₂ := by
  have hTle : T ≤ extendedLen T := le_extendedLen T
  have hnot_lt : ∀ {a b : Fin T},
      IsInsertionAt G a e → IsLiveAt G a t →
      IsInsertionAt G b e → IsLiveAt G b t → ¬ (a < b) := by
    intro a b ha_ins ha_live hb_ins hb_live hab
    rcases ha_live with ⟨ea, ha_ins', ha_le, ht_le, ha_nodel⟩
    have hea : ea = e := isInsertionAt_unique_edge ha_ins' ha_ins
    subst ea
    rcases hb_live with ⟨eb, hb_ins', hb_le, _, _⟩
    have hab_val : a.val < b.val := hab
    have hlive_at_b : IsLiveAt G a b.val := by
      refine ⟨e, ha_ins, by omega, by omega, ?_⟩
      intro d had hdle
      exact ha_nodel d had (by omega)
    have hmem := mem_edgeSet_of_isLiveAt hG (t := b.val) (by omega) ha_ins hlive_at_b
    have hmin : min b.val T = b.val := Nat.min_eq_left (Nat.le_of_lt b.isLt)
    have hidx : (⟨min b.val T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)) =
        b.castSucc := Fin.ext hmin
    have hmem' : e ∈ (G b.castSucc).edgeSet := by
      change e ∈ (G ⟨min b.val T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).edgeSet at hmem
      rwa [hidx] at hmem
    exact hb_ins.2.1 hmem'
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exact (hnot_lt hins₁ hlive₁ hins₂ hlive₂ hlt).elim
  · exact heq
  · exact (hnot_lt hins₂ hlive₂ hins₁ hlive₁ hgt).elim

/-- A lifetime live at `t + 1` was inserted at step `t + 1` or was live at `t`. -/
lemma isLiveAt_succ_cases {s : Fin T} {t : ℕ} (hlive : IsLiveAt G s (t + 1)) :
    s.val = t ∨ IsLiveAt G s t := by
  rcases hlive with ⟨e, hins, hle, htle, hnodel⟩
  by_cases heq : s.val = t
  · exact Or.inl heq
  · right
    refine ⟨e, hins, by omega, by omega, ?_⟩
    intro d hsd hdle
    exact hnodel d hsd (by omega)

/-- Every live lifetime inserts some edge. -/
lemma exists_insertion_of_isLiveAt {s : Fin T} {t : ℕ} (hlive : IsLiveAt G s t) :
    ∃ e, IsInsertionAt G s e := by
  rcases hlive with ⟨e, hins, _⟩
  exact ⟨e, hins⟩

end Lifetimes

section Reserved

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

lemma core_subset_avail (t : Hierarchy G a) : t.core ⊆ t.avail := by
  intro v hv
  simp only [Hierarchy.core, Peeling.core, Finset.mem_filter] at hv
  exact hv.1

lemma peeled_subset_avail (t : Hierarchy G a) : t.peeled ⊆ t.avail := by
  intro v hv
  simp only [Hierarchy.peeled, Peeling.peeled, Finset.mem_filter] at hv
  exact hv.1

lemma mem_peeled_iff (t : Hierarchy G a) (v : V) :
    v ∈ t.peeled ↔ v ∈ t.avail ∧ v ∉ t.core := by
  simp only [Hierarchy.peeled, Peeling.peeled, Hierarchy.core, Peeling.core, Finset.mem_filter]
  tauto

lemma lifetimeMultigraph_isLink_iff (I : Interval T) (s : Fin T) (x y : V) :
    (intervalMultigraph G I).IsLink s x y ↔ IsInsertionAt G s s(x, y) ∧ IsLiveIn G s I :=
  Iff.rfl

/-- Link characterization in the reserved multigraph. -/
lemma reserved_isLink_iff (t : Hierarchy G a) (s : Fin T) (x y : V) :
    t.reservedMultigraph.IsLink s x y ↔
      (IsInsertionAt G s s(x, y) ∧ IsLiveIn G s t.interval ∧ x ∈ t.avail ∧ y ∈ t.avail) ∧
        s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
  show ((IsInsertionAt G s s(x, y) ∧ IsLiveIn G s t.interval) ∧ x ∈ t.avail ∧ y ∈ t.avail) ∧
      s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet ↔ _
  tauto

/-- Membership of a lifetime in `E(𝒢_I[X])`, given the edge it inserts. -/
lemma mem_sub_edgeSet_iff (I : Interval T) (X : Set V) {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v)) :
    s ∈ (intervalSubmultigraph G I X).edgeSet ↔ IsLiveIn G s I ∧ u ∈ X ∧ v ∈ X := by
  show (∃ x y, (IsInsertionAt G s s(x, y) ∧ IsLiveIn G s I) ∧ x ∈ X ∧ y ∈ X) ↔ _
  constructor
  · rintro ⟨x, y, ⟨hins', hlive⟩, hx, hy⟩
    have heq : s(x, y) = s(u, v) := isInsertionAt_unique_edge hins' hins
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hlive, hx, hy⟩
    · exact ⟨hlive, hy, hx⟩
  · rintro ⟨hlive, hu, hv⟩
    exact ⟨u, v, ⟨hins, hlive⟩, hu, hv⟩

/-- A lifetime inserting `s(u, v)` and live in `I` is reserved at node `t` iff both endpoints are
available and not both are in the core. -/
lemma mem_reserved_iff (t : Hierarchy G a) {s : Fin T} {u v : V}
    (hins : IsInsertionAt G s s(u, v)) (hlive : IsLiveIn G s t.interval) :
    s ∈ t.reservedMultigraph.edgeSet ↔ u ∈ t.avail ∧ v ∈ t.avail ∧ ¬ (u ∈ t.core ∧ v ∈ t.core) := by
  show s ∈ (intervalSubmultigraph G t.interval (t.avail : Set V)).edgeSet \
      (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet ↔ _
  rw [Set.mem_sdiff, mem_sub_edgeSet_iff _ _ hins, mem_sub_edgeSet_iff _ _ hins]
  simp only [Finset.mem_coe]
  tauto

/-- The endpoints of a reserved lifetime under any orientation of `M_I`. -/
lemma graphOrientation_insertion (t : Hierarchy G a) (π : GraphOrientation t.reservedMultigraph)
    (e : t.reservedMultigraph.edgeSet) :
    IsInsertionAt G e.1 s(π.tail e, π.head e) ∧ IsLiveIn G e.1 t.interval ∧
      π.tail e ∈ t.avail ∧ π.head e ∈ t.avail ∧
      ¬ (π.tail e ∈ t.core ∧ π.head e ∈ t.core) := by
  have h := (reserved_isLink_iff t e.1 _ _).mp (π.isLink e)
  refine ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
  rintro ⟨h1, h2⟩
  exact h.2 ((mem_sub_edgeSet_iff _ _ h.1.1).mpr ⟨h.1.2.1, h1, h2⟩)

end Reserved

section Valid

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

/-- Validity of an orientation on a vertex set `B`: every `v ∈ B` is the tail of at most `k`
edges with head in `B`. -/
def ValidOn {Γ : SimpleGraph V} (k : ℕ) (B : Finset V) (O : Orientation Γ) : Prop :=
  ∀ v ∈ B, (B.filter (fun w => O.dir v w)).card ≤ k

lemma validOn_univ_iff [Fintype V] {Γ : SimpleGraph V} {k : ℕ} {O : Orientation Γ} :
    ValidOn k Finset.univ O ↔ O.IsKOrientation k := by
  simp [ValidOn, Orientation.IsKOrientation, Orientation.outdegree]

lemma validOn_mono {Γ : SimpleGraph V} {k : ℕ} {P B : Finset V} {O : Orientation Γ}
    (hPB : P ⊆ B) (hB : ValidOn k B O) : ValidOn k P O := by
  intro v hv
  refine le_trans (Finset.card_le_card ?_) (hB v (hPB hv))
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hPB hw.1, hw.2⟩

lemma validOn_of_card_le {Γ : SimpleGraph V} {k : ℕ} {P : Finset V} (hcard : P.card ≤ k)
    (O : Orientation Γ) : ValidOn k P O := by
  intro v _
  exact le_trans (Finset.card_filter_le P _) hcard

lemma validOn_congr_dir {Γ₁ Γ₂ : SimpleGraph V} {k : ℕ} {B : Finset V}
    {O₁ : Orientation Γ₁} {O₂ : Orientation Γ₂}
    (h : ∀ v ∈ B, ∀ w ∈ B, (O₁.dir v w ↔ O₂.dir v w)) (h₁ : ValidOn k B O₁) : ValidOn k B O₂ := by
  intro v hv
  have hfilt : B.filter (fun w => O₂.dir v w) = B.filter (fun w => O₁.dir v w) := by
    apply Finset.filter_congr
    intro w hw
    exact (h v hv w hw).symm
  rw [hfilt]
  exact h₁ v hv

lemma validOn_of_empty_graph {k : ℕ} {B : Finset V} {Γ : SimpleGraph V} (hΓ : Γ = ⊥)
    (O : Orientation Γ) : ValidOn k B O := by
  intro v _
  have hempty : B.filter (fun w => O.dir v w) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hdir
    have hadj := O.dir_imp_adj hdir
    rw [hΓ] at hadj
    exact hadj
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

/-- Agreement of an orientation `O` (of the snapshot at time `τ`) with an orientation `π` of
`M_I`: every lifetime of `M_I` live at `τ` is directed as in `π`. -/
def Agree (t : Hierarchy G a) (π : GraphOrientation t.reservedMultigraph) (τ : ℕ)
    {Γ : SimpleGraph V} (O : Orientation Γ) : Prop :=
  ∀ e : t.reservedMultigraph.edgeSet, IsLiveAt G e.1 τ → O.dir (π.tail e) (π.head e)

/-- The lift lemma: validity on the core plus agreement with a valid orientation gives validity on
the available set. -/
theorem validOn_avail_of_core (hG : IsUpdateStream G) (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (hπ : t.IsValidOrientation π)
    (i : Fin (extendedLen T + 1)) (hil : t.interval.left ≤ i.val) (hir : i.val ≤ t.interval.right)
    (O : Orientation (extendedSeq G i))
    (hagree : Agree t π i.val O) (hcore : ValidOn (4 * a) t.core O) :
    ValidOn (4 * a) t.avail O := by
  -- every present edge between available vertices with an endpoint outside the core is a live
  -- reserved lifetime
  have hres : ∀ v w, v ∈ t.avail → w ∈ t.avail → ¬ (v ∈ t.core ∧ w ∈ t.core) →
      (extendedSeq G i).Adj v w →
      ∃ e : t.reservedMultigraph.edgeSet, IsLiveAt G e.1 i.val ∧
        s(π.tail e, π.head e) = s(v, w) := by
    intro v w hv hw hnot hadj
    have he : s(v, w) ∈ (extendedSeq G i).edgeSet := (SimpleGraph.mem_edgeSet _).mpr hadj
    obtain ⟨s, hins, hlive⟩ := exists_isLiveAt_of_mem_edgeSet hG i he
    have hliveIn : IsLiveIn G s t.interval :=
      ⟨i.val, Finset.mem_Icc.mpr ⟨hil, hir⟩, hlive⟩
    have hmem : s ∈ t.reservedMultigraph.edgeSet :=
      (mem_reserved_iff t hins hliveIn).mpr ⟨hv, hw, hnot⟩
    refine ⟨⟨s, hmem⟩, hlive, ?_⟩
    exact isInsertionAt_unique_edge (graphOrientation_insertion t π ⟨s, hmem⟩).1 hins
  intro v hvB
  by_cases hvP : v ∈ t.core
  · have hsub : t.avail.filter (fun w => O.dir v w) ⊆ t.core.filter (fun w => O.dir v w) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨?_, hw.2⟩
      by_contra hwP
      obtain ⟨e, hlive, heq⟩ := hres v w hvB hw.1 (fun h => hwP h.2) (O.dir_imp_adj hw.2)
      have hdir := hagree e hlive
      have hcross : t.IsCrossingEdge e.1 := by
        refine ⟨w, v, ?_, (mem_peeled_iff t w).mpr ⟨hw.1, hwP⟩, hvP⟩
        have hl := π.isLink e
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hl; exact hl.symm
        · rw [h1, h2] at hl; exact hl
      have hP1 := hπ.p1 e hcross
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hP1
        exact ((mem_peeled_iff t v).mp hP1.1).2 hvP
      · rw [h1, h2] at hdir
        exact O.asymm hw.2 hdir
    exact le_trans (Finset.card_le_card hsub) (hcore v hvP)
  · have hvD : v ∈ t.peeled := (mem_peeled_iff t v).mpr ⟨hvB, hvP⟩
    have hsub : t.avail.filter (fun w => O.dir v w) ⊆
        (Finset.univ.filter (fun e : t.reservedMultigraph.edgeSet => π.tail e = v)).image
          π.head := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      obtain ⟨e, hlive, heq⟩ := hres v w hvB hw.1 (fun h => hvP h.1) (O.dir_imp_adj hw.2)
      have hdir := hagree e hlive
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, h1, h2⟩
      · rw [h1, h2] at hdir
        exact (O.asymm hw.2 hdir).elim
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
    have h2 := hπ.p2 v hvD
    unfold GraphOrientation.outdegree at h2
    convert h2

end Valid

end SweepInternal

/-! ### structural facts about the peeling hierarchy. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

/-- Well-formedness of a hierarchy tree (as built by `buildHierarchy`). -/
def WF : Hierarchy G a → Prop
  | .leaf I _ p => p.core.card ≤ 4 * a ∨ I.length = 1
  | .nonLeaf I _ p L R =>
      L.avail = p.core ∧ R.avail = p.core ∧
      L.interval.left = I.left ∧ L.interval.right = R.interval.left ∧
      R.interval.right = I.right ∧ WF L ∧ WF R

theorem buildHierarchy_interval (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V) :
    (buildHierarchy G a j I hlen B).interval = I := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold buildHierarchy
    dsimp only
    split_ifs <;> rfl

theorem buildHierarchy_avail (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V) :
    (buildHierarchy G a j I hlen B).avail = B := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold buildHierarchy
    dsimp only
    split_ifs <;> rfl

theorem wf_buildHierarchy : ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V),
    WF (buildHierarchy G a j I hlen B) := by
  intro j
  induction j with
  | zero =>
    intro I hlen B
    exact Or.inr hlen
  | succ k ih =>
    intro I hlen B
    unfold buildHierarchy
    dsimp only
    split_ifs with hcard
    · exact Or.inl hcard
    · refine ⟨buildHierarchy_avail _ _ _ _, buildHierarchy_avail _ _ _ _, ?_, ?_, ?_,
        ih _ _ _, ih _ _ _⟩
      · rw [buildHierarchy_interval]; rfl
      · rw [buildHierarchy_interval, buildHierarchy_interval]; rfl
      · rw [buildHierarchy_interval]; rfl

theorem wf_hierarchy [Fintype V] : WF (hierarchy G a) := wf_buildHierarchy _ _ _ _

theorem wf_subtree : ∀ (X : Hierarchy G a), WF X → ∀ (p : List HierarchyBranch)
    (hp : p ∈ X.nodePaths), WF (X.subtree p hp) := by
  intro X
  induction X with
  | leaf I B pe =>
    intro hX p hp
    cases p with
    | nil => exact hX
    | cons b q => simp [Hierarchy.nodePaths] at hp
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p hp
    cases p with
    | nil => exact hX
    | cons b q =>
      rcases hX with ⟨_, _, _, _, _, hL, hR⟩
      cases b with
      | left => exact ihL hL q _
      | right => exact ihR hR q _

theorem subtree_avail_subset : ∀ (X : Hierarchy G a), WF X → ∀ (p : List HierarchyBranch)
    (hp : p ∈ X.nodePaths), (X.subtree p hp).avail ⊆ X.avail := by
  intro X
  induction X with
  | leaf I B pe =>
    intro _ p hp
    cases p with
    | nil => exact subset_rfl
    | cons b q => simp [Hierarchy.nodePaths] at hp
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p hp
    cases p with
    | nil => exact subset_rfl
    | cons b q =>
      rcases hX with ⟨hLa, hRa, _, _, _, hL, hR⟩
      have hcore : pe.core ⊆ B := fun v hv => by
        simp only [Peeling.core, Finset.mem_filter] at hv
        exact hv.1
      cases b with
      | left =>
        refine (ihL hL q _).trans ?_
        rw [hLa]
        exact hcore
      | right =>
        refine (ihR hR q _).trans ?_
        rw [hRa]
        exact hcore

/-- The available set of a strict descendant lies in the core of the ancestor. -/
theorem subtree_avail_subset_core : ∀ (X : Hierarchy G a), WF X →
    ∀ (p q : List HierarchyBranch) (hp : p ∈ X.nodePaths) (hq : q ∈ X.nodePaths),
      p <+: q → p ≠ q → (X.subtree q hq).avail ⊆ (X.subtree p hp).core := by
  intro X
  induction X with
  | leaf I B pe =>
    intro _ p q hp hq _ hne
    have hp' : p = [] := by simpa [Hierarchy.nodePaths] using hp
    have hq' : q = [] := by simpa [Hierarchy.nodePaths] using hq
    exact absurd (hp'.trans hq'.symm) hne
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p q hp hq hpre hne
    have hX' := hX
    rcases hX with ⟨hLa, hRa, _, _, _, hL, hR⟩
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd rfl hne
      | cons b q' =>
        cases b with
        | left =>
          show (L.subtree q' _).avail ⊆ pe.core
          rw [← hLa]
          exact subtree_avail_subset L hL q' _
        | right =>
          show (R.subtree q' _).avail ⊆ pe.core
          rw [← hRa]
          exact subtree_avail_subset R hR q' _
    | cons b p' =>
      cases q with
      | nil =>
        rcases hpre with ⟨r, hr⟩
        simp at hr
      | cons c q' =>
        have hbc : b = c := by
          rcases hpre with ⟨r, hr⟩
          simp only [List.cons_append, List.cons.injEq] at hr
          exact hr.1
        subst hbc
        have hpre' : p' <+: q' := by
          rcases hpre with ⟨r, hr⟩
          simp only [List.cons_append, List.cons.injEq] at hr
          exact ⟨r, hr.2⟩
        have hne' : p' ≠ q' := fun h => hne (by rw [h])
        cases b with
        | left => exact ihL hL p' q' _ _ hpre' hne'
        | right => exact ihR hR p' q' _ _ hpre' hne'

theorem subtree_interval_nested : ∀ (X : Hierarchy G a), WF X → ∀ (p : List HierarchyBranch)
    (hp : p ∈ X.nodePaths),
    X.interval.left ≤ (X.subtree p hp).interval.left ∧
      (X.subtree p hp).interval.right ≤ X.interval.right := by
  intro X
  induction X with
  | leaf I B pe =>
    intro _ p hp
    cases p with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons b q => simp [Hierarchy.nodePaths] at hp
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p hp
    cases p with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons b q =>
      rcases hX with ⟨_, _, hl, hm, hr, hL, hR⟩
      have hLlt := L.interval.lt
      have hRlt := R.interval.lt
      cases b with
      | left =>
        obtain ⟨h1, h2⟩ := ihL hL q (by simpa [Hierarchy.nodePaths] using hp)
        show I.left ≤ (L.subtree q _).interval.left ∧ (L.subtree q _).interval.right ≤ I.right
        constructor <;> omega
      | right =>
        obtain ⟨h1, h2⟩ := ihR hR q (by simpa [Hierarchy.nodePaths] using hp)
        show I.left ≤ (R.subtree q _).interval.left ∧ (R.subtree q _).interval.right ≤ I.right
        constructor <;> omega

theorem subtree_interval_mono : ∀ (X : Hierarchy G a), WF X →
    ∀ (p q : List HierarchyBranch) (hp : p ∈ X.nodePaths) (hq : q ∈ X.nodePaths), p <+: q →
      (X.subtree p hp).interval.left ≤ (X.subtree q hq).interval.left ∧
      (X.subtree q hq).interval.right ≤ (X.subtree p hp).interval.right := by
  intro X
  induction X with
  | leaf I B pe =>
    intro _ p q hp hq _
    have hp' : p = [] := by simpa [Hierarchy.nodePaths] using hp
    have hq' : q = [] := by simpa [Hierarchy.nodePaths] using hq
    subst hp'; subst hq'
    exact ⟨le_rfl, le_rfl⟩
  | nonLeaf I B pe L R ihL ihR =>
    intro hX p q hp hq hpre
    have hX' := hX
    rcases hX with ⟨_, _, _, _, _, hL, hR⟩
    cases p with
    | nil => exact subtree_interval_nested _ hX' q hq
    | cons b p' =>
      cases q with
      | nil =>
        rcases hpre with ⟨r, hr⟩
        simp at hr
      | cons c q' =>
        have hbc : b = c := by
          rcases hpre with ⟨r, hr⟩
          simp only [List.cons_append, List.cons.injEq] at hr
          exact hr.1
        subst hbc
        have hpre' : p' <+: q' := by
          rcases hpre with ⟨r, hr⟩
          simp only [List.cons_append, List.cons.injEq] at hr
          exact ⟨r, hr.2⟩
        cases b with
        | left => exact ihL hL p' q' _ _ hpre'
        | right => exact ihR hR p' q' _ _ hpre'

/-- Leaves of a well-formed tree have small cores or length one. -/
theorem leaf_core_card : ∀ (X : Hierarchy G a), WF X → X.isNonLeaf = false →
    X.core.card ≤ 4 * a ∨ X.interval.length = 1 := by
  intro X hX hleaf
  cases X with
  | leaf I B pe => exact hX
  | nonLeaf I B pe L R => simp [Hierarchy.isNonLeaf] at hleaf

theorem subtree_nil (X : Hierarchy G a) (hmem : [] ∈ X.nodePaths) : X.subtree [] hmem = X := by
  cases X <;> rfl

/-- Children of an non-leaf interval. -/
theorem children_spec : ∀ (X : Hierarchy G a) (n : X.Node) (h : n.IsNonLeaf),
    ∃ (I : Interval T) (B : Finset V) (pe : Peeling (intervalMultigraph G I) B (3 * a))
      (L R : Hierarchy G a),
      n.subtree = .nonLeaf I B pe L R ∧
      (X.leftChild n h).subtree = L ∧ (X.rightChild n h).subtree = R ∧
      (X.leftChild n h).path = n.path ++ [.left] ∧
      (X.rightChild n h).path = n.path ++ [.right] := by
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
      exact ⟨I, B, pe, L, R, rfl, subtree_nil L _, subtree_nil R _, rfl, rfl⟩
    | cons b q =>
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        have h'L : (⟨q, hq⟩ : L.Node).IsNonLeaf := h
        obtain ⟨I', B', pe', L', R', h1, h2, h3, h4, h5⟩ := ihL ⟨q, hq⟩ h'L
        refine ⟨I', B', pe', L', R', h1, h2, h3, ?_, ?_⟩
        · change HierarchyBranch.left :: (L.leftChild ⟨q, hq⟩ h'L).path =
            HierarchyBranch.left :: q ++ [.left]
          rw [h4]; rfl
        · change HierarchyBranch.left :: (L.rightChild ⟨q, hq⟩ h'L).path =
            HierarchyBranch.left :: q ++ [.right]
          rw [h5]; rfl
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using mem
        have h'R : (⟨q, hq⟩ : R.Node).IsNonLeaf := h
        obtain ⟨I', B', pe', L', R', h1, h2, h3, h4, h5⟩ := ihR ⟨q, hq⟩ h'R
        refine ⟨I', B', pe', L', R', h1, h2, h3, ?_, ?_⟩
        · change HierarchyBranch.right :: (R.leftChild ⟨q, hq⟩ h'R).path =
            HierarchyBranch.right :: q ++ [.left]
          rw [h4]; rfl
        · change HierarchyBranch.right :: (R.rightChild ⟨q, hq⟩ h'R).path =
            HierarchyBranch.right :: q ++ [.right]
          rw [h5]; rfl

/-- Node-level facts for an non-leaf interval of a well-formed tree. -/
theorem internal_node_facts (X : Hierarchy G a) (hX : WF X) (n : X.Node) (h : n.IsNonLeaf) :
    (X.leftChild n h).avail = n.core ∧ (X.rightChild n h).avail = n.core ∧
    (X.leftChild n h).interval.left = n.interval.left ∧
    (X.leftChild n h).interval.right = (X.rightChild n h).interval.left ∧
    (X.rightChild n h).interval.right = n.interval.right ∧
    (X.leftChild n h).path = n.path ++ [.left] ∧
    (X.rightChild n h).path = n.path ++ [.right] ∧
    (X.leftChild n h).subtree.size < n.subtree.size ∧
    (X.rightChild n h).subtree.size < n.subtree.size := by
  obtain ⟨I, B, pe, L, R, hn, hL, hR, hLp, hRp⟩ := children_spec X n h
  have hwf : WF n.subtree := wf_subtree X hX n.path n.mem
  rw [hn] at hwf
  rcases hwf with ⟨hLa, hRa, hl, hm, hr, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hLp, hRp, ?_, ?_⟩
  · show (X.leftChild n h).subtree.avail = n.subtree.core
    rw [hL, hn, hLa]; rfl
  · show (X.rightChild n h).subtree.avail = n.subtree.core
    rw [hR, hn, hRa]; rfl
  · show (X.leftChild n h).subtree.interval.left = n.subtree.interval.left
    rw [hL, hn, hl]; rfl
  · show (X.leftChild n h).subtree.interval.right = (X.rightChild n h).subtree.interval.left
    rw [hL, hR, hm]
  · show (X.rightChild n h).subtree.interval.right = n.subtree.interval.right
    rw [hR, hn, hr]; rfl
  · rw [hL, hn]; simp only [Hierarchy.size]; omega
  · rw [hR, hn]; simp only [Hierarchy.size]; omega

end SweepInternal

/-! ### facts about `leafStep`, `runLeafSteps`, `findAncestorOrient`. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}

@[simp] lemma cast_dir {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ = Γ₂) (O : Orientation Γ₁) :
    (Orientation.cast h O).dir = O.dir := rfl

@[simp] lemma cast_self {Γ : SimpleGraph V} (h : Γ = Γ) (O : Orientation Γ) :
    Orientation.cast h O = O := by
  cases O; rfl

section LeafSteps

variable (pp : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
  (arb : UnreservedDirChooser G)

lemma afterStep_congr {start len : ℕ} {hle : start + len ≤ extendedLen T}
    (R : LeafStepsResult G start len hle) {s s' : Fin (extendedLen T)} (hss : s = s')
    (h1 : start ≤ s.val) (h2 : s.val < start + len) (h1' : start ≤ s'.val)
    (h2' : s'.val < start + len) :
    (R.afterStep s h1 h2).dir = (R.afterStep s' h1' h2').dir := by
  subst hss; rfl

theorem runLeafSteps_first (start len : ℕ) (hle : start + len ≤ extendedLen T)
    (O : Orientation (extendedSeq G
      ⟨start, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)⟩))
    (s : Fin (extendedLen T)) (h1 : start ≤ s.val) (h2 : s.val < start + len)
    (hs : s.val = start) :
    ∃ O' : Orientation (extendedSeq G s.castSucc), O'.dir = O.dir ∧
      ((runLeafSteps pp arb start len hle O).afterStep s h1 h2).dir =
        (leafStep pp arb s O').dir := by
  obtain ⟨k, rfl⟩ : ∃ k, len = k + 1 := ⟨len - 1, by omega⟩
  obtain ⟨sv, hsv⟩ := s
  simp only at hs
  subst hs
  refine ⟨O, rfl, ?_⟩
  simp only [runLeafSteps, dite_true, cast_dir]
  try rfl

theorem runLeafSteps_next : ∀ (len start : ℕ) (hle : start + len ≤ extendedLen T)
    (O : Orientation (extendedSeq G
      ⟨start, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)⟩))
    (s : Fin (extendedLen T)) (h1 : start ≤ s.val) (h2 : s.val < start + len)
    (hs : start < s.val),
    ∃ O' : Orientation (extendedSeq G s.castSucc),
      O'.dir = ((runLeafSteps pp arb start len hle O).afterStep
        ⟨s.val - 1, by have := s.isLt; omega⟩ (by show start ≤ s.val - 1; omega)
        (by show s.val - 1 < start + len; omega)).dir ∧
      ((runLeafSteps pp arb start len hle O).afterStep s h1 h2).dir =
        (leafStep pp arb s O').dir := by
  intro len
  induction len with
  | zero => intro start hle O s h1 h2 hs; omega
  | succ k ih =>
    intro start hle O s h1 h2 hs
    have hne : s.val ≠ start := by omega
    by_cases hk : s.val = start + 1
    · obtain ⟨O', hO', hstep⟩ := runLeafSteps_first pp arb (start + 1) k (by omega)
        (leafStep pp arb ⟨start, by omega⟩ O) s (by omega) (by omega) hk
      refine ⟨O', ?_, ?_⟩
      · rw [hO']
        simp only [runLeafSteps]
        rw [dif_pos (by show s.val - 1 = start; omega)]
        rfl
      · simp only [runLeafSteps]
        rw [dif_neg hne]
        exact hstep
    · obtain ⟨O', hO', hstep⟩ := ih (start + 1) (by omega)
        (leafStep pp arb ⟨start, by omega⟩ O) s (by omega) (by omega) (by omega)
      refine ⟨O', ?_, ?_⟩
      · rw [hO']
        simp only [runLeafSteps]
        rw [dif_neg (by show s.val - 1 ≠ start; omega)]
      · simp only [runLeafSteps]
        rw [dif_neg hne]
        exact hstep

theorem runLeafSteps_exit : ∀ (len start : ℕ) (hle : start + len ≤ extendedLen T)
    (O : Orientation (extendedSeq G
      ⟨start, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)⟩))
    (hlen : 0 < len),
    (runLeafSteps pp arb start len hle O).exitOrient.dir =
      ((runLeafSteps pp arb start len hle O).afterStep ⟨start + len - 1, by omega⟩
        (by show start ≤ start + len - 1; omega)
        (by show start + len - 1 < start + len; omega)).dir := by
  intro len
  induction len with
  | zero => intro start hle O hlen; omega
  | succ k ih =>
    intro start hle O _
    by_cases hk : k = 0
    · subst hk
      simp only [runLeafSteps]
      rw [dif_pos (by show start + (0 + 1) - 1 = start; omega)]
      try rfl
    · have := ih (start + 1) (by omega) (leafStep pp arb ⟨start, by omega⟩ O) (by omega)
      simp only [runLeafSteps]
      rw [dif_neg (by show start + (k + 1) - 1 ≠ start; omega)]
      simp only [cast_dir]
      rw [this]
      exact afterStep_congr _ (Fin.ext (by show start + 1 + k - 1 = start + (k + 1) - 1; omega))
        _ _ _ _

/-- A leaf step keeps the direction of every edge present before and after it. -/
theorem leafStep_persist (s₀ : Fin (extendedLen T)) (O : Orientation (extendedSeq G s₀.castSucc))
    (u v : V) (h1 : (extendedSeq G s₀.castSucc).Adj u v) (h2 : (extendedSeq G s₀.succ).Adj u v) :
    (leafStep pp arb s₀ O).dir u v ↔ O.dir u v := by
  unfold leafStep
  split_ifs with hs
  · show ((extendedSeq G s₀.succ).Adj u v ∧ _) ↔ _
    rw [if_pos h1]
    exact ⟨fun h => h.2, fun h => ⟨h2, h⟩⟩
  · rfl

end LeafSteps

section FindAncestor

/-- `findAncestorOrient` returns the orientation direction of an entry reserving the edge, when the
entries reserving it are unique. -/
theorem findAncestorPlan_spec :
    ∀ (pp : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)) (s : Fin T) (e : Sym2 V)
      (x : Σ K : H.Node, GraphOrientation K.reservedMultigraph) (_hx : x ∈ pp)
      (hres : x.1.IsReserved s) (_hins : IsInsertionAt G s e),
      (∀ y ∈ pp, y.1.IsReserved s → y = x) →
      (findAncestorOrient pp s e).map Subtype.val =
        some (x.2.tail ⟨s, hres⟩, x.2.head ⟨s, hres⟩) := by
  intro pp
  induction pp with
  | nil => intro s e x hx; simp at hx
  | cons y rest ih =>
    intro s e x hx hres hins huniq
    obtain ⟨K, π⟩ := y
    unfold findAncestorOrient
    by_cases hy : K.IsReserved s
    · have hyx : (⟨K, π⟩ : Σ K : H.Node, GraphOrientation K.reservedMultigraph) = x :=
        huniq _ (List.mem_cons_self ..) hy
      subst hyx
      rw [dif_pos ⟨hy, hins⟩]
      rfl
    · rw [dif_neg (fun h => hy h.1)]
      have hxr : x ∈ rest := by
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact absurd hres hy
        · exact h
      exact ih s e x hxr hres hins (fun y hy' hr => huniq y (List.mem_cons_of_mem _ hy') hr)

end FindAncestor

end SweepInternal

/-! ### unfolding `visitNode`. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
  (hA : H.IsAligned) (cp : ValidOrientChooser H) (arb : UnreservedDirChooser G)

lemma path_ne_of_child_prefix {n K : H.Node} {b : HierarchyBranch}
    (h : n.path ++ [b] <+: K.path) : K ≠ n := by
  rintro rfl
  have := h.length_le
  simp at this

/-- Unfolding `visitNode` at an non-leaf interval. -/
theorem vn_internal (n : H.Node) (O : Orientation (extendedSeq G n.interval.leftFin))
    (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)) (h : n.IsNonLeaf)
    (c1 : extendedSeq G n.interval.leftFin = extendedSeq G (n.leftChild h).interval.leftFin)
    (c2 : extendedSeq G (n.leftChild h).interval.rightFin =
      extendedSeq G (n.rightChild h).interval.leftFin)
    (hLp : (n.leftChild h).path = n.path ++ [.left])
    (hRp : (n.rightChild h).path = n.path ++ [.right])
    (hLR : (n.leftChild h).interval.right = (n.rightChild h).interval.left) :
    let π := cp n O
    let pp := anc ++ [⟨n, π⟩]
    let RL := visitNode hA cp arb (n.leftChild h) ((n.step1Orient O π).cast c1) pp
    let RR := visitNode hA cp arb (n.rightChild h) (RL.exitOrient.cast c2) pp
    (∀ (K : H.Node) (hK : n.path <+: K.path) (hL : (n.leftChild h).path <+: K.path),
        (visitNode hA cp arb n O anc).reservedOrient K hK = RL.reservedOrient K hL ∧
        (visitNode hA cp arb n O anc).entryOrient K hK = RL.entryOrient K hL ∧
        (visitNode hA cp arb n O anc).afterStep1 K hK = RL.afterStep1 K hL) ∧
    (∀ (K : H.Node) (hK : n.path <+: K.path) (hR : (n.rightChild h).path <+: K.path),
        (visitNode hA cp arb n O anc).reservedOrient K hK = RR.reservedOrient K hR ∧
        (visitNode hA cp arb n O anc).entryOrient K hK = RR.entryOrient K hR ∧
        (visitNode hA cp arb n O anc).afterStep1 K hK = RR.afterStep1 K hR) ∧
    (visitNode hA cp arb n O anc).reservedOrient n (List.prefix_refl _) = π ∧
    (∀ (s : Fin (extendedLen T)) (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right)
        (h1' : (n.leftChild h).interval.left ≤ s.val) (h2' : s.val < (n.leftChild h).interval.right),
        (visitNode hA cp arb n O anc).afterStep s h1 h2 = RL.afterStep s h1' h2') ∧
    (∀ (s : Fin (extendedLen T)) (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right)
        (h1' : (n.rightChild h).interval.left ≤ s.val) (h2' : s.val < (n.rightChild h).interval.right),
        (visitNode hA cp arb n O anc).afterStep s h1 h2 = RR.afterStep s h1' h2') ∧
    (visitNode hA cp arb n O anc).exitOrient.dir = RR.exitOrient.dir := by
  intro π pp RL RR
  rw [visitNode]
  dsimp only
  rw [dif_pos h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK hL
    have hne : K ≠ n := path_ne_of_child_prefix (hLp ▸ hL)
    refine ⟨?_, ?_, ?_⟩
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_pos hL]
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_pos hL]
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_pos hL]
  · intro K hK hR
    have hne : K ≠ n := path_ne_of_child_prefix (hRp ▸ hR)
    have hnL : ¬ (n.leftChild h).path <+: K.path := by
      intro hL
      rw [hLp] at hL
      rw [hRp] at hR
      rcases hL with ⟨r1, h1⟩
      rcases hR with ⟨r2, h2⟩
      rw [← h2, List.append_assoc, List.append_assoc] at h1
      simp at h1
    refine ⟨?_, ?_, ?_⟩
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_neg hnL]
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_neg hnL]
    · show (if hEq : K = n then _ else _) = _
      rw [dif_neg hne, dif_neg hnL]
  · show (if hEq : n = n then _ else _) = _
    rw [dif_pos rfl]
  · intro s h1 h2 h1' h2'
    show (if hs : s.val < (n.leftChild h).interval.right then _ else _) = _
    rw [dif_pos h2']
  · intro s h1 h2 h1' h2'
    show (if hs : s.val < (n.leftChild h).interval.right then _ else _) = _
    rw [dif_neg (by omega)]
  · rfl

end SweepInternal

/-! ### leaf insertion lemma, reserved uniqueness, leaf unfolding. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}

lemma extendedSeq_castSucc_eq (s₀ : Fin (extendedLen T)) (hs : s₀.val < T) :
    extendedSeq G s₀.castSucc = G (⟨s₀.val, hs⟩ : Fin T).castSucc := by
  simp only [extendedSeq]
  congr 1
  ext
  simp only [Fin.coe_castSucc]
  omega

lemma extendedSeq_succ_eq (s₀ : Fin (extendedLen T)) (hs : s₀.val < T) :
    extendedSeq G s₀.succ = G (⟨s₀.val, hs⟩ : Fin T).succ := by
  simp only [extendedSeq]
  congr 1
  ext
  simp only [Fin.val_succ]
  omega

/-- A newly inserted lifetime reserved at an entry of the orientation list is directed by that orientation. -/
theorem leafStep_inserted (pp : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (arb : UnreservedDirChooser G) (s₀ : Fin (extendedLen T))
    (O : Orientation (extendedSeq G s₀.castSucc)) (hs : s₀.val < T)
    (x : Σ K : H.Node, GraphOrientation K.reservedMultigraph) (hx : x ∈ pp)
    (hres : x.1.IsReserved ⟨s₀.val, hs⟩)
    (huniq : ∀ y ∈ pp, y.1.IsReserved ⟨s₀.val, hs⟩ → y = x) :
    (leafStep pp arb s₀ O).dir (x.2.tail ⟨⟨s₀.val, hs⟩, hres⟩)
      (x.2.head ⟨⟨s₀.val, hs⟩, hres⟩) := by
  have hins : IsInsertionAt G ⟨s₀.val, hs⟩
      s(x.2.tail ⟨⟨s₀.val, hs⟩, hres⟩, x.2.head ⟨⟨s₀.val, hs⟩, hres⟩) :=
    (graphOrientation_insertion x.1.subtree x.2 ⟨⟨s₀.val, hs⟩, hres⟩).1
  have hadj1 : (extendedSeq G s₀.succ).Adj (x.2.tail ⟨⟨s₀.val, hs⟩, hres⟩)
      (x.2.head ⟨⟨s₀.val, hs⟩, hres⟩) := by
    rw [extendedSeq_succ_eq s₀ hs, ← SimpleGraph.mem_edgeSet, hins.2.2]
    exact Set.mem_insert _ _
  have hadj0 : ¬ (extendedSeq G s₀.castSucc).Adj (x.2.tail ⟨⟨s₀.val, hs⟩, hres⟩)
      (x.2.head ⟨⟨s₀.val, hs⟩, hres⟩) := by
    rw [extendedSeq_castSucc_eq s₀ hs, ← SimpleGraph.mem_edgeSet]
    exact hins.2.1
  have hfind := findAncestorPlan_spec pp ⟨s₀.val, hs⟩ _ x hx hres hins huniq
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hfind
  unfold leafStep
  rw [dif_pos hs]
  refine ⟨hadj1, ?_⟩
  rw [if_neg hadj0]
  refine ⟨hins.1, ?_⟩
  unfold leafInsertedDir
  rw [hp]
  exact hpv

/-- The endpoints of a reserved lifetime. -/
lemma reserved_endpoints (t : Hierarchy G a) {s : Fin T} (hs : t.IsReserved s) :
    ∃ x y, IsInsertionAt G s s(x, y) ∧ IsLiveIn G s t.interval ∧ x ∈ t.avail ∧ y ∈ t.avail ∧
      ¬ (x ∈ t.core ∧ y ∈ t.core) := by
  obtain ⟨x, y, hl⟩ := (t.reservedMultigraph.edge_mem_iff_exists_isLink s).mp hs
  have h := (reserved_isLink_iff t s x y).mp hl
  refine ⟨x, y, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
  rintro ⟨h1, h2⟩
  exact h.2 ((mem_sub_edgeSet_iff _ _ h.1.1).mpr ⟨h.1.2.1, h1, h2⟩)

lemma node_eq_of_path_eq {J K : H.Node} (h : J.path = K.path) : J = K := by
  cases J; cases K; simp only at h; subst h; rfl

/-- Two nodes on a common root path that both reserve a lifetime are equal. -/
theorem reserved_unique_on_path (hWF : WF H) {J₁ J₂ K : H.Node} {s : Fin T}
    (h₁ : J₁.path <+: K.path) (h₂ : J₂.path <+: K.path)
    (r₁ : J₁.IsReserved s) (r₂ : J₂.IsReserved s) : J₁ = J₂ := by
  have key : ∀ {A B : H.Node}, A.path <+: B.path → A.IsReserved s → B.IsReserved s → A = B := by
    intro A B hAB rA rB
    by_cases heq : A.path = B.path
    · exact node_eq_of_path_eq heq
    · exfalso
      have hsub : B.avail ⊆ A.core :=
        subtree_avail_subset_core H hWF A.path B.path A.mem B.mem hAB heq
      obtain ⟨x, y, hins, _, hx, hy, _⟩ := reserved_endpoints B.subtree rB
      obtain ⟨x', y', hins', _, _, _, hnot⟩ := reserved_endpoints A.subtree rA
      have he : s(x', y') = s(x, y) := isInsertionAt_unique_edge hins' hins
      have hxA : x ∈ A.subtree.core := hsub hx
      have hyA : y ∈ A.subtree.core := hsub hy
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ⟨hxA, hyA⟩
      · exact hnot ⟨hyA, hxA⟩
  rcases le_total J₁.path.length J₂.path.length with hl | hl
  · exact key (List.prefix_of_prefix_length_le h₁ h₂ hl) r₁ r₂
  · exact (key (List.prefix_of_prefix_length_le h₂ h₁ hl) r₂ r₁).symm

/-- A leaf interval has no strict descendants. -/
theorem leaf_desc_eq : ∀ (X : Hierarchy G a) (n K : X.Node), ¬ n.IsNonLeaf →
    n.path <+: K.path → K = n := by
  intro X
  induction X with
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

variable (hA : H.IsAligned) (cp : ValidOrientChooser H) (arb : UnreservedDirChooser G)

/-- Unfolding `visitNode` at a leaf. -/
theorem vn_leaf (n : H.Node) (O : Orientation (extendedSeq G n.interval.leftFin))
    (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)) (h : ¬ n.IsNonLeaf)
    (hle : n.interval.left + n.interval.length ≤ extendedLen T) :
    let π := cp n O
    let pp := anc ++ [⟨n, π⟩]
    let LR := runLeafSteps pp arb n.interval.left n.interval.length hle (n.step1Orient O π)
    (visitNode hA cp arb n O anc).reservedOrient n (List.prefix_refl _) = π ∧
    ((visitNode hA cp arb n O anc).entryOrient n (List.prefix_refl _)).dir = O.dir ∧
    ((visitNode hA cp arb n O anc).afterStep1 n (List.prefix_refl _)).dir =
      (n.step1Orient O π).dir ∧
    (∀ (s : Fin (extendedLen T)) (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right)
        (h2' : s.val < n.interval.left + n.interval.length),
        (visitNode hA cp arb n O anc).afterStep s h1 h2 = LR.afterStep s h1 h2') ∧
    (visitNode hA cp arb n O anc).exitOrient.dir = LR.exitOrient.dir := by
  intro π pp LR
  rw [visitNode]
  dsimp only
  rw [dif_neg h]
  exact ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩

end SweepInternal

/-! ### the local trace theorems for `visitNode`. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
  (hA : H.IsAligned) (cp : ValidOrientChooser H) (arb : UnreservedDirChooser G)

/-- The values of `visitNode` at its own node. -/
theorem vn_self (n : H.Node) (O : Orientation (extendedSeq G n.interval.leftFin))
    (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)) :
    (visitNode hA cp arb n O anc).reservedOrient n (List.prefix_refl _) = cp n O ∧
    (visitNode hA cp arb n O anc).entryOrient n (List.prefix_refl _) = O ∧
    (visitNode hA cp arb n O anc).afterStep1 n (List.prefix_refl _) =
      n.step1Orient O (cp n O) := by
  rw [visitNode]
  dsimp only
  split
  · refine ⟨?_, ?_, ?_⟩
    · show (if hEq : n = n then _ else _) = _
      rw [dif_pos rfl]
    · show (if hEq : n = n then _ else _) = _
      rw [dif_pos rfl, cast_self]
    · show (if hEq : n = n then _ else _) = _
      rw [dif_pos rfl, cast_self]
  · exact ⟨rfl, rfl, rfl⟩

theorem child_cases (n K : H.Node) (h : n.IsNonLeaf)
    (hLp : (n.leftChild h).path = n.path ++ [.left])
    (hRp : (n.rightChild h).path = n.path ++ [.right]) (hK : n.path <+: K.path) :
    K = n ∨ (n.leftChild h).path <+: K.path ∨ (n.rightChild h).path <+: K.path := by
  obtain ⟨rest, hrest⟩ := hK
  cases rest with
  | nil =>
    left
    exact node_eq_of_path_eq (by simpa using hrest.symm)
  | cons b r =>
    right
    cases b with
    | left => left; rw [hLp]; exact ⟨r, by simpa using hrest⟩
    | right => right; rw [hRp]; exact ⟨r, by simpa using hrest⟩

lemma size_pos (t : Hierarchy G a) : 0 < t.size := by
  cases t <;> simp [Hierarchy.size]

/-- The setup at an non-leaf interval of a well-formed tree. -/
structure InternalSetup (n : H.Node) (h : n.IsNonLeaf) : Prop where
  hLa : (n.leftChild h).avail = n.core
  hRa : (n.rightChild h).avail = n.core
  hLl : (n.leftChild h).interval.left = n.interval.left
  hLR : (n.leftChild h).interval.right = (n.rightChild h).interval.left
  hRr : (n.rightChild h).interval.right = n.interval.right
  hLp : (n.leftChild h).path = n.path ++ [.left]
  hRp : (n.rightChild h).path = n.path ++ [.right]
  hLs : (n.leftChild h).subtree.size < n.subtree.size
  hRs : (n.rightChild h).subtree.size < n.subtree.size

theorem internalSetup (hWF : WF H) (n : H.Node) (h : n.IsNonLeaf) : InternalSetup n h := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := internal_node_facts H hWF n h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

lemma castL_eq {n : H.Node} {h : n.IsNonLeaf} (S : InternalSetup n h) :
    extendedSeq G n.interval.leftFin = extendedSeq G (n.leftChild h).interval.leftFin := by
  congr 1; ext; exact S.hLl.symm

lemma castR_eq {n : H.Node} {h : n.IsNonLeaf} (S : InternalSetup n h) :
    extendedSeq G (n.leftChild h).interval.rightFin =
      extendedSeq G (n.rightChild h).interval.leftFin := by
  congr 1; ext; exact S.hLR

/-- Trace facts L1, L2: reserved orientations are chosen from the entry orientation, and Step 1 is applied. -/
theorem trace_step1 (hWF : WF H) : ∀ (N : ℕ) (n : H.Node), n.subtree.size ≤ N →
    ∀ (O : Orientation (extendedSeq G n.interval.leftFin))
      (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
      (K : H.Node) (hK : n.path <+: K.path),
      (visitNode hA cp arb n O anc).reservedOrient K hK =
        cp K ((visitNode hA cp arb n O anc).entryOrient K hK) ∧
      (visitNode hA cp arb n O anc).afterStep1 K hK =
        K.step1Orient ((visitNode hA cp arb n O anc).entryOrient K hK)
          ((visitNode hA cp arb n O anc).reservedOrient K hK) := by
  intro N
  induction N with
  | zero => intro n hn; have := size_pos n.subtree; omega
  | succ N ih =>
    intro n hn O anc K hK
    obtain ⟨hp, he, hs⟩ := vn_self hA cp arb n O anc
    by_cases h : n.IsNonLeaf
    · have S := internalSetup hWF n h
      obtain ⟨hL, hR, -, -, -, -⟩ :=
        vn_internal hA cp arb n O anc h (castL_eq S) (castR_eq S) S.hLp S.hRp S.hLR
      rcases child_cases n K h S.hLp S.hRp hK with rfl | hLK | hRK
      · rw [hp, he, hs]
        exact ⟨rfl, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := hL K hK hLK
        rw [h1, h2, h3]
        exact ih _ (by have := S.hLs; omega) _ _ K hLK
      · obtain ⟨h1, h2, h3⟩ := hR K hK hRK
        rw [h1, h2, h3]
        exact ih _ (by have := S.hRs; omega) _ _ K hRK
    · obtain rfl := leaf_desc_eq H n K h hK
      rw [hp, he, hs]
      exact ⟨rfl, rfl⟩

end SweepInternal

/-! ### entry/exit and leaf trace theorems for `visitNode`. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
  (hA : H.IsAligned) (cp : ValidOrientChooser H) (arb : UnreservedDirChooser G)

lemma node_interval_mono (hWF : WF H) {J K : H.Node} (h : J.path <+: K.path) :
    J.interval.left ≤ K.interval.left ∧ K.interval.right ≤ J.interval.right :=
  subtree_interval_mono H hWF J.path K.path J.mem K.mem h

lemma len_eq (I : Interval T) : I.left + I.length = I.right := by
  unfold Interval.length; have := I.lt; omega

lemma len_pos (I : Interval T) : 0 < I.length := by
  unfold Interval.length; have := I.lt; omega

lemma not_both_children {n K : H.Node} {h : n.IsNonLeaf} (S : InternalSetup n h)
    (hL : (n.leftChild h).path <+: K.path) (hR : (n.rightChild h).path <+: K.path) : False := by
  have hlen : (n.leftChild h).path.length = (n.rightChild h).path.length := by
    rw [S.hLp, S.hRp]; simp
  have hpre := List.prefix_of_prefix_length_le hL hR (le_of_eq hlen)
  have heq := hpre.eq_of_length hlen
  rw [S.hLp, S.hRp] at heq
  simp at heq

/-- Trace facts L4, L5: exit orientation and entry orientations of children. -/
theorem trace_entry (hWF : WF H) : ∀ (N : ℕ) (n : H.Node), n.subtree.size ≤ N →
    ∀ (O : Orientation (extendedSeq G n.interval.leftFin))
      (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)),
      (∀ (s : Fin (extendedLen T)) (_ : s.val + 1 = n.interval.right)
          (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right),
          (visitNode hA cp arb n O anc).exitOrient.dir =
            ((visitNode hA cp arb n O anc).afterStep s h1 h2).dir) ∧
      (∀ (K : H.Node) (hK : n.path <+: K.path) (hi : K.IsNonLeaf)
          (hKL : n.path <+: (K.leftChild hi).path),
          ((visitNode hA cp arb n O anc).entryOrient (K.leftChild hi) hKL).dir =
            ((visitNode hA cp arb n O anc).afterStep1 K hK).dir) ∧
      (∀ (K : H.Node) (_ : n.path <+: K.path) (hi : K.IsNonLeaf)
          (hKR : n.path <+: (K.rightChild hi).path)
          (s : Fin (extendedLen T)) (_ : s.val + 1 = (K.rightChild hi).interval.left)
          (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right),
          ((visitNode hA cp arb n O anc).entryOrient (K.rightChild hi) hKR).dir =
            ((visitNode hA cp arb n O anc).afterStep s h1 h2).dir) := by
  intro N
  induction N with
  | zero => intro n hn; have := size_pos n.subtree; omega
  | succ N ih =>
    intro n hn O anc
    by_cases h : n.IsNonLeaf
    · have S := internalSetup hWF n h
      obtain ⟨hL, hR, -, hsL, hsR, hexit⟩ :=
        vn_internal hA cp arb n O anc h (castL_eq S) (castR_eq S) S.hLp S.hRp S.hLR
      have ihL := ih (n.leftChild h) (by have := S.hLs; omega)
        ((n.step1Orient O (cp n O)).cast (castL_eq S)) (anc ++ [⟨n, cp n O⟩])
      have ihR := ih (n.rightChild h) (by have := S.hRs; omega)
        ((visitNode hA cp arb (n.leftChild h) ((n.step1Orient O (cp n O)).cast (castL_eq S))
          (anc ++ [⟨n, cp n O⟩])).exitOrient.cast (castR_eq S)) (anc ++ [⟨n, cp n O⟩])
      have hLlt := (n.leftChild h).interval.lt
      have hRlt := (n.rightChild h).interval.lt
      have hl := S.hLl
      have hm := S.hLR
      have hr := S.hRr
      refine ⟨?_, ?_, ?_⟩
      · intro s hs h1 h2
        rw [hexit, ihR.1 s (by omega) (by omega) (by omega), hsR s h1 h2 (by omega) (by omega)]
      · intro K hK hi hKL
        rcases child_cases n K h S.hLp S.hRp hK with rfl | hLK | hRK
        · have hLL : (K.leftChild h).path <+: (K.leftChild hi).path := List.prefix_refl _
          rw [(hL (K.leftChild hi) hKL hLL).2.1, (vn_self hA cp arb K O anc).2.2]
          have := (vn_self hA cp arb (K.leftChild h)
            ((K.step1Orient O (cp K O)).cast (castL_eq S)) (anc ++ [⟨K, cp K O⟩])).2.1
          rw [this]
          rfl
        · have SK := internalSetup hWF K hi
          have hLKL : (n.leftChild h).path <+: (K.leftChild hi).path := by
            rw [SK.hLp]; exact hLK.trans (List.prefix_append _ _)
          rw [(hL (K.leftChild hi) hKL hLKL).2.1, (hL K hK hLK).2.2]
          exact ihL.2.1 K hLK hi hLKL
        · have SK := internalSetup hWF K hi
          have hRKL : (n.rightChild h).path <+: (K.leftChild hi).path := by
            rw [SK.hLp]; exact hRK.trans (List.prefix_append _ _)
          rw [(hR (K.leftChild hi) hKL hRKL).2.1, (hR K hK hRK).2.2]
          exact ihR.2.1 K hRK hi hRKL
      · intro K hK hi hKR s hs h1 h2
        rcases child_cases n K h S.hLp S.hRp hK with rfl | hLK | hRK
        · have hRR : (K.rightChild h).path <+: (K.rightChild hi).path := List.prefix_refl _
          rw [(hR (K.rightChild hi) hKR hRR).2.1]
          have := (vn_self hA cp arb (K.rightChild h)
            ((visitNode hA cp arb (K.leftChild h) ((K.step1Orient O (cp K O)).cast (castL_eq S))
              (anc ++ [⟨K, cp K O⟩])).exitOrient.cast (castR_eq S)) (anc ++ [⟨K, cp K O⟩])).2.1
          rw [this, cast_dir, ihL.1 s (by omega) (by omega) (by omega),
            hsL s h1 h2 (by omega) (by omega)]
        · have SK := internalSetup hWF K hi
          have hLKR : (n.leftChild h).path <+: (K.rightChild hi).path := by
            rw [SK.hRp]; exact hLK.trans (List.prefix_append _ _)
          have hKi := node_interval_mono hWF hLK
          have hKrl := SK.hLR
          have hKll := SK.hLl
          have hKllt := (K.leftChild hi).interval.lt
          have hKrlt := (K.rightChild hi).interval.lt
          have hKrr := SK.hRr
          rw [(hL (K.rightChild hi) hKR hLKR).2.1,
            ihL.2.2 K hLK hi hLKR s hs (by omega) (by omega),
            hsL s h1 h2 (by omega) (by omega)]
        · have SK := internalSetup hWF K hi
          have hRKR : (n.rightChild h).path <+: (K.rightChild hi).path := by
            rw [SK.hRp]; exact hRK.trans (List.prefix_append _ _)
          have hKi := node_interval_mono hWF hRK
          have hKrl := SK.hLR
          have hKll := SK.hLl
          have hKllt := (K.leftChild hi).interval.lt
          have hKrlt := (K.rightChild hi).interval.lt
          have hKrr := SK.hRr
          rw [(hR (K.rightChild hi) hKR hRKR).2.1,
            ihR.2.2 K hRK hi hRKR s hs (by omega) (by omega),
            hsR s h1 h2 (by omega) (by omega)]
    · have hle : n.interval.left + n.interval.length ≤ extendedLen T := by
        have := n.interval.lt; have := n.interval.right_le
        dsimp [Interval.length]; omega
      obtain ⟨-, -, -, hstep, hexit⟩ := vn_leaf hA cp arb n O anc h hle
      refine ⟨?_, ?_, ?_⟩
      · intro s hs h1 h2
        have hlt := n.interval.lt
        have hlen := len_eq n.interval
        have hpos := len_pos n.interval
        have hex := runLeafSteps_exit (anc ++ [⟨n, cp n O⟩]) arb n.interval.length n.interval.left
          hle (n.step1Orient O (cp n O)) hpos
        rw [hexit]
        refine hex.trans ?_
        rw [hstep s h1 h2 (by omega)]
        exact afterStep_congr _ (Fin.ext (by show n.interval.left + n.interval.length - 1 = s.val; omega))
          _ _ _ _
      · intro K hK hi
        obtain rfl := leaf_desc_eq H n K h hK
        exact absurd hi h
      · intro K hK hi
        obtain rfl := leaf_desc_eq H n K h hK
        exact absurd hi h

end SweepInternal

/-! ### the leaf-step trace theorem for `visitNode`. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a}
  (hA : H.IsAligned) (cp : ValidOrientChooser H) (arb : UnreservedDirChooser G)

/-- The previous orientation of a leaf step, as an existential. -/
lemma leaf_prev_exists (pp : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph))
    (start len : ℕ) (hle : start + len ≤ extendedLen T)
    (O : Orientation (extendedSeq G
      ⟨start, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)⟩))
    (s : Fin (extendedLen T)) (h1 : start ≤ s.val) (h2 : s.val < start + len) :
    ∃ O' : Orientation (extendedSeq G s.castSucc),
      ((runLeafSteps pp arb start len hle O).afterStep s h1 h2).dir =
        (leafStep pp arb s O').dir := by
  by_cases hs : s.val = start
  · obtain ⟨O', -, h⟩ := runLeafSteps_first pp arb start len hle O s h1 h2 hs
    exact ⟨O', h⟩
  · obtain ⟨O', -, h⟩ := runLeafSteps_next pp arb len start hle O s h1 h2 (by omega)
    exact ⟨O', h⟩

/-- Trace facts L6, L7 at leaves: persistence of surviving edges and reserved orientation directions of newly
inserted reserved edges. -/
theorem trace_leaf (hWF : WF H) : ∀ (N : ℕ) (n : H.Node), n.subtree.size ≤ N →
    ∀ (O : Orientation (extendedSeq G n.interval.leftFin))
      (anc : List (Σ K : H.Node, GraphOrientation K.reservedMultigraph)),
      (∀ y ∈ anc, y.1.path <+: n.path ∧ y.1 ≠ n) → (anc.map Sigma.fst).Nodup →
      ∀ (K : H.Node) (hK : n.path <+: K.path), ¬ K.IsNonLeaf →
      ∀ (s : Fin (extendedLen T)) (h1 : n.interval.left ≤ s.val) (h2 : s.val < n.interval.right),
        K.interval.left ≤ s.val → s.val < K.interval.right →
        (s.val = K.interval.left → ∀ u v, (extendedSeq G s.castSucc).Adj u v →
            (extendedSeq G s.succ).Adj u v →
            (((visitNode hA cp arb n O anc).afterStep s h1 h2).dir u v ↔
              ((visitNode hA cp arb n O anc).afterStep1 K hK).dir u v)) ∧
        (∀ (s' : Fin (extendedLen T)) (_ : s'.val + 1 = s.val)
            (h1' : n.interval.left ≤ s'.val) (h2' : s'.val < n.interval.right),
            K.interval.left ≤ s'.val → ∀ u v, (extendedSeq G s.castSucc).Adj u v →
            (extendedSeq G s.succ).Adj u v →
            (((visitNode hA cp arb n O anc).afterStep s h1 h2).dir u v ↔
              ((visitNode hA cp arb n O anc).afterStep s' h1' h2').dir u v)) ∧
        (∀ (hsT : s.val < T) (x : Σ J : H.Node, GraphOrientation J.reservedMultigraph),
            (x ∈ anc ∨ ∃ (J : H.Node) (hJ : n.path <+: J.path), J.path <+: K.path ∧
              x = ⟨J, (visitNode hA cp arb n O anc).reservedOrient J hJ⟩) →
            ∀ (hres : x.1.IsReserved ⟨s.val, hsT⟩),
            ((visitNode hA cp arb n O anc).afterStep s h1 h2).dir
              (x.2.tail ⟨⟨s.val, hsT⟩, hres⟩) (x.2.head ⟨⟨s.val, hsT⟩, hres⟩)) := by
  intro N
  induction N with
  | zero => intro n hn; have := size_pos n.subtree; omega
  | succ N ih =>
    intro n hn O anc hanc hnd K hK hKleaf s h1 h2 hsK1 hsK2
    obtain ⟨hp, he, hs1⟩ := vn_self hA cp arb n O anc
    by_cases h : n.IsNonLeaf
    · have S := internalSetup hWF n h
      obtain ⟨hL, hR, -, hsL, hsR, -⟩ :=
        vn_internal hA cp arb n O anc h (castL_eq S) (castR_eq S) S.hLp S.hRp S.hLR
      have hanc' : ∀ (c : H.Node), c.path = n.path ++ [HierarchyBranch.left] ∨
          c.path = n.path ++ [HierarchyBranch.right] →
          ∀ y ∈ anc ++ [⟨n, cp n O⟩], y.1.path <+: c.path ∧ y.1 ≠ c := by
        intro c hc y hy
        have hnc : n.path <+: c.path := by
          rcases hc with hc | hc <;> rw [hc] <;> exact List.prefix_append _ _
        have hlenc : n.path.length < c.path.length := by
          rcases hc with hc | hc <;> rw [hc] <;> simp
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨hy1, _⟩ := hanc y hy
          refine ⟨hy1.trans hnc, ?_⟩
          rintro rfl
          have := hy1.length_le
          omega
        · simp only [List.mem_singleton] at hy
          subst hy
          refine ⟨hnc, ?_⟩
          intro hnceq
          have : n.path = c.path := congrArg Hierarchy.Node.path hnceq
          rw [this] at hlenc
          exact lt_irrefl _ hlenc
      have hnd' : ((anc ++ [(⟨n, cp n O⟩ : Σ K : H.Node, GraphOrientation K.reservedMultigraph)]).map
          Sigma.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro y hy z hz
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hz
        subst hz
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
        exact (hanc y' hy').2
      have hKn : K ≠ n := by rintro rfl; exact hKleaf h
      rcases child_cases n K h S.hLp S.hRp hK with hKeq | hLK | hRK
      · exact absurd hKeq hKn
      · have hKi := node_interval_mono hWF hLK
        have hLlt := (n.leftChild h).interval.lt
        have hl := S.hLl
        have hm := S.hLR
        have ihL := ih (n.leftChild h) (by have := S.hLs; omega)
          ((n.step1Orient O (cp n O)).cast (castL_eq S)) (anc ++ [⟨n, cp n O⟩])
          (hanc' _ (Or.inl S.hLp)) hnd' K hLK hKleaf s (by omega) (by omega) hsK1 hsK2
        have hstepL := hsL s h1 h2 (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro hsl u v hu hv
          rw [hstepL, (hL K hK hLK).2.2]
          exact ihL.1 hsl u v hu hv
        · intro s' hs' h1' h2' hs'K u v hu hv
          rw [hstepL, hsL s' h1' h2' (by omega) (by omega)]
          exact ihL.2.1 s' hs' (by omega) (by omega) hs'K u v hu hv
        · intro hsT x hx hres
          rw [hstepL]
          apply ihL.2.2 hsT x _ hres
          rcases hx with hx | ⟨J, hJ, hJK, rfl⟩
          · exact Or.inl (List.mem_append_left _ hx)
          · rcases child_cases n J h S.hLp S.hRp hJ with rfl | hLJ | hRJ
            · left
              rw [hp]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            · right
              exact ⟨J, hLJ, hJK, by rw [(hL J hJ hLJ).1]⟩
            · exact absurd (not_both_children S hLK (hRJ.trans hJK)) id
      · have hKi := node_interval_mono hWF hRK
        have hRlt := (n.rightChild h).interval.lt
        have hr := S.hRr
        have hm := S.hLR
        have ihR := ih (n.rightChild h) (by have := S.hRs; omega)
          ((visitNode hA cp arb (n.leftChild h) ((n.step1Orient O (cp n O)).cast (castL_eq S))
            (anc ++ [⟨n, cp n O⟩])).exitOrient.cast (castR_eq S)) (anc ++ [⟨n, cp n O⟩])
          (hanc' _ (Or.inr S.hRp)) hnd' K hRK hKleaf s (by omega) (by omega) hsK1 hsK2
        have hstepR := hsR s h1 h2 (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro hsl u v hu hv
          rw [hstepR, (hR K hK hRK).2.2]
          exact ihR.1 hsl u v hu hv
        · intro s' hs' h1' h2' hs'K u v hu hv
          rw [hstepR, hsR s' h1' h2' (by omega) (by omega)]
          exact ihR.2.1 s' hs' (by omega) (by omega) hs'K u v hu hv
        · intro hsT x hx hres
          rw [hstepR]
          apply ihR.2.2 hsT x _ hres
          rcases hx with hx | ⟨J, hJ, hJK, rfl⟩
          · exact Or.inl (List.mem_append_left _ hx)
          · rcases child_cases n J h S.hLp S.hRp hJ with rfl | hLJ | hRJ
            · left
              rw [hp]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            · exact absurd (not_both_children S (hLJ.trans hJK) hRK) id
            · right
              exact ⟨J, hRJ, hJK, by rw [(hR J hJ hRJ).1]⟩
    · obtain rfl := leaf_desc_eq H n K h hK
      have hle : K.interval.left + K.interval.length ≤ extendedLen T := by
        have := K.interval.lt; have := K.interval.right_le
        dsimp [Interval.length]; omega
      obtain ⟨-, -, -, hstep, -⟩ := vn_leaf hA cp arb K O anc h hle
      have hlt := K.interval.lt
      have h2' : s.val < K.interval.left + K.interval.length := by
        dsimp [Interval.length]; omega
      have hs1' : (visitNode hA cp arb K O anc).afterStep1 K hK = K.step1Orient O (cp K O) := hs1
      refine ⟨?_, ?_, ?_⟩
      · intro hsl u v hu hv
        rw [hstep s h1 h2 h2', hs1']
        obtain ⟨O', hO', hdir⟩ := runLeafSteps_first (anc ++ [⟨K, cp K O⟩]) arb K.interval.left
          K.interval.length hle (K.step1Orient O (cp K O)) s h1 h2' hsl
        rw [hdir, leafStep_persist _ _ s O' u v hu hv, hO']
      · intro s' hs' h1' h2'' _ u v hu hv
        rw [hstep s h1 h2 h2', hstep s' h1' h2'' (by omega)]
        obtain ⟨O', hO', hdir⟩ := runLeafSteps_next (anc ++ [⟨K, cp K O⟩]) arb K.interval.length
          K.interval.left hle (K.step1Orient O (cp K O)) s h1 h2' (by omega)
        rw [hdir, leafStep_persist _ _ s O' u v hu hv, hO']
        rw [afterStep_congr _ (Fin.ext (by show s.val - 1 = s'.val; omega)) _ _ h1' (by omega)]
      · intro hsT x hx hres
        rw [hstep s h1 h2 h2']
        obtain ⟨O', hdir⟩ := leaf_prev_exists arb (anc ++ [⟨K, cp K O⟩]) K.interval.left
          K.interval.length hle (K.step1Orient O (cp K O)) s h1 h2'
        rw [hdir]
        have hxmem : x ∈ anc ++ [⟨K, cp K O⟩] := by
          rcases hx with hx | ⟨J, hJ, hJK, rfl⟩
          · exact List.mem_append_left _ hx
          · have hJeq : J = K := node_eq_of_path_eq (List.IsPrefix.eq_of_length_le hJK hJ.length_le)
            subst hJeq
            have hpJ : (visitNode hA cp arb J O anc).reservedOrient J hJ = cp J O := hp
            rw [hpJ]
            exact List.mem_append_right _ (List.mem_singleton_self _)
        refine leafStep_inserted (anc ++ [⟨K, cp K O⟩]) arb s O' hsT x hxmem hres ?_
        intro y hy hyres
        have hpath : ∀ z ∈ anc ++ [⟨K, cp K O⟩], z.1.path <+: K.path := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact (hanc z hz).1
          · simp only [List.mem_singleton] at hz; subst hz; exact List.prefix_refl _
        have hyx : y.1 = x.1 := reserved_unique_on_path hWF (hpath y hy) (hpath x hxmem) hyres hres
        have hndK : ((anc ++ [(⟨K, cp K O⟩ : Σ K : H.Node, GraphOrientation K.reservedMultigraph)]).map
            Sigma.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, ?_⟩
          intro y₂ hy₂ z₂ hz₂
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hz₂
          rw [hz₂]
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy₂
          exact (hanc y' hy').2
        exact List.inj_on_of_nodup_map hndK hy hxmem hyx

end SweepInternal

/-! ### global trace facts for `runSweep` and Step 1 lemmas. -/

namespace SweepInternal

open scoped Classical

section Step1

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

/-- Step 1 does not change an edge with no live lifetime reserved at the node. -/
theorem step1_dir_iff_of_not_reserved (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) (π : GraphOrientation t.reservedMultigraph)
    (u v : V) (hnot : ∀ s : Fin T, IsLiveAt G s t.interval.left → IsInsertionAt G s s(u, v) →
      ¬ t.IsReserved s) :
    (t.step1Orient O π).dir u v ↔ O.dir u v := by
  have hnone : t.liveReservedEdge s(u, v) = none := by
    unfold Hierarchy.liveReservedEdge
    rw [dif_neg]
    rintro ⟨s, hl, hi, hr⟩
    exact hnot s hl hi hr
  show ((extendedSeq G t.interval.leftFin).Adj u v ∧ _) ↔ _
  rw [hnone]
  exact ⟨fun h => h.2, fun h => ⟨O.dir_imp_adj h, h⟩⟩

/-- Step 1 directs every live reserved edge as in the chosen orientation. -/
theorem step1_dir_of_reserved (hG : IsUpdateStream G) (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) (π : GraphOrientation t.reservedMultigraph)
    (e : t.reservedMultigraph.edgeSet) (hlive : IsLiveAt G e.1 t.interval.left) :
    (t.step1Orient O π).dir (π.tail e) (π.head e) := by
  have hins := (graphOrientation_insertion t π e).1
  have hmem := mem_edgeSet_of_isLiveAt hG (le_trans t.interval.lt.le t.interval.right_le)
    hins hlive
  have hex : ∃ s : Fin T, IsLiveAt G s t.interval.left ∧
      IsInsertionAt G s s(π.tail e, π.head e) ∧ t.IsReserved s :=
    ⟨e.1, hlive, hins, e.2⟩
  have hsome : t.liveReservedEdge s(π.tail e, π.head e) = some e := by
    unfold Hierarchy.liveReservedEdge
    rw [dif_pos hex]
    congr 1
    apply Subtype.ext
    exact isLiveAt_unique_of_edge hG hex.choose_spec.2.1 hex.choose_spec.1 hins hlive
  show ((extendedSeq G t.interval.leftFin).Adj _ _ ∧ _)
  rw [hsome]
  exact ⟨(SimpleGraph.mem_edgeSet _).mp hmem, rfl, rfl⟩

end Step1

section Root

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

omit [Fintype V] in
theorem wf_isAligned : ∀ (X : Hierarchy G a), WF X → X.IsAligned := by
  intro X
  induction X with
  | leaf => intro _; trivial
  | nonLeaf I B pe L R ihL ihR =>
    intro hX
    rcases hX with ⟨_, _, hl, hm, hr, hL, hR⟩
    exact ⟨hl, hm, hr, ihL hL, ihR hR⟩

theorem root_subtree : (hierarchy G a).rootNode.subtree = hierarchy G a :=
  subtree_nil _ _

theorem root_interval : (hierarchy G a).rootNode.interval = Interval.full T := by
  show (hierarchy G a).rootNode.subtree.interval = _
  rw [root_subtree]
  exact buildHierarchy_interval _ _ _ _

theorem root_avail : (hierarchy G a).rootNode.avail = Finset.univ := by
  show (hierarchy G a).rootNode.subtree.avail = _
  rw [root_subtree]
  exact buildHierarchy_avail _ _ _ _

theorem root_left : (hierarchy G a).rootNode.interval.left = 0 := by
  rw [root_interval]; rfl

theorem root_right : (hierarchy G a).rootNode.interval.right = extendedLen T := by
  rw [root_interval]; rfl

lemma root_cast :
    extendedSeq G 0 = extendedSeq G (hierarchy G a).rootNode.interval.leftFin := by
  congr 1; ext; exact root_left.symm

variable (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

/-- The root visit underlying `runSweep`. -/
noncomputable def rootRes : VisitResult (hierarchy G a).rootNode :=
  visitNode (wf_isAligned _ wf_hierarchy) cp arb (hierarchy G a).rootNode
    ((initSweepOrient G).cast root_cast) []

theorem runSweep_initOrient : (runSweep G a cp arb).initOrient = initSweepOrient G := rfl

theorem runSweep_entryOrient (I : (hierarchy G a).Node) :
    (runSweep G a cp arb).entryOrient I = (rootRes cp arb).entryOrient I List.nil_prefix := rfl

theorem runSweep_plan (I : (hierarchy G a).Node) :
    (runSweep G a cp arb).reservedOrient I = (rootRes cp arb).reservedOrient I List.nil_prefix := rfl

theorem runSweep_afterStep1 (I : (hierarchy G a).Node) :
    (runSweep G a cp arb).afterStep1 I = (rootRes cp arb).afterStep1 I List.nil_prefix := rfl

theorem runSweep_afterStep (s : Fin (extendedLen T))
    (h1 : (hierarchy G a).rootNode.interval.left ≤ s.val)
    (h2 : s.val < (hierarchy G a).rootNode.interval.right) :
    (runSweep G a cp arb).afterStep s = (rootRes cp arb).afterStep s h1 h2 := rfl

end Root

end SweepInternal

/-! ### global trace facts, agreement and validity. -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
  (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

theorem hier_aligned : (hierarchy G a).IsAligned := wf_isAligned _ wf_hierarchy

lemma root_bounds (s : Fin (extendedLen T)) :
    (hierarchy G a).rootNode.interval.left ≤ s.val ∧
      s.val < (hierarchy G a).rootNode.interval.right := by
  rw [root_left, root_right]; exact ⟨Nat.zero_le _, s.isLt⟩

/-! ### Global trace facts -/

theorem g_plan (I : (hierarchy G a).Node) :
    (runSweep G a cp arb).reservedOrient I = cp I ((runSweep G a cp arb).entryOrient I) :=
  (trace_step1 hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) [] I List.nil_prefix).1

theorem g_step1 (I : (hierarchy G a).Node) :
    (runSweep G a cp arb).afterStep1 I =
      I.step1Orient ((runSweep G a cp arb).entryOrient I) ((runSweep G a cp arb).reservedOrient I) :=
  (trace_step1 hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) [] I List.nil_prefix).2

theorem g_entry_root :
    ((runSweep G a cp arb).entryOrient (hierarchy G a).rootNode).dir =
      (initSweepOrient G).dir := by
  have h : (rootRes cp arb).entryOrient (hierarchy G a).rootNode List.nil_prefix =
      (initSweepOrient G).cast root_cast :=
    (vn_self hier_aligned cp arb _ ((initSweepOrient G).cast root_cast) []).2.1
  rw [runSweep_entryOrient, h]
  rfl

theorem g_entry_left (K : (hierarchy G a).Node) (hi : K.IsNonLeaf) :
    ((runSweep G a cp arb).entryOrient (K.leftChild hi)).dir =
      ((runSweep G a cp arb).afterStep1 K).dir :=
  (trace_entry hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) []).2.1 K List.nil_prefix hi List.nil_prefix

theorem g_entry_right (K : (hierarchy G a).Node) (hi : K.IsNonLeaf) (s : Fin (extendedLen T))
    (hs : s.val + 1 = (K.rightChild hi).interval.left) :
    ((runSweep G a cp arb).entryOrient (K.rightChild hi)).dir =
      ((runSweep G a cp arb).afterStep s).dir := by
  rw [runSweep_afterStep cp arb s (root_bounds s).1 (root_bounds s).2]
  exact (trace_entry hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) []).2.2 K List.nil_prefix hi List.nil_prefix s hs _ _

theorem g_leaf_first (K : (hierarchy G a).Node) (hleaf : ¬ K.IsNonLeaf) (s : Fin (extendedLen T))
    (hs : s.val = K.interval.left) (u v : V) (hu : (extendedSeq G s.castSucc).Adj u v)
    (hv : (extendedSeq G s.succ).Adj u v) :
    ((runSweep G a cp arb).afterStep s).dir u v ↔ ((runSweep G a cp arb).afterStep1 K).dir u v := by
  rw [runSweep_afterStep cp arb s (root_bounds s).1 (root_bounds s).2]
  have hlt := K.interval.lt
  exact (trace_leaf hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) [] (by simp) List.nodup_nil K List.nil_prefix hleaf s
    _ _ (le_of_eq hs.symm) (by omega)).1 hs u v hu hv

theorem g_leaf_next (K : (hierarchy G a).Node) (hleaf : ¬ K.IsNonLeaf) (s s' : Fin (extendedLen T))
    (hs' : s'.val + 1 = s.val) (hK1 : K.interval.left ≤ s'.val) (hK2 : s.val < K.interval.right)
    (u v : V) (hu : (extendedSeq G s.castSucc).Adj u v) (hv : (extendedSeq G s.succ).Adj u v) :
    ((runSweep G a cp arb).afterStep s).dir u v ↔ ((runSweep G a cp arb).afterStep s').dir u v := by
  rw [runSweep_afterStep cp arb s (root_bounds s).1 (root_bounds s).2,
    runSweep_afterStep cp arb s' (root_bounds s').1 (root_bounds s').2]
  exact (trace_leaf hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) [] (by simp) List.nodup_nil K List.nil_prefix hleaf s
    _ _ (by omega) hK2).2.1 s' hs' _ _ hK1 u v hu hv

theorem g_leaf_insert (K : (hierarchy G a).Node) (hleaf : ¬ K.IsNonLeaf) (s : Fin (extendedLen T))
    (hK1 : K.interval.left ≤ s.val) (hK2 : s.val < K.interval.right) (hsT : s.val < T)
    (J : (hierarchy G a).Node) (hJK : J.path <+: K.path) (hres : J.IsReserved ⟨s.val, hsT⟩) :
    ((runSweep G a cp arb).afterStep s).dir (((runSweep G a cp arb).reservedOrient J).tail ⟨⟨s.val, hsT⟩, hres⟩)
      (((runSweep G a cp arb).reservedOrient J).head ⟨⟨s.val, hsT⟩, hres⟩) := by
  rw [runSweep_afterStep cp arb s (root_bounds s).1 (root_bounds s).2]
  exact (trace_leaf hier_aligned cp arb wf_hierarchy _ (hierarchy G a).rootNode le_rfl
    ((initSweepOrient G).cast root_cast) [] (by simp) List.nodup_nil K List.nil_prefix hleaf s
    _ _ hK1 hK2).2.2 hsT ⟨J, (rootRes cp arb).reservedOrient J List.nil_prefix⟩
    (Or.inr ⟨J, List.nil_prefix, hJK, rfl⟩) hres

end SweepInternal

/-! ### agreement and validity (Lemma 8(i)). -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
  (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

omit [Fintype V] in
lemma agree_congr {t : Hierarchy G a} {π : GraphOrientation t.reservedMultigraph} {τ : ℕ}
    {Γ₁ Γ₂ : SimpleGraph V} {O₁ : Orientation Γ₁} {O₂ : Orientation Γ₂}
    (h : O₁.dir = O₂.dir) (h₁ : Agree t π τ O₁) : Agree t π τ O₂ := by
  intro e he; rw [← h]; exact h₁ e he

omit [Fintype V] in
lemma validOn_congr {k : ℕ} {B : Finset V} {Γ₁ Γ₂ : SimpleGraph V} {O₁ : Orientation Γ₁}
    {O₂ : Orientation Γ₂} (h : O₁.dir = O₂.dir) (h₁ : ValidOn k B O₁) : ValidOn k B O₂ :=
  validOn_congr_dir (fun v _ w _ => by rw [h]) h₁

lemma path_length_lt_child {K : (hierarchy G a).Node} {hi : K.IsNonLeaf}
    (SK : InternalSetup K hi) :
    K.path.length < (K.leftChild hi).path.length ∧ K.path.length < (K.rightChild hi).path.length := by
  rw [SK.hLp, SK.hRp]; simp

lemma ne_of_prefix_child {A K C : (hierarchy G a).Node} (hAK : A.path <+: K.path)
    (hlt : K.path.length < C.path.length) : A ≠ C := by
  rintro rfl
  have := hAK.length_le
  omega

/-- Step 1 at a strict descendant does not affect agreement with an ancestor's chosen orientation. -/
theorem agree_step1_preserve (hG : IsUpdateStream G) (A L : (hierarchy G a).Node)
    (hAL : A.path <+: L.path) (hne : A ≠ L)
    (h : Agree A.subtree ((runSweep G a cp arb).reservedOrient A) L.interval.left
      ((runSweep G a cp arb).entryOrient L)) :
    Agree A.subtree ((runSweep G a cp arb).reservedOrient A) L.interval.left
      ((runSweep G a cp arb).afterStep1 L) := by
  intro e he
  rw [g_step1]
  refine (step1_dir_iff_of_not_reserved L.subtree _ _ _ _ ?_).mpr (h e he)
  intro s hs hins hres
  have hins_e := (graphOrientation_insertion A.subtree ((runSweep G a cp arb).reservedOrient A) e).1
  have hse : s = e.1 := isLiveAt_unique_of_edge hG hins hs hins_e he
  subst hse
  exact hne (reserved_unique_on_path wf_hierarchy hAL (List.prefix_refl _) e.2 hres)

/-- After Step 1 of `Visit(A)`, every live lifetime reserved at `A` agrees with `π_A`. -/
theorem agree_base (hG : IsUpdateStream G) (A : (hierarchy G a).Node) :
    Agree A.subtree ((runSweep G a cp arb).reservedOrient A) A.interval.left
      ((runSweep G a cp arb).afterStep1 A) := by
  intro e he
  rw [g_step1]
  exact step1_dir_of_reserved hG A.subtree _ _ e he

/-- Agreement with an ancestor orientation propagates through `Visit(K)`. -/
theorem agree_prop (hG : IsUpdateStream G) (A : (hierarchy G a).Node) :
    ∀ (N : ℕ) (K : (hierarchy G a).Node), K.subtree.size ≤ N → A.path <+: K.path →
      Agree A.subtree ((runSweep G a cp arb).reservedOrient A) K.interval.left
        ((runSweep G a cp arb).afterStep1 K) →
      (∀ J : (hierarchy G a).Node, K.path <+: J.path →
        Agree A.subtree ((runSweep G a cp arb).reservedOrient A) J.interval.left
          ((runSweep G a cp arb).afterStep1 J)) ∧
      (∀ s : Fin (extendedLen T), K.interval.left ≤ s.val → s.val < K.interval.right →
        Agree A.subtree ((runSweep G a cp arb).reservedOrient A) (s.val + 1)
          ((runSweep G a cp arb).afterStep s)) := by
  intro N
  induction N with
  | zero => intro K hK; have := size_pos K.subtree; omega
  | succ N ih =>
    intro K hK hAK hbase
    by_cases hi : K.IsNonLeaf
    · have SK := internalSetup wf_hierarchy K hi
      have hlens := path_length_lt_child SK
      have hAL : A.path <+: (K.leftChild hi).path := by
        rw [SK.hLp]; exact hAK.trans (List.prefix_append _ _)
      have hAR : A.path <+: (K.rightChild hi).path := by
        rw [SK.hRp]; exact hAK.trans (List.prefix_append _ _)
      have hentryL : Agree A.subtree ((runSweep G a cp arb).reservedOrient A) (K.leftChild hi).interval.left
          ((runSweep G a cp arb).entryOrient (K.leftChild hi)) := by
        rw [SK.hLl]; exact agree_congr (g_entry_left cp arb K hi).symm hbase
      have hL1 := agree_step1_preserve cp arb hG A _ hAL (ne_of_prefix_child hAK hlens.1) hentryL
      obtain ⟨ihL1, ihL2⟩ := ih _ (by have := SK.hLs; omega) hAL hL1
      have hLlt := (K.leftChild hi).interval.lt
      have hRlt := (K.rightChild hi).interval.lt
      have hRle := (K.rightChild hi).interval.right_le
      have hm := SK.hLR
      have hl := SK.hLl
      have hr := SK.hRr
      let s₀ : Fin (extendedLen T) := ⟨(K.rightChild hi).interval.left - 1, by omega⟩
      have hs₀ : s₀.val + 1 = (K.rightChild hi).interval.left := by
        show (K.rightChild hi).interval.left - 1 + 1 = _; omega
      have hAg₀ := ihL2 s₀ (by show _ ≤ (K.rightChild hi).interval.left - 1; omega)
        (by show (K.rightChild hi).interval.left - 1 < _; omega)
      have hentryR : Agree A.subtree ((runSweep G a cp arb).reservedOrient A) (K.rightChild hi).interval.left
          ((runSweep G a cp arb).entryOrient (K.rightChild hi)) := by
        rw [← hs₀]; exact agree_congr (g_entry_right cp arb K hi s₀ hs₀).symm hAg₀
      have hR1 := agree_step1_preserve cp arb hG A _ hAR (ne_of_prefix_child hAK hlens.2) hentryR
      obtain ⟨ihR1, ihR2⟩ := ih _ (by have := SK.hRs; omega) hAR hR1
      refine ⟨?_, ?_⟩
      · intro J hKJ
        rcases child_cases K J hi SK.hLp SK.hRp hKJ with rfl | hLJ | hRJ
        · exact hbase
        · exact ihL1 J hLJ
        · exact ihR1 J hRJ
      · intro s hs1 hs2
        by_cases hsL : s.val < (K.leftChild hi).interval.right
        · exact ihL2 s (by omega) hsL
        · exact ihR2 s (by omega) (by omega)
    · refine ⟨fun J hKJ => by obtain rfl := leaf_desc_eq _ K J hi hKJ; exact hbase, ?_⟩
      have key : ∀ (d : ℕ) (s : Fin (extendedLen T)), s.val = K.interval.left + d →
          s.val < K.interval.right →
          Agree A.subtree ((runSweep G a cp arb).reservedOrient A) (s.val + 1)
            ((runSweep G a cp arb).afterStep s) := by
        intro d
        induction d with
        | zero =>
          intro s hs hs2 e he
          rcases isLiveAt_succ_cases he with hnew | hold
          · obtain ⟨⟨ev, hev⟩, hmem⟩ := e
            simp only at hnew
            subst hnew
            exact g_leaf_insert cp arb K hi s (by omega) hs2 hev A hAK hmem
          · have hins := (graphOrientation_insertion A.subtree ((runSweep G a cp arb).reservedOrient A) e).1
            have hu := mem_edgeSet_of_isLiveAt hG (Nat.le_of_lt s.isLt) hins hold
            have hv := mem_edgeSet_of_isLiveAt hG s.isLt hins he
            rw [g_leaf_first cp arb K hi s (by omega) _ _ ((SimpleGraph.mem_edgeSet _).mp hu)
              ((SimpleGraph.mem_edgeSet _).mp hv)]
            have hsl : s.val = K.interval.left := by omega
            have hold' : IsLiveAt G e.1 K.interval.left := by rw [← hsl]; exact hold
            exact hbase e hold'
        | succ d ihd =>
          intro s hs hs2 e he
          rcases isLiveAt_succ_cases he with hnew | hold
          · obtain ⟨⟨ev, hev⟩, hmem⟩ := e
            simp only at hnew
            subst hnew
            exact g_leaf_insert cp arb K hi s (by omega) hs2 hev A hAK hmem
          · have hins := (graphOrientation_insertion A.subtree ((runSweep G a cp arb).reservedOrient A) e).1
            have hu := mem_edgeSet_of_isLiveAt hG (Nat.le_of_lt s.isLt) hins hold
            have hv := mem_edgeSet_of_isLiveAt hG s.isLt hins he
            let s' : Fin (extendedLen T) := ⟨s.val - 1, by have := s.isLt; omega⟩
            have hs' : s'.val + 1 = s.val := by show s.val - 1 + 1 = s.val; omega
            rw [g_leaf_next cp arb K hi s s' hs' (by show _ ≤ s.val - 1; omega) hs2 _ _
              ((SimpleGraph.mem_edgeSet _).mp hu) ((SimpleGraph.mem_edgeSet _).mp hv)]
            have := ihd s' (by show s.val - 1 = _; omega) (by show s.val - 1 < _; omega)
            rw [hs'] at this
            exact this e hold
      intro s hs1 hs2
      exact key (s.val - K.interval.left) s (by omega) hs2

end SweepInternal

/-! ### validity at every checkpoint (Lemma 8(i)). -/

namespace SweepInternal

open scoped Classical

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
  (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

/-- Step 1 keeps validity on the core. -/
theorem valid_core_after_step1 (K : (hierarchy G a).Node)
    (hvalid : ValidOn (4 * a) K.avail ((runSweep G a cp arb).entryOrient K)) :
    ValidOn (4 * a) K.core ((runSweep G a cp arb).afterStep1 K) := by
  have hcore : ValidOn (4 * a) K.core ((runSweep G a cp arb).entryOrient K) :=
    validOn_mono (core_subset_avail K.subtree) hvalid
  rw [g_step1]
  refine validOn_congr_dir (fun v hv w hw => ?_) hcore
  refine (step1_dir_iff_of_not_reserved K.subtree _ _ v w ?_).symm
  intro s _ hins hres
  obtain ⟨x, y, hins', _, _, _, hnot⟩ := reserved_endpoints K.subtree hres
  have he : s(x, y) = s(v, w) := isInsertionAt_unique_edge hins' hins
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot ⟨hv, hw⟩
  · exact hnot ⟨hw, hv⟩

/-- Validity on the available set propagates through `Visit(K)` (claim (*) of the paper). -/
theorem valid_prop (hG : IsBoundedArboricityStream G a)
    (hplan : ∀ I : (hierarchy G a).Node, I.IsValidOrientation ((runSweep G a cp arb).reservedOrient I))
    (hleafcore : ∀ K : (hierarchy G a).Node, ¬ K.IsNonLeaf → K.core.card ≤ 4 * a) :
    ∀ (N : ℕ) (K : (hierarchy G a).Node), K.subtree.size ≤ N →
      ValidOn (4 * a) K.avail ((runSweep G a cp arb).entryOrient K) →
      (∀ J : (hierarchy G a).Node, K.path <+: J.path →
        ValidOn (4 * a) K.avail ((runSweep G a cp arb).afterStep1 J)) ∧
      (∀ s : Fin (extendedLen T), K.interval.left ≤ s.val → s.val < K.interval.right →
        ValidOn (4 * a) K.avail ((runSweep G a cp arb).afterStep s)) := by
  have hU : IsUpdateStream G := hG.toIsUpdateStream
  intro N
  induction N with
  | zero => intro K hK; have := size_pos K.subtree; omega
  | succ N ih =>
    intro K hK hvalid
    obtain ⟨hAg1, hAg2⟩ := agree_prop cp arb hU K _ K le_rfl (List.prefix_refl _)
      (agree_base cp arb hU K)
    have hcoreA := valid_core_after_step1 cp arb K hvalid
    -- lifting validity from the core to the available set
    have liftJ : ∀ J : (hierarchy G a).Node, K.path <+: J.path →
        ValidOn (4 * a) K.core ((runSweep G a cp arb).afterStep1 J) →
        ValidOn (4 * a) K.avail ((runSweep G a cp arb).afterStep1 J) := by
      intro J hKJ hc
      have hJi := node_interval_mono wf_hierarchy hKJ
      have hJlt := J.interval.lt
      exact validOn_avail_of_core hU K.subtree _ (hplan K) J.interval.leftFin hJi.1
        (by show J.interval.left ≤ K.interval.right; omega) _ (hAg1 J hKJ) hc
    have liftS : ∀ s : Fin (extendedLen T), K.interval.left ≤ s.val → s.val < K.interval.right →
        ValidOn (4 * a) K.core ((runSweep G a cp arb).afterStep s) →
        ValidOn (4 * a) K.avail ((runSweep G a cp arb).afterStep s) := by
      intro s hs1 hs2 hc
      exact validOn_avail_of_core hU K.subtree _ (hplan K) s.succ
        (by show K.interval.left ≤ s.val + 1; omega) (by show s.val + 1 ≤ K.interval.right; omega)
        _ (hAg2 s hs1 hs2) hc
    by_cases hi : K.IsNonLeaf
    · have SK := internalSetup wf_hierarchy K hi
      have hLlt := (K.leftChild hi).interval.lt
      have hRlt := (K.rightChild hi).interval.lt
      have hRle := (K.rightChild hi).interval.right_le
      have hm := SK.hLR
      have hl := SK.hLl
      have hr := SK.hRr
      have hvalidL : ValidOn (4 * a) (K.leftChild hi).avail
          ((runSweep G a cp arb).entryOrient (K.leftChild hi)) := by
        rw [SK.hLa]; exact validOn_congr (g_entry_left cp arb K hi).symm hcoreA
      obtain ⟨ihL1, ihL2⟩ := ih _ (by have := SK.hLs; omega) hvalidL
      rw [SK.hLa] at ihL1 ihL2
      let s₀ : Fin (extendedLen T) := ⟨(K.rightChild hi).interval.left - 1, by omega⟩
      have hs₀ : s₀.val + 1 = (K.rightChild hi).interval.left := by
        show (K.rightChild hi).interval.left - 1 + 1 = _; omega
      have hvalidR : ValidOn (4 * a) (K.rightChild hi).avail
          ((runSweep G a cp arb).entryOrient (K.rightChild hi)) := by
        rw [SK.hRa]
        exact validOn_congr (g_entry_right cp arb K hi s₀ hs₀).symm
          (ihL2 s₀ (by show _ ≤ (K.rightChild hi).interval.left - 1; omega)
            (by show (K.rightChild hi).interval.left - 1 < _; omega))
      obtain ⟨ihR1, ihR2⟩ := ih _ (by have := SK.hRs; omega) hvalidR
      rw [SK.hRa] at ihR1 ihR2
      refine ⟨?_, ?_⟩
      · intro J hKJ
        apply liftJ J hKJ
        rcases child_cases K J hi SK.hLp SK.hRp hKJ with rfl | hLJ | hRJ
        · exact hcoreA
        · exact ihL1 J hLJ
        · exact ihR1 J hRJ
      · intro s hs1 hs2
        apply liftS s hs1 hs2
        by_cases hsL : s.val < (K.leftChild hi).interval.right
        · exact ihL2 s (by omega) hsL
        · exact ihR2 s (by omega) (by omega)
    · refine ⟨?_, ?_⟩
      · intro J hKJ
        obtain rfl := leaf_desc_eq _ K J hi hKJ
        exact liftJ J hKJ hcoreA
      · intro s hs1 hs2
        exact liftS s hs1 hs2 (validOn_of_card_le (hleafcore K hi) _)

end SweepInternal

/-! ### the flip bound (Lemma 8(ii)). -/

namespace SweepInternal

open scoped Classical

section Abstract

variable {V : Type*} [Fintype V]

/-- Opposite directions of two relations on an unordered pair. -/
def Opp (d₁ d₂ : V → V → Prop) (e : Sym2 V) : Prop := ∃ u v, e = s(u, v) ∧ d₁ u v ∧ d₂ v u

/-- Number of edges of `Γ₁ ∩ Γ₂` directed oppositely by `d₁` and `d₂`. -/
noncomputable def flipsB (Γ₁ Γ₂ : SimpleGraph V) (d₁ d₂ : V → V → Prop) : ℕ :=
  (Finset.univ.filter (fun e : Sym2 V => e ∈ Γ₁.edgeSet ∧ e ∈ Γ₂.edgeSet ∧ Opp d₁ d₂ e)).card

/-- Number of edges of `Γ` directed oppositely by `d₁` and `d₂`. -/
noncomputable def diffB (Γ : SimpleGraph V) (d₁ d₂ : V → V → Prop) : ℕ :=
  (Finset.univ.filter (fun e : Sym2 V => e ∈ Γ.edgeSet ∧ Opp d₁ d₂ e)).card

theorem flipsB_triangle (Γ₁ Γ₂ : SimpleGraph V) (d₁ d₃ : V → V → Prop) (O₂ : Orientation Γ₁) :
    flipsB Γ₁ Γ₂ d₁ d₃ ≤ diffB Γ₁ d₁ O₂.dir + flipsB Γ₁ Γ₂ O₂.dir d₃ := by
  unfold flipsB diffB
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
  obtain ⟨h1, h2, u, v, rfl, hd1, hd3⟩ := he
  rcases O₂.total ((SimpleGraph.mem_edgeSet _).mp h1) with h | h
  · exact Or.inr ⟨h1, h2, u, v, rfl, h, hd3⟩
  · exact Or.inl ⟨h1, u, v, rfl, hd1, h⟩

theorem flipsB_zero (Γ₁ Γ₂ : SimpleGraph V) (d₁ d₂ : V → V → Prop)
    (hpers : ∀ u v, Γ₁.Adj u v → Γ₂.Adj u v → (d₂ u v ↔ d₁ u v))
    (hasymm : ∀ u v, d₁ u v → ¬ d₁ v u) :
    flipsB Γ₁ Γ₂ d₁ d₂ = 0 := by
  unfold flipsB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e - ⟨h1, h2, u, v, rfl, hd1, hd2⟩
  have hadj1 : Γ₁.Adj v u := ((SimpleGraph.mem_edgeSet _).mp h1).symm
  have hadj2 : Γ₂.Adj v u := ((SimpleGraph.mem_edgeSet _).mp h2).symm
  exact hasymm u v hd1 ((hpers v u hadj1 hadj2).mp hd2)

end Abstract

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
  (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

/-- The recorded direction relation at snapshot `τ`. -/
noncomputable def Dr : ℕ → V → V → Prop
  | 0 => (runSweep G a cp arb).initOrient.dir
  | k + 1 => if h : k < extendedLen T then ((runSweep G a cp arb).afterStep ⟨k, h⟩).dir
      else fun _ _ => False

/-- The snapshot graph at a natural-number index. -/
def Gr (G : Fin (T + 1) → SimpleGraph V) (τ : ℕ) : SimpleGraph V :=
  G ⟨min τ T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Flips across step `τ + 1` of the recorded sequence. -/
noncomputable def fr (τ : ℕ) : ℕ := flipsB (Gr G τ) (Gr G (τ + 1)) (Dr cp arb τ) (Dr cp arb (τ + 1))

/-- Flips inside the visit of node `K`. -/
noncomputable def subFlips (K : (hierarchy G a).Node) : ℕ :=
  flipsB (Gr G K.interval.left) (Gr G (K.interval.left + 1))
    ((runSweep G a cp arb).entryOrient K).dir (Dr cp arb (K.interval.left + 1)) +
  ∑ τ ∈ Finset.Ico (K.interval.left + 1) K.interval.right, fr cp arb τ

lemma Dr_succ (s : Fin (extendedLen T)) :
    Dr cp arb (s.val + 1) = ((runSweep G a cp arb).afterStep s).dir := by
  show (if h : s.val < extendedLen T then _ else _) = _
  rw [dif_pos s.isLt]

lemma mem_nodes (n : (hierarchy G a).Node) : n ∈ (hierarchy G a).nodes := by
  unfold Hierarchy.nodes
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  exact ⟨⟨n.path, n.mem⟩, rfl⟩

lemma diff_le_step1FlipCount (K : (hierarchy G a).Node) :
    diffB (Gr G K.interval.left) ((runSweep G a cp arb).entryOrient K).dir
      ((runSweep G a cp arb).afterStep1 K).dir ≤ (runSweep G a cp arb).step1FlipCount K := by
  unfold diffB SweepExecution.step1FlipCount SweepExecution.step1ChangedEdges
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.2

theorem flips_prop : ∀ (N : ℕ) (K : (hierarchy G a).Node), K.subtree.size ≤ N →
    subFlips cp arb K ≤ ∑ J ∈ (hierarchy G a).nodes.filter (fun J => K.path <+: J.path),
      (runSweep G a cp arb).step1FlipCount J := by
  intro N
  induction N with
  | zero => intro K hK; have := size_pos K.subtree; omega
  | succ N ih =>
    intro K hK
    have hKmem : K ∈ (hierarchy G a).nodes.filter (fun J => K.path <+: J.path) :=
      Finset.mem_filter.mpr ⟨mem_nodes K, List.prefix_refl _⟩
    have htri := flipsB_triangle (Gr G K.interval.left) (Gr G (K.interval.left + 1))
      ((runSweep G a cp arb).entryOrient K).dir (Dr cp arb (K.interval.left + 1))
      ((runSweep G a cp arb).afterStep1 K)
    have hc := diff_le_step1FlipCount cp arb K
    have hKlt := K.interval.lt
    have hKle := K.interval.right_le
    by_cases hi : K.IsNonLeaf
    · have SK := internalSetup wf_hierarchy K hi
      have hLlt := (K.leftChild hi).interval.lt
      have hRlt := (K.rightChild hi).interval.lt
      have hm := SK.hLR
      have hl := SK.hLl
      have hr := SK.hRr
      have ihL := ih (K.leftChild hi) (by have := SK.hLs; omega)
      have ihR := ih (K.rightChild hi) (by have := SK.hRs; omega)
      -- first term of L
      have hfirstL : flipsB (Gr G K.interval.left) (Gr G (K.interval.left + 1))
          ((runSweep G a cp arb).afterStep1 K).dir (Dr cp arb (K.interval.left + 1)) =
          flipsB (Gr G (K.leftChild hi).interval.left) (Gr G ((K.leftChild hi).interval.left + 1))
            ((runSweep G a cp arb).entryOrient (K.leftChild hi)).dir
            (Dr cp arb ((K.leftChild hi).interval.left + 1)) := by
        rw [hl, g_entry_left cp arb K hi]
      -- middle term = first term of R
      let s₀ : Fin (extendedLen T) := ⟨(K.rightChild hi).interval.left - 1, by
        have := (K.rightChild hi).interval.right_le; omega⟩
      have hs₀ : s₀.val + 1 = (K.rightChild hi).interval.left := by
        show (K.rightChild hi).interval.left - 1 + 1 = _; omega
      have hmid : fr cp arb (K.rightChild hi).interval.left =
          flipsB (Gr G (K.rightChild hi).interval.left) (Gr G ((K.rightChild hi).interval.left + 1))
            ((runSweep G a cp arb).entryOrient (K.rightChild hi)).dir
            (Dr cp arb ((K.rightChild hi).interval.left + 1)) := by
        unfold fr
        rw [g_entry_right cp arb K hi s₀ hs₀, ← Dr_succ cp arb s₀, hs₀]
      -- split the sum
      have hsplit : ∑ τ ∈ Finset.Ico (K.interval.left + 1) K.interval.right, fr cp arb τ =
          (∑ τ ∈ Finset.Ico ((K.leftChild hi).interval.left + 1) (K.leftChild hi).interval.right,
            fr cp arb τ) + fr cp arb (K.rightChild hi).interval.left +
          ∑ τ ∈ Finset.Ico ((K.rightChild hi).interval.left + 1) (K.rightChild hi).interval.right,
            fr cp arb τ := by
        rw [hl, hr, ← hm]
        rw [← Finset.sum_Ico_consecutive _ (show K.interval.left + 1 ≤ (K.leftChild hi).interval.right by omega)
          (show (K.leftChild hi).interval.right ≤ K.interval.right by omega)]
        rw [Finset.sum_eq_sum_Ico_succ_bot (show (K.leftChild hi).interval.right < K.interval.right by omega)]
        ring
      -- sum over nodes
      have hdisj1 : Disjoint ((hierarchy G a).nodes.filter (fun J => (K.leftChild hi).path <+: J.path))
          ((hierarchy G a).nodes.filter (fun J => (K.rightChild hi).path <+: J.path)) := by
        rw [Finset.disjoint_left]
        intro J hJL hJR
        exact not_both_children SK (Finset.mem_filter.mp hJL).2 (Finset.mem_filter.mp hJR).2
      have hKnot : K ∉ (hierarchy G a).nodes.filter (fun J => (K.leftChild hi).path <+: J.path) ∪
          (hierarchy G a).nodes.filter (fun J => (K.rightChild hi).path <+: J.path) := by
        intro hmem
        have hlens := path_length_lt_child SK
        rcases Finset.mem_union.mp hmem with h | h
        · have := (Finset.mem_filter.mp h).2.length_le; omega
        · have := (Finset.mem_filter.mp h).2.length_le; omega
      have hsub : insert K ((hierarchy G a).nodes.filter (fun J => (K.leftChild hi).path <+: J.path) ∪
          (hierarchy G a).nodes.filter (fun J => (K.rightChild hi).path <+: J.path)) ⊆
          (hierarchy G a).nodes.filter (fun J => K.path <+: J.path) := by
        intro J hJ
        rcases Finset.mem_insert.mp hJ with rfl | hJ
        · exact hKmem
        · refine Finset.mem_filter.mpr ⟨mem_nodes J, ?_⟩
          rcases Finset.mem_union.mp hJ with h | h
          · have := (Finset.mem_filter.mp h).2
            rw [SK.hLp] at this
            exact (List.prefix_append _ _).trans this
          · have := (Finset.mem_filter.mp h).2
            rw [SK.hRp] at this
            exact (List.prefix_append _ _).trans this
      have hsum := Finset.sum_le_sum_of_subset (f := fun J => (runSweep G a cp arb).step1FlipCount J) hsub
      rw [Finset.sum_insert hKnot, Finset.sum_union hdisj1] at hsum
      unfold subFlips at ihL ihR ⊢
      rw [hsplit]
      rw [hfirstL] at htri
      rw [hmid]
      omega
    · -- leaf
      have hzero1 : flipsB (Gr G K.interval.left) (Gr G (K.interval.left + 1))
          ((runSweep G a cp arb).afterStep1 K).dir (Dr cp arb (K.interval.left + 1)) = 0 := by
        apply flipsB_zero
        · intro u v hu hv
          let s : Fin (extendedLen T) := ⟨K.interval.left, by omega⟩
          rw [show K.interval.left + 1 = s.val + 1 from rfl, Dr_succ cp arb s]
          exact g_leaf_first cp arb K hi s rfl u v hu hv
        · intro u v h1 h2
          exact ((runSweep G a cp arb).afterStep1 K).asymm h1 h2
      have hzero2 : ∑ τ ∈ Finset.Ico (K.interval.left + 1) K.interval.right, fr cp arb τ = 0 := by
        apply Finset.sum_eq_zero
        intro τ hτ
        rw [Finset.mem_Ico] at hτ
        let s : Fin (extendedLen T) := ⟨τ, by omega⟩
        let s' : Fin (extendedLen T) := ⟨τ - 1, by omega⟩
        have hτ' : τ = s'.val + 1 := by show τ = τ - 1 + 1; omega
        unfold fr
        apply flipsB_zero
        · intro u v hu hv
          rw [show τ + 1 = s.val + 1 from rfl, Dr_succ cp arb s, hτ', Dr_succ cp arb s']
          exact g_leaf_next cp arb K hi s s' (by show τ - 1 + 1 = τ; omega)
            (by show _ ≤ τ - 1; omega) (by show τ < _; omega) u v hu hv
        · intro u v h1 h2
          rw [hτ', Dr_succ cp arb s'] at h1 h2
          exact ((runSweep G a cp arb).afterStep s').asymm h1 h2
      have hsingle := Finset.single_le_sum (f := fun J => (runSweep G a cp arb).step1FlipCount J)
        (fun _ _ => Nat.zero_le _) hKmem
      unfold subFlips
      rw [hzero2]
      omega

end SweepInternal

/-! ### final assembly. -/

namespace SweepInternal

open scoped Classical

section Final

variable {V : Type*} [Fintype V] {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
  (cp : ValidOrientChooser (hierarchy G a)) (arb : UnreservedDirChooser G)

lemma offlineSeq_dir (k : ℕ) (hk : k < T + 1) :
    ((runSweep G a cp arb).offlineSeq ⟨k, hk⟩).dir = Dr cp arb k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hkT : k < extendedLen T := lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hk) (le_extendedLen T)
    show ((runSweep G a cp arb).afterStep ⟨k, hkT⟩).dir = Dr cp arb (k + 1)
    exact (Dr_succ cp arb ⟨k, hkT⟩).symm

lemma flipCount_eq :
    (runSweep G a cp arb).offlineSeq.flipCount = ∑ t : Fin T, fr cp arb t.val := by
  unfold OfflineSequence.flipCount OfflineSequence.flips
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.card_filter]
  unfold fr flipsB
  congr 1
  apply Finset.filter_congr
  intro e _
  have hg1 : G t.castSucc = Gr G t.val := by
    unfold Gr; congr 1; ext; simp only [Fin.val_castSucc]; omega
  have hg2 : G t.succ = Gr G (t.val + 1) := by
    unfold Gr; congr 1; ext; simp only [Fin.val_succ]; omega
  have hd1 : ((runSweep G a cp arb).offlineSeq t.castSucc).dir = Dr cp arb t.val :=
    offlineSeq_dir cp arb t.val _
  have hd2 : ((runSweep G a cp arb).offlineSeq t.succ).dir = Dr cp arb (t.val + 1) :=
    offlineSeq_dir cp arb (t.val + 1) _
  show (e ∈ (G t.castSucc).edgeSet ∧ e ∈ (G t.succ).edgeSet ∧
      ∃ u v, e = s(u, v) ∧ ((runSweep G a cp arb).offlineSeq t.castSucc).dir u v ∧
        ((runSweep G a cp arb).offlineSeq t.succ).dir v u) ↔
    (e ∈ (Gr G t.val).edgeSet ∧ e ∈ (Gr G (t.val + 1)).edgeSet ∧
      ∃ u v, e = s(u, v) ∧ Dr cp arb t.val u v ∧ Dr cp arb (t.val + 1) v u)
  rw [hd1, hd2, hg1, hg2]

lemma extendedLen_pos (T : ℕ) : 0 < extendedLen T := Nat.two_pow_pos _

lemma subFlips_root :
    subFlips cp arb (hierarchy G a).rootNode =
      ∑ τ ∈ Finset.range (extendedLen T), fr cp arb τ := by
  have hl := (root_left : (hierarchy G a).rootNode.interval.left = 0)
  have hr := (root_right : (hierarchy G a).rootNode.interval.right = extendedLen T)
  have hentry := g_entry_root cp arb
  unfold subFlips
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (extendedLen_pos T), hl, hr]
  congr 1
  unfold fr
  rw [hentry]
  rfl

theorem flips_bound :
    (runSweep G a cp arb).offlineSeq.flipCount ≤
      ∑ I ∈ (hierarchy G a).nodes, (runSweep G a cp arb).step1FlipCount I := by
  have h := flips_prop cp arb _ (hierarchy G a).rootNode le_rfl
  have hfilter : (hierarchy G a).nodes.filter
      (fun J => (hierarchy G a).rootNode.path <+: J.path) = (hierarchy G a).nodes :=
    Finset.filter_true_of_mem (fun J _ => List.nil_prefix)
  rw [hfilter, subFlips_root] at h
  refine le_trans ?_ h
  rw [flipCount_eq, Fin.sum_univ_eq_sum_range (fun τ => fr cp arb τ) T]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_extendedLen T))

omit [Fintype V] in
lemma extendedSeq_zero_eq_bot (hG : IsUpdateStream G) : extendedSeq G 0 = ⊥ := by
  have h : extendedSeq G 0 = G 0 := by simp [extendedSeq]
  rw [h]; exact hG.empty_init

theorem valid_all (hG : IsBoundedArboricityStream G a)
    (hplan : ∀ I : (hierarchy G a).Node, I.IsValidOrientation ((runSweep G a cp arb).reservedOrient I))
    (hleafcore : ∀ K : (hierarchy G a).Node, ¬ K.IsNonLeaf → K.core.card ≤ 4 * a) :
    ValidOn (4 * a) Finset.univ (runSweep G a cp arb).initOrient ∧
    (∀ J : (hierarchy G a).Node, ValidOn (4 * a) Finset.univ ((runSweep G a cp arb).afterStep1 J)) ∧
    (∀ s : Fin (extendedLen T), ValidOn (4 * a) Finset.univ ((runSweep G a cp arb).afterStep s)) := by
  have h0 : ValidOn (4 * a) Finset.univ (runSweep G a cp arb).initOrient :=
    validOn_of_empty_graph (extendedSeq_zero_eq_bot hG.toIsUpdateStream) _
  have hroot : ValidOn (4 * a) (hierarchy G a).rootNode.avail
      ((runSweep G a cp arb).entryOrient (hierarchy G a).rootNode) := by
    rw [root_avail]; exact validOn_congr (g_entry_root cp arb).symm h0
  obtain ⟨hA1, hX⟩ := valid_prop cp arb hG hplan hleafcore _ _ le_rfl hroot
  rw [root_avail] at hA1 hX
  exact ⟨h0, fun J => hA1 J List.nil_prefix, fun s => hX s (root_bounds s).1 (root_bounds s).2⟩

end Final

/-- Lemma 8 (Correctness of the sweep) (Section 4.1): for any execution of the sweep in which
Step 1 produces a valid orientation `π_I` of `M_I` at every interval `I`:
(i) at the start of the sweep and after every Step 1 and every leaf step, every vertex has
outdegree at most `4α` (in particular, `O_0, ..., O_T` are `4α`-orientations);
(ii) the recorded sequence `O_0, ..., O_T` has at most `∑_I ρ_I` flips. -/
theorem sweep_correctness_aux :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (chooseOrient : ValidOrientChooser (hierarchy G α)) (unres : UnreservedDirChooser G),
        (∀ I : (hierarchy G α).Node,
          I.IsValidOrientation ((runSweep G α chooseOrient unres).reservedOrient I)) →
        let S := runSweep G α chooseOrient unres
        ((∀ m : SweepCheckpoint (hierarchy G α), (S.orientAt m).IsKOrientation (4 * α)) ∧
          ∀ t : Fin (T + 1), (S.offlineSeq t).IsKOrientation (4 * α)) ∧
        S.offlineSeq.flipCount ≤ ∑ I ∈ (hierarchy G α).nodes, S.step1FlipCount I := by
  have h_lem_4 := single_interval_properties
  intro V _ T G a hG cp arb hplan
  have hleafcore : ∀ K : (hierarchy G a).Node, ¬ K.IsNonLeaf → K.core.card ≤ 4 * a := by
    intro K hK
    have hwf := wf_subtree _ wf_hierarchy K.path K.mem
    have hleaf : K.subtree.isNonLeaf = false := by simpa using hK
    rcases leaf_core_card K.subtree hwf hleaf with h | h
    · exact h
    · by_cases hne : K.core = ∅
      · show K.subtree.core.card ≤ 4 * a
        rw [show K.subtree.core = K.core from rfl, hne]
        simp
      · have hlt : a * K.core.card < 2 * K.interval.length := (h_lem_4 V T G a hG K).1 hne
        have hlen1 : K.interval.length = 1 := h
        have ha : 1 ≤ a := hG.ha_pos
        rw [hlen1] at hlt
        show K.subtree.core.card ≤ 4 * a
        rw [show K.subtree.core = K.core from rfl]
        nlinarith
  obtain ⟨h0, hA1, hX⟩ := valid_all cp arb hG hplan hleafcore
  refine ⟨⟨?_, ?_⟩, flips_bound cp arb⟩
  · intro m
    cases m with
    | start => exact validOn_univ_iff.mp h0
    | afterStep1 I => exact validOn_univ_iff.mp (hA1 I)
    | afterStep s => exact validOn_univ_iff.mp (hX s)
  · intro t
    rcases t with ⟨_ | k, hk⟩
    · exact validOn_univ_iff.mp h0
    · have hkT : k < extendedLen T :=
        lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hk) (le_extendedLen T)
      exact validOn_univ_iff.mp (hX ⟨k, hkT⟩)

end SweepInternal

/-- Lemma 8 (Correctness of the sweep) (Section 4.1): for any execution of the sweep in which
Step 1 produces a valid orientation `π_I` of `M_I` at every interval `I`:
(i) at the start of the sweep and after every Step 1 and every leaf step, every vertex has
outdegree at most `4α` (in particular, `O_0, ..., O_T` are `4α`-orientations);
(ii) the recorded sequence `O_0, ..., O_T` has at most `∑_I ρ_I` flips. -/
theorem sweep_correctness :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (chooseOrient : ValidOrientChooser (hierarchy G α)) (unres : UnreservedDirChooser G),
        (∀ I : (hierarchy G α).Node,
          I.IsValidOrientation ((runSweep G α chooseOrient unres).reservedOrient I)) →
        let S := runSweep G α chooseOrient unres
        ((∀ m : SweepCheckpoint (hierarchy G α), (S.orientAt m).IsKOrientation (4 * α)) ∧
          ∀ t : Fin (T + 1), (S.offlineSeq t).IsKOrientation (4 * α)) ∧
        S.offlineSeq.flipCount ≤ ∑ I ∈ (hierarchy G α).nodes, S.step1FlipCount I :=
  SweepInternal.sweep_correctness_aux

end DynamicOrientation
