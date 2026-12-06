import Mathlib
import DynamicOrientation.Orientation
import DynamicOrientation.Intervals
set_option autoImplicit false

/-! # Top-Down Peeling Hierarchy and Valid Orientations

Iterative `3α`-peeling, the rooted binary peeling hierarchy (`V_I`, `C_I`, `P_I`, `E_I`, `M_I`),
the peeling orientation of `M_I`, terminal core sets (`X_I`, `N_I`) and sibling overlaps (`Y_I`),
and valid orientations of `M_I` satisfying (P1)--(P2) (Sections 3 and 4). -/

namespace DynamicOrientation

/-- The degree of a vertex `v` in a multigraph `M : Graph V E` with finite ambient edge type `E`,
counting parallel edges with multiplicity (and any loop twice). For a loopless multigraph such
as `𝒢_I[B]`, this equals the number of edges of `M` incident to `v`. -/
noncomputable def multigraphDegree {V E : Type*} [Fintype E] (M : Graph V E) (v : V) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun e : E => M.Inc e v)).card +
    (Finset.univ.filter (fun e : E => M.IsLoopAt e v)).card

/-- A completed `k`-peeling of the induced sub-multigraph `M[B]` of a multigraph `M : Graph V E`
on a finite vertex subset `B : Finset V`. It records a duplicate-free sequence `order` of
vertices of `B` removed one by one such that:
- when each vertex `order[i]` is selected for removal, its degree in `M` induced on the remaining
  vertices `B \ {order[0], ..., order[i-1]}` is at most `k` (counting parallel edges with
  multiplicity);
- when peeling stops, no remaining vertex has degree at most `k`, i.e., every surviving vertex
  in `B \ order` has degree strictly greater than `k` in `M[B \ order]`. -/
structure Peeling {V E : Type*} [Fintype E] (M : Graph V E) (B : Finset V) (k : ℕ) where
  /-- The sequence of removed vertices in the order in which they were peeled. -/
  order : List V
  /-- Each removed vertex is removed at most once. -/
  nodup : order.Nodup
  /-- Every removed vertex belongs to `B`. -/
  subset : ∀ v ∈ order, v ∈ B
  /-- When `order[i]` is removed, its degree among the remaining vertices
  `B \ {order[0], ..., order[i-1]}` is at most `k`. -/
  step_deg_le : ∀ (i : ℕ) (hi : i < order.length),
    multigraphDegree (M.induce ((B : Set V) \ {u : V | u ∈ order.take i})) (order[i]'hi) ≤ k
  /-- When peeling stops, every surviving vertex in `B \ order` has degree strictly greater
  than `k` in the remaining induced sub-multigraph `M[B \ order]`. -/
  core_deg_gt : ∀ v ∈ B, v ∉ order →
    k < multigraphDegree (M.induce ((B : Set V) \ {u : V | u ∈ order})) v

/-- The peeled set `D ⊆ B` of vertices removed during a peeling `p` of `M[B]`. -/
noncomputable def Peeling.peeled {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} (p : Peeling M B k) : Finset V :=
  open scoped Classical in
  B.filter (fun v => v ∈ p.order)

/-- The surviving `(k + 1)`-core `P = B \ D` of a peeling `p` of `M[B]`, consisting of all
vertices of `B` that survive peeling. -/
noncomputable def Peeling.core {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} (p : Peeling M B k) : Finset V :=
  open scoped Classical in
  B.filter (fun v => v ∉ p.order)

/-- In a peeling `p` of `M[B]`, `p.RemovedBefore u v` holds when `u, v ∈ B` and `u` was peeled
strictly earlier than `v`, treating vertices of the surviving core `p.core` as peeled last
(after all vertices of `p.peeled`). -/
def Peeling.RemovedBefore {V E : Type*} [Fintype E] {M : Graph V E}
    {B : Finset V} {k : ℕ} (p : Peeling M B k) (u v : V) : Prop :=
  u ∈ B ∧ v ∈ B ∧
    ((u ∈ p.order ∧ v ∉ p.order) ∨
      ∃ (i j : ℕ) (hi : i < p.order.length) (hj : j < p.order.length),
        i < j ∧ p.order[i] = u ∧ p.order[j] = v)

/-- Execute iterative `k`-peeling on `M[B]`: repeatedly select a remaining vertex whose degree
among the remaining vertices is at most `k` (counting parallel edges with multiplicity) and
remove it along with its incident edges, stopping when no such vertex exists. -/
noncomputable def peel {V E : Type*} [Fintype E] (M : Graph V E) (B : Finset V) (k : ℕ) :
    Peeling M B k :=
  letI : DecidableEq V := Classical.decEq V
  if h : ∃ v ∈ B, multigraphDegree (M.induce (B : Set V)) v ≤ k then
    let v := h.choose
    let hv_mem : v ∈ B := h.choose_spec.1
    let hv_deg : multigraphDegree (M.induce (B : Set V)) v ≤ k := h.choose_spec.2
    let B' : Finset V := B.erase v
    have hcard : B'.card < B.card := Finset.card_erase_lt_of_mem hv_mem
    let rest : Peeling M B' k := peel M B' k
    { order := v :: rest.order
      nodup := List.nodup_cons.mpr
        ⟨fun hv_in => (Finset.notMem_erase v B) (rest.subset v hv_in), rest.nodup⟩
      subset := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hv_mem
        · exact Finset.erase_subset v B (rest.subset w hw')
      step_deg_le := fun i hi => by
        cases i with
        | zero =>
          have hset : (B : Set V) \ {u : V | u ∈ (v :: rest.order).take 0} = (B : Set V) := by
            ext u
            simp
          rw [hset]
          exact hv_deg
        | succ j =>
          have hj : j < rest.order.length := Nat.lt_of_succ_lt_succ hi
          have hset :
              (B : Set V) \ {u : V | u ∈ (v :: rest.order).take (j + 1)} =
                (B' : Set V) \ {u : V | u ∈ rest.order.take j} := by
            ext u
            simp [B', and_assoc, and_left_comm, and_comm]
          rw [hset]
          exact rest.step_deg_le j hj
      core_deg_gt := fun w hwB hwNot => by
        have hne : w ≠ v := fun hEq => hwNot (hEq ▸ List.mem_cons_self ..)
        have hwB' : w ∈ B' := Finset.mem_erase.mpr ⟨hne, hwB⟩
        have hwNot' : w ∉ rest.order := fun hwIn => hwNot (List.mem_cons_of_mem v hwIn)
        have hset :
            (B : Set V) \ {u : V | u ∈ v :: rest.order} =
              (B' : Set V) \ {u : V | u ∈ rest.order} := by
          ext u
          simp [B', and_assoc, and_left_comm, and_comm]
        rw [hset]
        exact rest.core_deg_gt w hwB' hwNot' }
  else
    { order := []
      nodup := List.nodup_nil
      subset := fun _ hw => False.elim (List.not_mem_nil hw)
      step_deg_le := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
      core_deg_gt := fun w hwB _ => by
        have hset : (B : Set V) \ {u : V | u ∈ ([] : List V)} = (B : Set V) := by
          ext u
          simp
        rw [hset]
        exact Nat.lt_of_not_le (fun hle => h ⟨w, hwB, hle⟩) }
termination_by B.card

/-- Execute `3α`-peeling on the induced interval sub-multigraph `𝒢_I[B]` (noting that
`(intervalMultigraph G I).induce S` is definitionally `intervalSubmultigraph G I S`),
producing a removal order on the peeled set `D` and the surviving `(3α + 1)`-core `P ⊆ B`. -/
noncomputable def peelInterval {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (I : Interval T) (B : Finset V) (a : ℕ) :
    Peeling (intervalMultigraph G I) B (3 * a) :=
  peel (intervalMultigraph G I) B (3 * a)

/-- The surviving `(3α + 1)`-core of `𝒢_I[B]` obtained by `3α`-peeling `𝒢_I[B]`. -/
noncomputable def peelingCore {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (I : Interval T) (B : Finset V) (a : ℕ) : Finset V :=
  (peelInterval G I B a).core

/-- The peeled vertex set `B \ core` obtained by `3α`-peeling `𝒢_I[B]`. -/
noncomputable def peelingPeeled {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (I : Interval T) (B : Finset V) (a : ℕ) : Finset V :=
  (peelInterval G I B a).peeled

/-- A rooted binary tree of intervals representing the peeling hierarchy (or a subtree of it) for
an update stream `G` and arboricity parameter `α`. Each node stores its interval `I`, its set
`V_I ⊆ V` of available vertices, and a fixed `3α`-peeling of `𝒢_I[V_I]` (which records a fixed
removal order on the peeled set `P_I` and determines the surviving `(3α + 1)`-core `C_I`). -/
inductive Hierarchy {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) where
  /-- A leaf interval `I` with available vertices `V_I` and fixed `3α`-peeling of `𝒢_I[V_I]`. -/
  | leaf (interval : Interval T) (avail : Finset V)
      (peeling : Peeling (intervalMultigraph G interval) avail (3 * a))
  /-- An non-leaf interval `I` with available vertices `V_I`, fixed `3α`-peeling of `𝒢_I[V_I]`,
  and left and right child subtrees `L` and `R`. -/
  | nonLeaf (interval : Interval T) (avail : Finset V)
      (peeling : Peeling (intervalMultigraph G interval) avail (3 * a))
      (left right : Hierarchy G a)

/-- The interval `I = [ℓ, r]` at the root of a hierarchy tree (or subtree) `t`. -/
def Hierarchy.interval {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Interval T
  | .leaf I _ _ => I
  | .nonLeaf I _ _ _ _ => I

/-- The set `V_I ⊆ V` of available vertices at the root of a hierarchy tree (or subtree) `t`. -/
def Hierarchy.avail {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Finset V
  | .leaf _ B _ => B
  | .nonLeaf _ B _ _ _ => B

/-- The fixed `3α`-peeling of `𝒢_I[V_I]` (including its fixed removal order) at the root of `t`. -/
def Hierarchy.peeling {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    (t : Hierarchy G a) → Peeling (intervalMultigraph G t.interval) t.avail (3 * a)
  | .leaf _ _ p => p
  | .nonLeaf _ _ p _ _ => p

/-- Boolean predicate testing whether the root of `t` is a leaf of the hierarchy. -/
def Hierarchy.isLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Bool
  | .leaf _ _ _ => true
  | .nonLeaf _ _ _ _ _ => false

/-- Boolean predicate testing whether the root of `t` is an non-leaf interval of the hierarchy. -/
def Hierarchy.isNonLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Bool
  | .leaf _ _ _ => false
  | .nonLeaf _ _ _ _ _ => true

/-- Proposition stating that the root of `t` is a leaf of the hierarchy. -/
abbrev Hierarchy.IsLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : Prop :=
  t.isLeaf = true

/-- Proposition stating that the root of `t` is an non-leaf interval of the hierarchy. -/
abbrev Hierarchy.IsNonLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : Prop :=
  t.isNonLeaf = true

/-- The surviving `(3α + 1)`-core `C_I ⊆ V_I` obtained by peeling `𝒢_I[V_I]` at node `t`. -/
noncomputable def Hierarchy.core {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : Finset V :=
  t.peeling.core

/-- The peeled vertex set `P_I = V_I \ C_I` removed when peeling `𝒢_I[V_I]` at node `t`. -/
noncomputable def Hierarchy.peeled {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : Finset V :=
  t.peeling.peeled

/-- The finite set `E_I = E(𝒢_I[C_I])` of core edges at node `t`, consisting of all edges of
`𝒢_I[V_I]` with both endpoints in the core `C_I` (deferred to the children of `t`). -/
noncomputable def Hierarchy.coreEdges {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) : Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T =>
    s ∈ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet)

/-- The multigraph `M_I` on vertex set `V_I` formed by the lifetimes reserved at node `t`, i.e.,
all edges of `𝒢_I[V_I]` not in `E_I = E(𝒢_I[C_I])` (equivalently, those with at least one endpoint
in the peeled set `P_I = V_I \ C_I`). -/
noncomputable def Hierarchy.reservedMultigraph {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) : Graph V (Fin T) :=
  (intervalSubmultigraph G t.interval (t.avail : Set V)).deleteEdges
    (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet

/-- A lifetime `s : Fin T` is reserved at node `t` when it is an edge of `M_I`. -/
def Hierarchy.IsReserved {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (s : Fin T) : Prop :=
  s ∈ t.reservedMultigraph.edgeSet

/-- The finite set of lifetimes reserved at node `t` (the edge set of `M_I` as a `Finset`). -/
noncomputable def Hierarchy.reservedEdges {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    {a : ℕ} (t : Hierarchy G a) : Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T => t.IsReserved s)

/-- An edge `s` of `M_I` is a crossing edge at node `t` if one of its endpoints lies in the peeled
set `P_I` and the other lies in the core `C_I`. -/
def Hierarchy.IsCrossingEdge {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (s : Fin T) : Prop :=
  ∃ u v : V, t.reservedMultigraph.IsLink s u v ∧ u ∈ t.peeled ∧ v ∈ t.core

/-- An edge `s` of `M_I` lies inside `P_I` at node `t` if both of its endpoints lie in the peeled
set `P_I`. -/
def Hierarchy.IsInsidePeeled {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (s : Fin T) : Prop :=
  ∃ u v : V, t.reservedMultigraph.IsLink s u v ∧ u ∈ t.peeled ∧ v ∈ t.peeled

/-- Recursively build the peeling hierarchy subtree on a dyadic interval `I` of length `2 ^ j`
with available vertex set `B`. At `I`, perform `3α`-peeling of `𝒢_I[B]` and fix the resulting
removal order. Stop as a leaf if `|C_I| ≤ 4α` (or `j = 0`, i.e. `t_I = 1`, where Lemma 4(i) shows
`C_I = ∅` so `|C_I| = 0 ≤ 4α`); otherwise bisect `I` into its left half `L` and right half `R` of
length `2 ^ (j - 1)` and pass `C_I` as the available set to both children. -/
noncomputable def buildHierarchy {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    (j : ℕ) → (I : Interval T) → I.length = 2 ^ j → Finset V → Hierarchy G a
  | 0, I, _, B =>
      Hierarchy.leaf I B (peelInterval G I B a)
  | k + 1, I, hlen, B =>
      let p := peelInterval G I B a
      if p.core.card ≤ 4 * a then
        Hierarchy.leaf I B p
      else
        have heven : Even I.length := ⟨2 ^ k, by rw [hlen, pow_succ]; omega⟩
        let L := I.leftHalf heven
        let R := I.rightHalf heven
        have hlenL : L.length = 2 ^ k := by
          have hlt := I.lt
          dsimp [L, Interval.leftHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        have hlenR : R.length = 2 ^ k := by
          have hlt := I.lt
          dsimp [R, Interval.rightHalf, Interval.midpoint, Interval.length] at *
          rw [pow_succ] at hlen
          omega
        Hierarchy.nonLeaf I B p
          (buildHierarchy G a k L hlenL p.core)
          (buildHierarchy G a k R hlenR p.core)

/-- The peeling hierarchy for an update stream `G` on a finite vertex set `V` with arboricity
bound `a`, rooted at the full interval `[0, T']` with all vertices `V` available. -/
noncomputable def hierarchy {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) : Hierarchy G a :=
  buildHierarchy G a (Nat.clog 2 T) (Interval.full T)
    (by simp [Interval.length, Interval.full, extendedLen]) Finset.univ

/-- A left/right child step in a root-to-node path of a hierarchy tree. -/
inductive HierarchyBranch where
  | left
  | right
  deriving DecidableEq

/-- The finite set of root-to-node paths identifying all nodes in a hierarchy tree `H`. -/
def Hierarchy.nodePaths {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Finset (List HierarchyBranch)
  | .leaf _ _ _ => {[]}
  | .nonLeaf _ _ _ L R =>
      insert [] (L.nodePaths.image (List.cons .left) ∪ R.nodePaths.image (List.cons .right))

/-- The subtree of `H` rooted at the node reached by following a valid path `p ∈ H.nodePaths`. -/
def Hierarchy.subtree {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    (H : Hierarchy G a) → (p : List HierarchyBranch) → p ∈ H.nodePaths → Hierarchy G a
  | H, [], _ => H
  | .leaf _ _ _, _ :: _, hp => False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf _ _ _ L _, .left :: q, hp =>
      L.subtree q (by simpa [Hierarchy.nodePaths] using hp)
  | .nonLeaf _ _ _ _ R, .right :: q, hp =>
      R.subtree q (by simpa [Hierarchy.nodePaths] using hp)

/-- A node of a hierarchy tree `H`, uniquely identified by its root-to-node path. -/
structure Hierarchy.Node {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) where
  /-- The sequence of left/right child steps from the root of `H` to this node. -/
  path : List HierarchyBranch
  /-- Membership witnessing that `path` reaches a valid node in `H`. -/
  mem : path ∈ H.nodePaths
  deriving DecidableEq

/-- The root node of a hierarchy tree `H`. -/
def Hierarchy.rootNode {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) : H.Node :=
  ⟨[], by cases H <;> simp [Hierarchy.nodePaths]⟩

/-- The subtree of `H` rooted at node `n`. -/
def Hierarchy.Node.subtree {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Hierarchy G a :=
  H.subtree n.path n.mem

/-- The interval `I` associated with node `n`. -/
def Hierarchy.Node.interval {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Interval T :=
  n.subtree.interval

/-- The available vertex set `V_I` associated with node `n`. -/
def Hierarchy.Node.avail {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Finset V :=
  n.subtree.avail

/-- The fixed `3α`-peeling of `𝒢_I[V_I]` associated with node `n`. -/
def Hierarchy.Node.peeling {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) :
    Peeling (intervalMultigraph G n.interval) n.avail (3 * a) :=
  n.subtree.peeling

/-- Boolean predicate testing whether node `n` is a leaf. -/
def Hierarchy.Node.isLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Bool :=
  n.subtree.isLeaf

/-- Boolean predicate testing whether node `n` is an non-leaf interval. -/
def Hierarchy.Node.isNonLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Bool :=
  n.subtree.isNonLeaf

/-- Proposition stating that node `n` is a leaf of `H`. -/
abbrev Hierarchy.Node.IsLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Prop :=
  n.subtree.IsLeaf

/-- Proposition stating that node `n` is an non-leaf interval of `H`. -/
abbrev Hierarchy.Node.IsNonLeaf {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Prop :=
  n.subtree.IsNonLeaf

/-- The surviving `(3α + 1)`-core `C_I` at node `n`. -/
noncomputable def Hierarchy.Node.core {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Finset V :=
  n.subtree.core

/-- The peeled vertex set `P_I = V_I \ C_I` at node `n`. -/
noncomputable def Hierarchy.Node.peeled {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset V :=
  n.subtree.peeled

/-- The finite set `E_I = E(𝒢_I[C_I])` of deferred core edges at node `n`. -/
noncomputable def Hierarchy.Node.coreEdges {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset (Fin T) :=
  n.subtree.coreEdges

/-- The multigraph `M_I` on `V_I` of lifetimes reserved at node `n`. -/
noncomputable def Hierarchy.Node.reservedMultigraph {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) :
    Graph V (Fin T) :=
  n.subtree.reservedMultigraph

/-- A lifetime `s` is reserved at node `n` when it is an edge of `M_I`. -/
def Hierarchy.Node.IsReserved {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (s : Fin T) : Prop :=
  n.subtree.IsReserved s

/-- The finite set of lifetimes reserved at node `n`. -/
noncomputable def Hierarchy.Node.reservedEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset (Fin T) :=
  n.subtree.reservedEdges

/-- An edge `s` of `M_I` is a crossing edge at node `n` if one endpoint lies in `P_I` and the
other lies in `C_I`. -/
def Hierarchy.Node.IsCrossingEdge {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (s : Fin T) : Prop :=
  n.subtree.IsCrossingEdge s

/-- An edge `s` of `M_I` lies inside `P_I` at node `n` if both endpoints lie in `P_I`. -/
def Hierarchy.Node.IsInsidePeeled {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (s : Fin T) : Prop :=
  n.subtree.IsInsidePeeled s

/-- The finite set of all nodes of a hierarchy tree `H`. -/
def Hierarchy.nodes {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) : Finset H.Node :=
  H.nodePaths.attach.map ⟨fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

/-- The finite set of all non-leaf intervals of a hierarchy tree `H`. -/
def Hierarchy.nonLeafNodes {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) : Finset H.Node :=
  H.nodes.filter (fun n => n.IsNonLeaf)

/-- The finite set of all leaf intervals of a hierarchy tree `H`. -/
def Hierarchy.leafNodes {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (H : Hierarchy G a) : Finset H.Node :=
  H.nodes.filter (fun n => n.IsLeaf)

/-- The left child of an non-leaf interval `n` in a hierarchy tree `H`. -/
def Hierarchy.leftChild {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    (H : Hierarchy G a) → (n : H.Node) → n.IsNonLeaf → H.Node
  | .leaf _ _ _, ⟨[], _⟩, h =>
      False.elim (by
        simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
          Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h)
  | .leaf _ _ _, ⟨_ :: _, hp⟩, _ =>
      False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf _ _ _ L _, ⟨[], _⟩, _ =>
      ⟨[.left], by
        have hL : [] ∈ L.nodePaths := by cases L <;> simp [Hierarchy.nodePaths]
        simp [Hierarchy.nodePaths, hL]⟩
  | .nonLeaf _ _ _ L _, ⟨.left :: q, hp⟩, h =>
      let c := L.leftChild ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩ h
      ⟨.left :: c.path, by simp [Hierarchy.nodePaths, c.mem]⟩
  | .nonLeaf _ _ _ _ R, ⟨.right :: q, hp⟩, h =>
      let c := R.leftChild ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩ h
      ⟨.right :: c.path, by simp [Hierarchy.nodePaths, c.mem]⟩

/-- The right child of an non-leaf interval `n` in a hierarchy tree `H`. -/
def Hierarchy.rightChild {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    (H : Hierarchy G a) → (n : H.Node) → n.IsNonLeaf → H.Node
  | .leaf _ _ _, ⟨[], _⟩, h =>
      False.elim (by
        simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
          Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h)
  | .leaf _ _ _, ⟨_ :: _, hp⟩, _ =>
      False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf _ _ _ _ R, ⟨[], _⟩, _ =>
      ⟨[.right], by
        have hR : [] ∈ R.nodePaths := by cases R <;> simp [Hierarchy.nodePaths]
        simp [Hierarchy.nodePaths, hR]⟩
  | .nonLeaf _ _ _ L _, ⟨.left :: q, hp⟩, h =>
      let c := L.rightChild ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩ h
      ⟨.left :: c.path, by simp [Hierarchy.nodePaths, c.mem]⟩
  | .nonLeaf _ _ _ _ R, ⟨.right :: q, hp⟩, h =>
      let c := R.rightChild ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩ h
      ⟨.right :: c.path, by simp [Hierarchy.nodePaths, c.mem]⟩

/-- The left child of an non-leaf interval `n`. -/
def Hierarchy.Node.leftChild {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (h : n.IsNonLeaf) : H.Node :=
  H.leftChild n h

/-- The right child of an non-leaf interval `n`. -/
def Hierarchy.Node.rightChild {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (h : n.IsNonLeaf) : H.Node :=
  H.rightChild n h

/-- The optional left child of node `n` (`some` if `n` is internal, `none` if `n` is a leaf). -/
def Hierarchy.Node.leftChild? {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Option H.Node :=
  if h : n.IsNonLeaf then some (n.leftChild h) else none

/-- The optional right child of node `n` (`some` if `n` is internal, `none` if `n` is a leaf). -/
def Hierarchy.Node.rightChild? {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : Option H.Node :=
  if h : n.IsNonLeaf then some (n.rightChild h) else none

/-- The list of nodes on the path from the root of `H` down to node `n` (inclusive, ordered from
the root to `n`). -/
def Hierarchy.pathFromRoot {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    (H : Hierarchy G a) → H.Node → List H.Node
  | H, ⟨[], _⟩ => [H.rootNode]
  | .leaf _ _ _, ⟨_ :: _, hp⟩ => False.elim (by simp [Hierarchy.nodePaths] at hp)
  | .nonLeaf I B p L R, ⟨.left :: q, hp⟩ =>
      (Hierarchy.nonLeaf I B p L R).rootNode ::
        (L.pathFromRoot ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩).map (fun m =>
          ⟨.left :: m.path, by simp [Hierarchy.nodePaths, m.mem]⟩)
  | .nonLeaf I B p L R, ⟨.right :: q, hp⟩ =>
      (Hierarchy.nonLeaf I B p L R).rootNode ::
        (R.pathFromRoot ⟨q, by simpa [Hierarchy.nodePaths] using hp⟩).map (fun m =>
          ⟨.right :: m.path, by simp [Hierarchy.nodePaths, m.mem]⟩)

/-- The list of nodes on the path from the root of `H` down to node `n` (inclusive, ordered from
the root to `n`). -/
def Hierarchy.Node.pathFromRoot {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) : List H.Node :=
  H.pathFromRoot n

/-- For an edge `e` of the reserved multigraph `M_I` at node `t`, the ordered pair `(tail, head)`
of endpoints of `e` in `M_I` such that `tail` was peeled strictly earlier than `head` in the fixed
peeling order `t.peeling` (treating vertices of the surviving core `C_I` as peeled last). -/
noncomputable def Hierarchy.peelingEndpoints {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (e : t.reservedMultigraph.edgeSet) :
    { p : V × V // t.reservedMultigraph.IsLink e.1 p.1 p.2 ∧
      t.peeling.RemovedBefore p.1 p.2 } :=
  have hex : ∃ p : V × V, t.reservedMultigraph.IsLink e.1 p.1 p.2 ∧
      t.peeling.RemovedBefore p.1 p.2 := by
    obtain ⟨u, v, hlink⟩ := (t.reservedMultigraph.edge_mem_iff_exists_isLink e.1).mp e.2
    have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink e.1 u v ∧
        e.1 ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
      simpa [Hierarchy.reservedMultigraph] using hlink
    have hind : (intervalMultigraph G t.interval).IsLink e.1 u v ∧
        u ∈ (t.avail : Set V) ∧ v ∈ (t.avail : Set V) := by
      simpa [intervalSubmultigraph] using hdel.1
    have huB : u ∈ t.avail := hind.2.1
    have hvB : v ∈ t.avail := hind.2.2
    have hne : u ≠ v := fun hEq => hind.1.1.1 (by simpa [hEq])
    classical
    by_cases hu : u ∈ t.peeling.order
    · by_cases hv : v ∈ t.peeling.order
      · obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp hu
        obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv
        have hij : i ≠ j := by
          rintro rfl
          exact hne (hiu.symm.trans hjv)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact ⟨(u, v), hlink, huB, hvB, Or.inr ⟨i, j, hi, hj, hlt, hiu, hjv⟩⟩
        · exact ⟨(v, u), hlink.symm, hvB, huB, Or.inr ⟨j, i, hj, hi, hlt, hjv, hiu⟩⟩
      · exact ⟨(u, v), hlink, huB, hvB, Or.inl ⟨hu, hv⟩⟩
    · by_cases hv : v ∈ t.peeling.order
      · exact ⟨(v, u), hlink.symm, hvB, huB, Or.inl ⟨hv, hu⟩⟩
      · exfalso
        have huP : u ∈ t.core := by
          simp [Hierarchy.core, Peeling.core, huB, hu]
        have hvP : v ∈ t.core := by
          simp [Hierarchy.core, Peeling.core, hvB, hv]
        have hcoreLink : (intervalSubmultigraph G t.interval (t.core : Set V)).IsLink e.1 u v := by
          simpa [intervalSubmultigraph] using And.intro hind.1 (And.intro huP hvP)
        exact hdel.2 hcoreLink.edge_mem
  ⟨hex.choose, hex.choose_spec⟩

/-- The peeling orientation of the reserved multigraph `M_I` at node `t`, directing each edge of
`M_I` away from whichever endpoint was peeled earlier in the fixed peeling order `t.peeling`
(treating vertices of the surviving core `C_I` as peeled last). -/
noncomputable def Hierarchy.peelingOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) :
    GraphOrientation t.reservedMultigraph where
  tail e := (t.peelingEndpoints e).1.1
  head e := (t.peelingEndpoints e).1.2
  isLink e := (t.peelingEndpoints e).2.1

/-- An orientation `O` of `M_I` is the peeling orientation at node `t` when every edge of `M_I`
is directed away from whichever endpoint was peeled earlier in `t.peeling` (treating vertices of
`C_I` as peeled last). -/
def Hierarchy.IsPeelingOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : GraphOrientation t.reservedMultigraph) : Prop :=
  ∀ e : t.reservedMultigraph.edgeSet, t.peeling.RemovedBefore (O.tail e) (O.head e)

/-- For an edge `e` of `M_I` at node `n` of a hierarchy `H`, the ordered pair `(tail, head)` of
endpoints of `e` in `M_I` ordered by earlier peeling in `n.peeling`. -/
noncomputable def Hierarchy.Node.peelingEndpoints {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (e : n.reservedMultigraph.edgeSet) :
    { p : V × V // n.reservedMultigraph.IsLink e.1 p.1 p.2 ∧
      n.peeling.RemovedBefore p.1 p.2 } :=
  n.subtree.peelingEndpoints e

/-- The peeling orientation of the reserved multigraph `M_I` at node `n` of a hierarchy `H`,
directing each edge of `M_I` away from whichever endpoint was peeled earlier in `n.peeling`
(treating vertices of `C_I` as peeled last). -/
noncomputable def Hierarchy.Node.peelingOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) :
    GraphOrientation n.reservedMultigraph :=
  n.subtree.peelingOrientation

/-- An orientation `O` of `M_I` is the peeling orientation at node `n` of a hierarchy `H` when
every edge of `M_I` is directed away from whichever endpoint was peeled earlier in `n.peeling`
(treating vertices of `C_I` as peeled last). -/
abbrev Hierarchy.Node.IsPeelingOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : GraphOrientation n.reservedMultigraph) : Prop :=
  n.subtree.IsPeelingOrientation O

/-- The set `X_I` of core vertices that terminate at node `t`: for an non-leaf interval `I` with children
`L` and `R`, `X_I = C_I \ (C_L ∪ C_R)`; for a leaf `I`, `X_I = C_I` (treating the missing child
cores as empty). -/
noncomputable def Hierarchy.terminalVertices {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Finset V
  | .leaf _ _ p => p.core
  | .nonLeaf _ _ p L R => open scoped Classical in p.core \ (L.core ∪ R.core)

/-- The set `N_I` of core edges that terminate at node `t`: for an non-leaf interval `I` with
children `L` and `R`, `N_I = E_I \ (E_L ∪ E_R)`; for a leaf `I`, `N_I = E_I` (treating the missing
child lifetime sets as empty). -/
noncomputable def Hierarchy.terminalEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Finset (Fin T)
  | t@(.leaf _ _ _) => t.coreEdges
  | t@(.nonLeaf _ _ _ L R) => t.coreEdges \ (L.coreEdges ∪ R.coreEdges)

/-- The sibling overlap `Y_I = C_L ∩ C_R` of the children's cores at an non-leaf interval `t` with
children `L` and `R` (and `∅` at a leaf, treating the missing child cores as empty). -/
noncomputable def Hierarchy.siblingOverlap {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} :
    Hierarchy G a → Finset V
  | .leaf _ _ _ => ∅
  | .nonLeaf _ _ _ L R => open scoped Classical in L.core ∩ R.core

/-- The set `X_I` of core vertices that terminate at node `n` of a hierarchy `H`. -/
noncomputable def Hierarchy.Node.terminalVertices {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset V :=
  n.subtree.terminalVertices

/-- The set `N_I` of core edges that terminate at node `n` of a hierarchy `H`. -/
noncomputable def Hierarchy.Node.terminalEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset (Fin T) :=
  n.subtree.terminalEdges

/-- The sibling core overlap `Y_I = C_L ∩ C_R` at an non-leaf interval `n` of a hierarchy `H`
(and `∅` at a leaf). -/
noncomputable def Hierarchy.Node.siblingOverlap {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset V :=
  n.subtree.siblingOverlap

/-- Property (P1) for an orientation `O` of `M_I` at node `t`: every crossing edge of `M_I` points
from `P_I` into `C_I`. -/
def Hierarchy.SatisfiesP1 {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (O : GraphOrientation t.reservedMultigraph) : Prop :=
  ∀ e : t.reservedMultigraph.edgeSet, t.IsCrossingEdge e.1 →
    O.tail e ∈ t.peeled ∧ O.head e ∈ t.core

/-- Property (P2) for an orientation `O` of `M_I` at node `t`: every vertex of `P_I` has outdegree
at most `4α` in `M_I` (counting all edges of `M_I` simultaneously, including both edges inside
`P_I` and crossing edges from `P_I` to `C_I`, and counting parallel lifetimes with multiplicity). -/
def Hierarchy.SatisfiesP2 {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (O : GraphOrientation t.reservedMultigraph) : Prop :=
  open scoped Classical in
  ∀ v ∈ t.peeled, O.outdegree v ≤ 4 * a

/-- A valid orientation for node `t` is an orientation of the reserved multigraph `M_I` (directing each lifetime
independently and counting parallel lifetimes with multiplicity in outdegrees) satisfying:
(P1) every crossing edge points from `P_I` into `C_I`, and
(P2) every vertex of `P_I` has outdegree at most `4α` in `M_I`. -/
structure Hierarchy.IsValidOrientation {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) (O : GraphOrientation t.reservedMultigraph) : Prop where
  /-- (P1) Every crossing edge points from `P_I` into `C_I`. -/
  p1 : t.SatisfiesP1 O
  /-- (P2) Every vertex of `P_I` has outdegree at most `4α` in `M_I`. -/
  p2 : t.SatisfiesP2 O

/-- Property (P1) for an orientation `O` of `M_I` at node `n` of a hierarchy `H`. -/
abbrev Hierarchy.Node.SatisfiesP1 {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (O : GraphOrientation n.reservedMultigraph) : Prop :=
  n.subtree.SatisfiesP1 O

/-- Property (P2) for an orientation `O` of `M_I` at node `n` of a hierarchy `H`. -/
abbrev Hierarchy.Node.SatisfiesP2 {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (O : GraphOrientation n.reservedMultigraph) : Prop :=
  n.subtree.SatisfiesP2 O

/-- A valid orientation for node `n` of a hierarchy `H` is an orientation of `M_I` satisfying (P1) and (P2). -/
abbrev Hierarchy.Node.IsValidOrientation {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {H : Hierarchy G a} (n : H.Node) (O : GraphOrientation n.reservedMultigraph) : Prop :=
  n.subtree.IsValidOrientation O

end DynamicOrientation
