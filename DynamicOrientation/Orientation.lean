import Mathlib
import DynamicOrientation.Stream
set_option autoImplicit false

/-! # Orientations, Offline Sequences, and Flips

Orientations of simple graphs and multigraphs, `k`-orientations, offline orientation sequences
`O_0, ..., O_T`, and flip counts (Sections 1--2). -/

namespace DynamicOrientation

/-- An orientation of a simple graph `G` directs every undirected edge `{u, v}` of `G` from one
endpoint (its tail) to the other (its head). `O.dir u v` means `{u, v}` is an edge of `G`
directed from tail `u` to head `v`. -/
structure Orientation {V : Type*} (G : SimpleGraph V) where
  /-- `dir u v` holds when `{u, v}` is an edge of `G` directed with tail `u` and head `v`. -/
  dir : V → V → Prop
  /-- Every directed edge is an edge of `G`. -/
  dir_imp_adj : ∀ ⦃u v : V⦄, dir u v → G.Adj u v
  /-- No edge is directed in both directions simultaneously. -/
  asymm : ∀ ⦃u v : V⦄, dir u v → ¬dir v u
  /-- Every edge of `G` is directed in at least one (hence exactly one) direction. -/
  total : ∀ ⦃u v : V⦄, G.Adj u v → dir u v ∨ dir v u

/-- The outdegree of a vertex `v` in an orientation `O` of a simple graph `G` on a finite vertex
set `V` is the number of edges having `v` as tail. -/
noncomputable def Orientation.outdegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (O : Orientation G) (v : V) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun w : V => O.dir v w)).card

/-- A `k`-orientation of a simple graph `G` is an orientation in which every vertex has outdegree
at most `k`. -/
def Orientation.IsKOrientation {V : Type*} [Fintype V] {G : SimpleGraph V}
    (O : Orientation G) (k : ℕ) : Prop :=
  ∀ v : V, O.outdegree v ≤ k

/-- An offline sequence `O_0, O_1, ..., O_T` specifies an orientation `O_t` of each snapshot `G_t`
and may depend on the entire update stream `G`. -/
def OfflineSequence {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) : Type _ :=
  (t : Fin (T + 1)) → Orientation (G t)

/-- Two orientations `O₁` of `G₁` and `O₂` of `G₂` assign opposite directions to an undirected
edge `e` when `e = {u, v}` is directed `u → v` in `O₁` and `v → u` in `O₂`. -/
def HasOppositeDirection {V : Type*} {G₁ G₂ : SimpleGraph V}
    (O₁ : Orientation G₁) (O₂ : Orientation G₂) (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ O₁.dir u v ∧ O₂.dir v u

/-- A flip of an offline sequence `O` is a pair `(t, e)` (where `t : Fin T` indexes the
`(t.val + 1)`-th update from `G_{t.castSucc}` to `G_{t.succ}`) such that `e` is present in both
`G_{t.castSucc}` and `G_{t.succ}` and has different directions in `O t.castSucc` and `O t.succ`.
Choosing the initial direction of a newly inserted edge does not count as a flip. -/
def OfflineSequence.IsFlip {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    (O : OfflineSequence G) (t : Fin T) (e : Sym2 V) : Prop :=
  e ∈ (G t.castSucc).edgeSet ∧ e ∈ (G t.succ).edgeSet ∧
    HasOppositeDirection (O t.castSucc) (O t.succ) e

/-- The finite set of all flips `(t, e)` of an offline sequence `O`. -/
noncomputable def OfflineSequence.flips {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} (O : OfflineSequence G) : Finset (Fin T × Sym2 V) :=
  open scoped Classical in
  Finset.univ.filter (fun p : Fin T × Sym2 V => O.IsFlip p.1 p.2)

/-- The total number of flips of an offline sequence `O`. -/
noncomputable def OfflineSequence.flipCount {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} (O : OfflineSequence G) : ℕ :=
  O.flips.card

/-- An orientation of a multigraph `M : Graph V E` directs each edge `e ∈ E(M)` independently
from one endpoint (its tail) to the other (its head). -/
structure GraphOrientation {V E : Type*} (M : Graph V E) where
  /-- The tail of each edge `e ∈ E(M)`. -/
  tail : M.edgeSet → V
  /-- The head of each edge `e ∈ E(M)`. -/
  head : M.edgeSet → V
  /-- The tail and head of each edge `e ∈ E(M)` are its two endpoints in `M`. -/
  isLink : ∀ e : M.edgeSet, M.IsLink e.1 (tail e) (head e)

/-- The outdegree of a vertex `v` in an orientation `O` of a finite-edge multigraph `M` is the
number of edges of `M` having `v` as tail (counting parallel edges with multiplicity). -/
noncomputable def GraphOrientation.outdegree {V E : Type*} {M : Graph V E}
    [Fintype M.edgeSet] (O : GraphOrientation M) (v : V) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun e : M.edgeSet => O.tail e = v)).card

/-- A `k`-orientation of a finite-edge multigraph `M` is an orientation in which every vertex has
outdegree at most `k`. -/
def GraphOrientation.IsKOrientation {V E : Type*} {M : Graph V E}
    [Fintype M.edgeSet] (O : GraphOrientation M) (k : ℕ) : Prop :=
  ∀ v : V, O.outdegree v ≤ k

end DynamicOrientation
