import Mathlib
import DynamicOrientation.SingleInterval
set_option autoImplicit false

/-! # Batched Shortest-Path Repair of Overfull Vertices

Initial orientation of `M_I` via rules (a)--(b), forced crossing edges `w_I`, future edges `f_I`,
initial excess `k_I`, shortest-path repair steps, and Lemma 9 (Section 4.2). -/

namespace DynamicOrientation

/-- An edge (lifetime) `s` of `M_I` at node `t` is a live edge if its lifetime is live at `G_ℓ`
(`ℓ = t.interval.left`). -/
def Hierarchy.IsLiveReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) (s : Fin T) : Prop :=
  t.IsReserved s ∧ IsLiveAt G s t.interval.left

/-- An edge (lifetime) `s` of `M_I` at node `t` is a future edge if its lifetime starts at a step
of `I` (i.e., `s.val + 1 ∈ I.steps = (ℓ, r]`). -/
def Hierarchy.IsFutureReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) (s : Fin T) : Prop :=
  t.IsReserved s ∧ s.val + 1 ∈ t.interval.steps

/-- The finite set of live edges of `M_I` at node `t`. -/
noncomputable def Hierarchy.liveReservedEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) : Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T => t.IsLiveReservedEdge s)

/-- The finite set of future edges of `M_I` at node `t`. -/
noncomputable def Hierarchy.futureReservedEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) : Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T => t.IsFutureReservedEdge s)

/-- The number `f_I` of future edges in `M_I` at node `t`. -/
noncomputable def Hierarchy.futureEdgeCount {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a) : ℕ :=
  t.futureReservedEdges.card

/-- The initial orientation of `M_I` at interval `t` formed from an entry orientation `O` of
`G_ℓ` using rules (a)--(b):
(a) every crossing edge and every future edge takes its direction from the peeling orientation
    (in particular, every crossing edge points from `P_I` into `C_I`);
(b) every live edge inside `P_I` keeps its current direction in `O`. -/
noncomputable def Hierarchy.initialOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) :
    GraphOrientation t.reservedMultigraph :=
  open scoped Classical in
  let P := t.peelingOrientation
  { tail := fun e =>
      if t.IsInsidePeeled e.1 ∧ IsLiveAt G e.1 t.interval.left then
        if O.dir (P.head e) (P.tail e) then P.head e else P.tail e
      else
        P.tail e
    head := fun e =>
      if t.IsInsidePeeled e.1 ∧ IsLiveAt G e.1 t.interval.left then
        if O.dir (P.head e) (P.tail e) then P.tail e else P.head e
      else
        P.head e
    isLink := fun e => by
      split_ifs
      · exact (P.isLink e).symm
      · exact P.isLink e
      · exact P.isLink e }

/-- A lifetime `s` is a forced crossing edge at node `t` (with respect to entry orientation `O` of `G_ℓ`) if
it is a live crossing edge of `M_I` that currently points out of `C_I` (from `C_I` into `P_I`) in
`O` and hence must be flipped under rule (a). -/
def Hierarchy.IsForcedCrossingEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) (s : Fin T) : Prop :=
  t.IsCrossingEdge s ∧ IsLiveAt G s t.interval.left ∧
    ∃ u v : V, t.reservedMultigraph.IsLink s u v ∧ u ∈ t.core ∧ v ∈ t.peeled ∧ O.dir u v

/-- The finite set of forced crossing edges at node `t` with respect to entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.forcedCrossingEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) : Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T => t.IsForcedCrossingEdge O s)

/-- The number `w_I` of forced crossing edges at node `t` with respect to entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.forcedCrossingCount {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) : ℕ :=
  (t.forcedCrossingEdges O).card

/-- The total excess `∑_{v ∈ P_I} max{0, d^+(v) - 4α}` of an orientation `π` of `M_I` at node `t`
(using natural-number truncated subtraction `π.outdegree v - 4 * a = max(0, d^+(v) - 4α)`). -/
noncomputable def Hierarchy.excess {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) : ℕ :=
  open scoped Classical in
  ∑ v ∈ t.peeled, (π.outdegree v - 4 * a)

/-- The initial excess `k_I = ∑_{v ∈ P_I} max{0, d^+(v) - 4α}` at node `t` under the initial
orientation formed from entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.initialExcess {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) : ℕ :=
  t.excess (t.initialOrientation O)

/-- A vertex `v ∈ P_I` is overfull in orientation `π` of `M_I` if its outdegree is strictly
greater than `4α`. -/
def Hierarchy.IsOverfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (v : V) : Prop :=
  open scoped Classical in
  v ∈ t.peeled ∧ 4 * a < π.outdegree v

/-- A vertex `v ∈ P_I` is full in orientation `π` of `M_I` if its outdegree equals `4α`. -/
def Hierarchy.IsFull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (v : V) : Prop :=
  open scoped Classical in
  v ∈ t.peeled ∧ π.outdegree v = 4 * a

/-- A vertex `v ∈ P_I` is underfull in orientation `π` of `M_I` if its outdegree is strictly less
than `4α`. -/
def Hierarchy.IsUnderfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (v : V) : Prop :=
  open scoped Classical in
  v ∈ t.peeled ∧ π.outdegree v < 4 * a

/-- A sequence of edges `p` of `M_I` is a directed path inside `P_I` under orientation `π` when
every edge of `p` lies inside `P_I` and consecutive edges satisfy `head(e_i) = tail(e_{i+1})`. -/
def Hierarchy.IsDirectedPathInPeeled {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    (p : List t.reservedMultigraph.edgeSet) : Prop :=
  (∀ e ∈ p, t.IsInsidePeeled e.1) ∧
    p.IsChain (fun e₁ e₂ => π.head e₁ = π.tail e₂)

/-- A candidate repair path in orientation `π` of `M_I` at node `t` is a nonempty directed path
inside `P_I` starting at an overfull vertex and ending at an underfull vertex. -/
def Hierarchy.IsCandidateRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    (p : List t.reservedMultigraph.edgeSet) : Prop :=
  ∃ h : p ≠ [],
    t.IsDirectedPathInPeeled π p ∧
      t.IsOverfull π (π.tail (p.head h)) ∧
      t.IsUnderfull π (π.head (p.getLast h))

/-- A repair path in orientation `π` of `M_I` at node `t` is a shortest directed path among all
directed paths in `M_I` that start at an overfull vertex, end at an underfull vertex, and use only
edges inside `P_I`. -/
def Hierarchy.IsRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    (p : List t.reservedMultigraph.edgeSet) : Prop :=
  t.IsCandidateRepairPath π p ∧
    ∀ q : List t.reservedMultigraph.edgeSet, t.IsCandidateRepairPath π q → p.length ≤ q.length

/-- Flip the direction of every edge of `M` belonging to the list `p`. (For a shortest, hence
simple, directed path `p`, all edges of `p` are distinct so each edge on `p` is flipped once; for
`p = []`, `π` is left unchanged.) -/
noncomputable def GraphOrientation.flipEdges {V E : Type*} {M : Graph V E}
    (π : GraphOrientation M) (p : List M.edgeSet) : GraphOrientation M :=
  open scoped Classical in
  { tail := fun e => if e ∈ p then π.head e else π.tail e
    head := fun e => if e ∈ p then π.tail e else π.head e
    isLink := fun e => by
      split_ifs
      · exact (π.isLink e).symm
      · exact π.isLink e }

/-- Choose a repair path for orientation `π` of `M_I` at node `t`, if one exists. -/
noncomputable def Hierarchy.chooseRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    Option (List t.reservedMultigraph.edgeSet) :=
  open scoped Classical in
  if h : ∃ p : List t.reservedMultigraph.edgeSet, t.IsRepairPath π p then
    some h.choose
  else
    none

/-- The repair path chosen in one repair step from `π` at node `t` (falling back to `[]` if no
repair path exists, keeping the definition total without depending on Lemma 9). -/
noncomputable def Hierarchy.repairStepPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    List t.reservedMultigraph.edgeSet :=
  (t.chooseRepairPath π).getD []

/-- One repair step from orientation `π` of `M_I` at node `t`: flip every edge on the chosen
repair path (leaving `π` unchanged as a fallback if none exists). -/
noncomputable def Hierarchy.repairStep {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    GraphOrientation t.reservedMultigraph :=
  π.flipEdges (t.repairStepPath π)

/-- The orientation of `M_I` obtained after performing `i` repair steps starting from `π₀`. -/
noncomputable def Hierarchy.repairOrientAfter {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π₀ : GraphOrientation t.reservedMultigraph) (i : ℕ) :
    GraphOrientation t.reservedMultigraph :=
  t.repairStep^[i] π₀

/-- The `(i + 1)`-th repair path chosen when running repair steps starting from `π₀`. -/
noncomputable def Hierarchy.repairPathAt {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π₀ : GraphOrientation t.reservedMultigraph) (i : ℕ) :
    List t.reservedMultigraph.edgeSet :=
  t.repairStepPath (t.repairOrientAfter π₀ i)

/-- The sequence of `k_I` repair paths used during Step 1 at node `t` starting from entry
orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.repairPaths {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) :
    List (List t.reservedMultigraph.edgeSet) :=
  (List.finRange (t.initialExcess O)).map (fun i =>
    t.repairPathAt (t.initialOrientation O) i.val)

/-- The final orientation `π_I` of `M_I` output by Step 1 at node `t` after performing `k_I` repair
steps starting from the initial orientation formed from entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.repairOrient {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) :
    GraphOrientation t.reservedMultigraph :=
  t.repairOrientAfter (t.initialOrientation O) (t.initialExcess O)

/-- Bundled output of the shortest-path repair procedure at node `t`. -/
structure RepairOutput {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (t : Hierarchy G a) where
  /-- Initial orientation of `M_I` formed by rules (a)--(b). -/
  initialOrient : GraphOrientation t.reservedMultigraph
  /-- Final orientation `π_I` of `M_I` after `k_I` repair steps. -/
  reservedOrient : GraphOrientation t.reservedMultigraph
  /-- The sequence of `k_I` repair paths used to construct `π_I`. -/
  repairPaths : List (List t.reservedMultigraph.edgeSet)
  /-- Number `w_I` of forced crossing edges. -/
  forcedCount : ℕ
  /-- Number `f_I` of future edges in `M_I`. -/
  futureCount : ℕ
  /-- Initial excess `k_I`. -/
  initialExcess : ℕ

/-- Run the complete shortest-path repair procedure at node `t` from entry orientation `O` of
`G_ℓ`, returning the initial orientation, final orientation `π_I`, sequence of `k_I` repair paths,
and counts `w_I`, `f_I`, `k_I`. -/
noncomputable def Hierarchy.runRepair {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin)) : RepairOutput t where
  initialOrient := t.initialOrientation O
  reservedOrient := t.repairOrient O
  repairPaths := t.repairPaths O
  forcedCount := t.forcedCrossingCount O
  futureCount := t.futureEdgeCount
  initialExcess := t.initialExcess O

/-! ### `Hierarchy.Node` wrappers -/

/-- An edge `s` of `M_I` at node `n` is a live edge if its lifetime is live at `G_ℓ`. -/
abbrev Hierarchy.Node.IsLiveReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) (s : Fin T) :
    Prop :=
  n.subtree.IsLiveReservedEdge s

/-- An edge `s` of `M_I` at node `n` is a future edge if its lifetime starts at a step of `I`. -/
abbrev Hierarchy.Node.IsFutureReservedEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) (s : Fin T) :
    Prop :=
  n.subtree.IsFutureReservedEdge s

/-- The finite set of live edges of `M_I` at node `n`. -/
noncomputable def Hierarchy.Node.liveReservedEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset (Fin T) :=
  n.subtree.liveReservedEdges

/-- The finite set of future edges of `M_I` at node `n`. -/
noncomputable def Hierarchy.Node.futureReservedEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : Finset (Fin T) :=
  n.subtree.futureReservedEdges

/-- The number `f_I` of future edges in `M_I` at node `n`. -/
noncomputable def Hierarchy.Node.futureEdgeCount {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node) : ℕ :=
  n.subtree.futureEdgeCount

/-- The initial orientation of `M_I` at node `n` formed from entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.Node.initialOrientation {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) :
    GraphOrientation n.reservedMultigraph :=
  n.subtree.initialOrientation O

/-- A lifetime `s` is a forced crossing edge at node `n` with respect to entry orientation `O` of `G_ℓ`. -/
abbrev Hierarchy.Node.IsForcedCrossingEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) (s : Fin T) : Prop :=
  n.subtree.IsForcedCrossingEdge O s

/-- The finite set of forced crossing edges at node `n` with respect to entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.Node.forcedCrossingEdges {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) : Finset (Fin T) :=
  n.subtree.forcedCrossingEdges O

/-- The number `w_I` of forced crossing edges at node `n` with respect to entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.Node.forcedCrossingCount {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) : ℕ :=
  n.subtree.forcedCrossingCount O

/-- The total excess of an orientation `π` of `M_I` at node `n`. -/
noncomputable def Hierarchy.Node.excess {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) : ℕ :=
  n.subtree.excess π

/-- The initial excess `k_I` at node `n` with respect to entry orientation `O` of `G_ℓ`. -/
noncomputable def Hierarchy.Node.initialExcess {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) : ℕ :=
  n.subtree.initialExcess O

/-- A vertex `v ∈ P_I` is overfull in orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsOverfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) (v : V) : Prop :=
  n.subtree.IsOverfull π v

/-- A vertex `v ∈ P_I` is full in orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsFull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) (v : V) : Prop :=
  n.subtree.IsFull π v

/-- A vertex `v ∈ P_I` is underfull in orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsUnderfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) (v : V) : Prop :=
  n.subtree.IsUnderfull π v

/-- A directed path inside `P_I` under orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsDirectedPathInPeeled {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph)
    (p : List n.reservedMultigraph.edgeSet) : Prop :=
  n.subtree.IsDirectedPathInPeeled π p

/-- A candidate repair path in orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsCandidateRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph)
    (p : List n.reservedMultigraph.edgeSet) : Prop :=
  n.subtree.IsCandidateRepairPath π p

/-- A shortest repair path in orientation `π` of `M_I` at node `n`. -/
abbrev Hierarchy.Node.IsRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph)
    (p : List n.reservedMultigraph.edgeSet) : Prop :=
  n.subtree.IsRepairPath π p

/-- Choose a repair path for orientation `π` of `M_I` at node `n`, if one exists. -/
noncomputable def Hierarchy.Node.chooseRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) :
    Option (List n.reservedMultigraph.edgeSet) :=
  n.subtree.chooseRepairPath π

/-- The repair path chosen in one repair step from `π` at node `n`. -/
noncomputable def Hierarchy.Node.repairStepPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) :
    List n.reservedMultigraph.edgeSet :=
  n.subtree.repairStepPath π

/-- One repair step from orientation `π` of `M_I` at node `n`. -/
noncomputable def Hierarchy.Node.repairStep {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π : GraphOrientation n.reservedMultigraph) :
    GraphOrientation n.reservedMultigraph :=
  n.subtree.repairStep π

/-- The orientation of `M_I` at node `n` after `i` repair steps starting from `π₀`. -/
noncomputable def Hierarchy.Node.repairOrientAfter {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π₀ : GraphOrientation n.reservedMultigraph) (i : ℕ) :
    GraphOrientation n.reservedMultigraph :=
  n.subtree.repairOrientAfter π₀ i

/-- The `(i + 1)`-th repair path chosen at node `n` starting from `π₀`. -/
noncomputable def Hierarchy.Node.repairPathAt {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (π₀ : GraphOrientation n.reservedMultigraph) (i : ℕ) :
    List n.reservedMultigraph.edgeSet :=
  n.subtree.repairPathAt π₀ i

/-- The sequence of `k_I` repair paths used during Step 1 at node `n` from entry orientation `O`. -/
noncomputable def Hierarchy.Node.repairPaths {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) :
    List (List n.reservedMultigraph.edgeSet) :=
  n.subtree.repairPaths O

/-- The final orientation `π_I` of `M_I` output by Step 1 at node `n` from entry orientation `O`. -/
noncomputable def Hierarchy.Node.repairOrient {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) :
    GraphOrientation n.reservedMultigraph :=
  n.subtree.repairOrient O

/-- Run the complete shortest-path repair procedure at node `n` from entry orientation `O` of
`G_ℓ`. -/
noncomputable def Hierarchy.Node.runRepair {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {H : Hierarchy G a} (n : H.Node)
    (O : Orientation (extendedSeq G n.interval.leftFin)) : RepairOutput n.subtree :=
  n.subtree.runRepair O

section Lem9Helpers

private lemma mem_avail_of_reserved_isLink {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a}
    {s : Fin T} {u v : V} (hlink : t.reservedMultigraph.IsLink s u v) :
    u ∈ t.avail ∧ v ∈ t.avail := by
  have hdel : (intervalSubmultigraph G t.interval (t.avail : Set V)).IsLink s u v ∧
      s ∉ (intervalSubmultigraph G t.interval (t.core : Set V)).edgeSet := by
    simpa [Hierarchy.reservedMultigraph] using hlink
  have hind : (intervalMultigraph G t.interval).IsLink s u v ∧
      u ∈ (t.avail : Set V) ∧ v ∈ (t.avail : Set V) := by
    simpa [intervalSubmultigraph] using hdel.1
  exact hind.2

private lemma not_mem_core_of_mem_peeled {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a} {v : V}
    (hv : v ∈ t.peeled) : v ∉ t.core := by
  classical
  simp only [Hierarchy.peeled, Peeling.peeled, Finset.mem_filter] at hv
  simp only [Hierarchy.core, Peeling.core, Finset.mem_filter, not_and, not_not]
  intro _
  exact hv.2

private lemma mem_peeled_or_core_of_mem_avail {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a} {v : V}
    (hv : v ∈ t.avail) : v ∈ t.peeled ∨ v ∈ t.core := by
  classical
  by_cases h : v ∈ t.peeling.order
  · exact Or.inl (by simp [Hierarchy.peeled, Peeling.peeled, hv, h])
  · exact Or.inr (by simp [Hierarchy.core, Peeling.core, hv, h])

private lemma not_isInsidePeeled_of_isCrossingEdge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} {t : Hierarchy G a} {s : Fin T}
    (hcross : t.IsCrossingEdge s) : ¬ t.IsInsidePeeled s := by
  rintro ⟨x, y, hxy, hxD, hyD⟩
  rcases hcross with ⟨u, v, huv, _, hvP⟩
  have hv_eq : v = x ∨ v = y :=
    t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink huv.symm hxy
  rcases hv_eq with rfl | rfl
  · exact not_mem_core_of_mem_peeled hxD hvP
  · exact not_mem_core_of_mem_peeled hyD hvP

private lemma initialOrientation_satisfiesP1 {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (hpeel : t.SatisfiesP1 t.peelingOrientation) :
    t.SatisfiesP1 (t.initialOrientation O) := by
  classical
  intro e hcross
  have hnotIn : ¬ t.IsInsidePeeled e.1 := not_isInsidePeeled_of_isCrossingEdge hcross
  have htail : (t.initialOrientation O).tail e = t.peelingOrientation.tail e := by
    simp [Hierarchy.initialOrientation, hnotIn]
  have hhead : (t.initialOrientation O).head e = t.peelingOrientation.head e := by
    simp [Hierarchy.initialOrientation, hnotIn]
  rw [htail, hhead]
  exact hpeel e hcross

/-- Multi-source BFS shells `Z_i ⊆ P_I` starting from the overfull vertices `Z_0`. -/
private noncomputable def bfsSet {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) : ℕ → Finset V
  | 0 =>
    open scoped Classical in
    t.peeled.filter (fun v => t.IsOverfull π v)
  | i + 1 =>
    open scoped Classical in
    bfsSet t π i ∪
      t.peeled.filter (fun w =>
        ∃ e : t.reservedMultigraph.edgeSet,
          t.IsInsidePeeled e.1 ∧ π.tail e ∈ bfsSet t π i ∧ π.head e = w)

private lemma bfsSet_subset_peeled {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    ∀ i : ℕ, bfsSet t π i ⊆ t.peeled
  | 0 => by
    classical
    exact Finset.filter_subset _ _
  | i + 1 => by
    classical
    exact Finset.union_subset (bfsSet_subset_peeled t π i) (Finset.filter_subset _ _)

private lemma bfsSet_subset_succ {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (i : ℕ) :
    bfsSet t π i ⊆ bfsSet t π (i + 1) := by
  classical
  exact Finset.subset_union_left

private lemma bfsSet_mono {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) {i j : ℕ} (hij : i ≤ j) :
    bfsSet t π i ⊆ bfsSet t π j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (bfsSet_subset_succ t π _)

private lemma mem_bfsSet_zero_iff {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (v : V) :
    v ∈ bfsSet t π 0 ↔ t.IsOverfull π v := by
  classical
  simp only [bfsSet, Finset.mem_filter, and_iff_right_iff_imp]
  intro hv
  exact hv.1

private lemma mem_bfsSet_of_mem_bfsSet_step {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (i : ℕ)
    (e : t.reservedMultigraph.edgeSet) (hin : t.IsInsidePeeled e.1)
    (htail : π.tail e ∈ bfsSet t π i) :
    π.head e ∈ bfsSet t π (i + 1) := by
  classical
  have hheadD : π.head e ∈ t.peeled := by
    rcases hin with ⟨x, y, hxy, hxD, hyD⟩
    have hEq : π.head e = x ∨ π.head e = y :=
      t.reservedMultigraph.eq_or_eq_of_isLink_of_isLink (π.isLink e).symm hxy
    rcases hEq with h | h <;> simp [h, hxD, hyD]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hheadD, e, hin, htail, rfl⟩)

private lemma isDirectedPathInPeeled_append_singleton {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet} (hp : p ≠ [])
    (e : t.reservedMultigraph.edgeSet)
    (hpath : t.IsDirectedPathInPeeled π p) (hin : t.IsInsidePeeled e.1)
    (hconn : π.head (p.getLast hp) = π.tail e) :
    t.IsDirectedPathInPeeled π (p ++ [e]) := by
  constructor
  · intro e' he'
    rcases List.mem_append.mp he' with he' | he'
    · exact hpath.1 e' he'
    · rw [List.mem_singleton.mp he']
      exact hin
  · rw [List.isChain_append]
    refine ⟨hpath.2, List.isChain_singleton e, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hp, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy
    exact hconn

private lemma mem_bfsSet_imp_overfull_or_path {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    ∀ (i : ℕ) (v : V), v ∈ bfsSet t π i →
      t.IsOverfull π v ∨
        ∃ (p : List t.reservedMultigraph.edgeSet) (hp : p ≠ []),
          p.length ≤ i ∧ t.IsDirectedPathInPeeled π p ∧
            t.IsOverfull π (π.tail (p.head hp)) ∧ π.head (p.getLast hp) = v
  | 0, v, hv => Or.inl ((mem_bfsSet_zero_iff t π v).mp hv)
  | i + 1, v, hv => by
    classical
    rcases Finset.mem_union.mp hv with hv_prev | hv_new
    · rcases mem_bfsSet_imp_overfull_or_path t π i v hv_prev with hover | ⟨p, hp, hlen, hpath, hstart, hend⟩
      · exact Or.inl hover
      · exact Or.inr ⟨p, hp, Nat.le_succ_of_le hlen, hpath, hstart, hend⟩
    · rcases (Finset.mem_filter.mp hv_new).2 with ⟨e, hin, htail, rfl⟩
      rcases mem_bfsSet_imp_overfull_or_path t π i (π.tail e) htail with
          hover | ⟨p, hp, hlen, hpath, hstart, hend⟩
      · refine Or.inr ⟨[e], List.cons_ne_nil _ _, Nat.succ_le_succ (Nat.zero_le i), ?_, hover, rfl⟩
        exact ⟨fun e' he' => by rw [List.mem_singleton.mp he']; exact hin, List.isChain_singleton e⟩
      · refine Or.inr ⟨p ++ [e], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _),
          by simpa using Nat.succ_le_succ hlen,
          isDirectedPathInPeeled_append_singleton t π hp e hpath hin hend, ?_, ?_⟩
        · simpa [List.head_append_of_ne_nil hp] using hstart
        · simp

private lemma path_imp_mem_bfsSet {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    ∀ (p : List t.reservedMultigraph.edgeSet) (hp : p ≠ []),
      t.IsDirectedPathInPeeled π p →
      t.IsOverfull π (π.tail (p.head hp)) →
      π.head (p.getLast hp) ∈ bfsSet t π p.length := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro hp; exact False.elim (hp rfl)
  | append_singleton q e ih =>
    intro hp hpath hstart
    have hin : t.IsInsidePeeled e.1 := hpath.1 e (by simp)
    have hlast : (q ++ [e]).getLast hp = e := by simp
    rw [hlast, List.length_append, List.length_singleton]
    by_cases hq : q = []
    · subst hq
      have hover : t.IsOverfull π (π.tail e) := by simpa using hstart
      exact mem_bfsSet_of_mem_bfsSet_step t π 0 e hin ((mem_bfsSet_zero_iff t π _).mpr hover)
    · have hq_path : t.IsDirectedPathInPeeled π q := by
        constructor
        · intro e' he'; exact hpath.1 e' (List.mem_append_left _ he')
        · exact (List.isChain_append.mp hpath.2).1
      have hq_start : t.IsOverfull π (π.tail (q.head hq)) := by
        simpa [List.head_append_of_ne_nil hq] using hstart
      have hq_mem : π.head (q.getLast hq) ∈ bfsSet t π q.length := ih hq hq_path hq_start
      have hconn : π.head (q.getLast hq) = π.tail e := by
        have hrel := (List.isChain_append.mp hpath.2).2.2
        exact hrel (q.getLast hq) (by rw [List.getLast?_eq_some_getLast hq]; rfl) e (by simp)
      rw [hconn] at hq_mem
      exact mem_bfsSet_of_mem_bfsSet_step t π q.length e hin hq_mem

private lemma exists_candidateRepairPath_of_underfull_mem_bfsSet {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) {i : ℕ} {v : V}
    (hv : v ∈ bfsSet t π i) (hunder : t.IsUnderfull π v) :
    ∃ p : List t.reservedMultigraph.edgeSet, t.IsCandidateRepairPath π p ∧ p.length ≤ i := by
  rcases mem_bfsSet_imp_overfull_or_path t π i v hv with hover | ⟨p, hp, hlen, hpath, hstart, hend⟩
  · exfalso
    have h1 := hover.2
    have h2 := hunder.2
    omega
  · exact ⟨p, ⟨hp, hpath, hstart, hend ▸ hunder⟩, hlen⟩

private lemma not_underfull_of_lt_repairPath_length {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) {p : List t.reservedMultigraph.edgeSet}
    (hrep : t.IsRepairPath π p) {h i : ℕ} (hh : h < p.length) (hi : i ≤ h)
    {v : V} (hv : v ∈ bfsSet t π i) : ¬ t.IsUnderfull π v := by
  intro hunder
  obtain ⟨q, hq_cand, hq_len⟩ := exists_candidateRepairPath_of_underfull_mem_bfsSet t π hv hunder
  have hle : p.length ≤ q.length := hrep.2 q hq_cand
  omega

private lemma sum_outdegree_eq_card_filter_tail {V E : Type*} [Fintype E] {M : Graph V E}
    (π : GraphOrientation M) (Z : Finset V) :
    open scoped Classical in
    ∑ v ∈ Z, π.outdegree v =
      (Finset.univ.filter (fun e : M.edgeSet => π.tail e ∈ Z)).card := by
  classical
  simp only [GraphOrientation.outdegree, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : π.tail e ∈ Z <;> simp [h]

private lemma sum_outdegree_bfsSet_le {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (i : ℕ) :
    open scoped Classical in
    ∑ v ∈ bfsSet t π i, π.outdegree v ≤ 3 * a * (bfsSet t π (i + 1)).card := by
  classical
  rw [sum_outdegree_eq_card_filter_tail]
  let S : Finset t.reservedMultigraph.edgeSet :=
    Finset.univ.filter (fun e : t.reservedMultigraph.edgeSet => π.tail e ∈ bfsSet t π i)
  let W : Set V := (bfsSet t π (i + 1) : Set V) ∪ (t.core : Set V)
  let A : Set (Fin T) := (t.reservedMultigraph.induce W).edgeSet
  have hmaps : Set.MapsTo (Subtype.val : t.reservedMultigraph.edgeSet → Fin T) (S : Set _) A := by
    intro e he
    have htail_i : π.tail e ∈ bfsSet t π i := (Finset.mem_filter.mp he).2
    have htail_next : π.tail e ∈ bfsSet t π (i + 1) := bfsSet_subset_succ t π i htail_i
    have htail_W : π.tail e ∈ W := Or.inl htail_next
    have hhead_W : π.head e ∈ W := by
      have havail := mem_avail_of_reserved_isLink (π.isLink e)
      rcases mem_peeled_or_core_of_mem_avail havail.2 with hheadD | hheadP
      · have htailD : π.tail e ∈ t.peeled := bfsSet_subset_peeled t π i htail_i
        have hin : t.IsInsidePeeled e.1 := ⟨π.tail e, π.head e, π.isLink e, htailD, hheadD⟩
        exact Or.inl (mem_bfsSet_of_mem_bfsSet_step t π i e hin htail_i)
      · exact Or.inr hheadP
    have hlink_ind : (t.reservedMultigraph.induce W).IsLink e.1 (π.tail e) (π.head e) := by
      rw [Graph.induce_isLink]
      exact ⟨π.isLink e, htail_W, hhead_W⟩
    exact hlink_ind.edge_mem
  have hinj : Set.InjOn (Subtype.val : t.reservedMultigraph.edgeSet → Fin T) (S : Set _) :=
    fun _ _ _ _ h => Subtype.ext h
  have hcard : S.card ≤ A.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn Subtype.val hmaps hinj (Set.toFinite _)
  exact hcard.trans (h_sparse (bfsSet t π (i + 1)) (bfsSet_subset_peeled t π (i + 1)))

private lemma sum_outdegree_bfsSet_eq_of_no_underfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) (i : ℕ)
    (hno : ∀ v ∈ bfsSet t π i, ¬ t.IsUnderfull π v) :
    open scoped Classical in
    ∑ v ∈ bfsSet t π i, π.outdegree v = 4 * a * (bfsSet t π i).card + t.excess π := by
  classical
  have hge : ∀ v ∈ bfsSet t π i, 4 * a ≤ π.outdegree v := by
    intro v hv
    have hvD : v ∈ t.peeled := bfsSet_subset_peeled t π i hv
    have hnu := hno v hv
    simp only [Hierarchy.IsUnderfull, not_and, not_lt] at hnu
    exact hnu hvD
  have hsplit : ∑ v ∈ bfsSet t π i, π.outdegree v =
      ∑ v ∈ bfsSet t π i, (4 * a + (π.outdegree v - 4 * a)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hge v hv
    omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (bfsSet t π i).card]
  congr 1
  unfold Hierarchy.excess
  refine Finset.sum_subset (bfsSet_subset_peeled t π i) fun v hvD hv_not => ?_
  have hv_not0 : v ∉ bfsSet t π 0 := fun h0 => hv_not (bfsSet_mono t π (Nat.zero_le i) h0)
  have hnot_over : ¬ t.IsOverfull π v := fun hover => hv_not0 ((mem_bfsSet_zero_iff t π v).mpr hover)
  simp only [Hierarchy.IsOverfull, not_and, not_lt] at hnot_over
  exact Nat.sub_eq_zero_of_le (hnot_over hvD)

private lemma bfs_growth {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (i : ℕ) (hno : ∀ v ∈ bfsSet t π i, ¬ t.IsUnderfull π v) :
    4 * a * (bfsSet t π i).card + t.excess π ≤ 3 * a * (bfsSet t π (i + 1)).card := by
  classical
  rw [← sum_outdegree_bfsSet_eq_of_no_underfull t π i hno]
  exact sum_outdegree_bfsSet_le t π h_sparse i

private lemma excess_pos_iff_exists_overfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    0 < t.excess π ↔ ∃ v : V, t.IsOverfull π v := by
  classical
  unfold Hierarchy.excess Hierarchy.IsOverfull
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨v, hvD, hpos⟩
    exact ⟨v, hvD, by omega⟩
  · rintro ⟨v, hvD, hgt⟩
    exact ⟨v, hvD, by omega⟩

private lemma excess_eq_zero_iff_satisfiesP2 {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph) :
    t.excess π = 0 ↔ t.SatisfiesP2 π := by
  classical
  unfold Hierarchy.excess Hierarchy.SatisfiesP2
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h v hv
    have := h v hv
    omega
  · intro h v hv
    have := h v hv
    omega

private lemma exists_repairPath_of_overfull {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (ha : 1 ≤ a)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (π : GraphOrientation t.reservedMultigraph)
    (hover : ∃ v : V, t.IsOverfull π v) :
    ∃ p : List t.reservedMultigraph.edgeSet, t.IsRepairPath π p := by
  classical
  have hcand : ∃ p : List t.reservedMultigraph.edgeSet, t.IsCandidateRepairPath π p := by
    by_contra hno_cand
    have hno_under : ∀ i : ℕ, ∀ v ∈ bfsSet t π i, ¬ t.IsUnderfull π v := by
      intro i v hv hunder
      obtain ⟨p, hp, _⟩ := exists_candidateRepairPath_of_underfull_mem_bfsSet t π hv hunder
      exact hno_cand ⟨p, hp⟩
    have hex_pos : 1 ≤ t.excess π := (excess_pos_iff_exists_overfull t π).mpr hover
    have hstep : ∀ i : ℕ, (bfsSet t π i).card + 1 ≤ (bfsSet t π (i + 1)).card := by
      intro i
      have hgrow := bfs_growth t π h_sparse i (hno_under i)
      have hmul : 3 * a * (bfsSet t π i).card < 3 * a * (bfsSet t π (i + 1)).card := by
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hgrow_lin : ∀ i : ℕ, i ≤ (bfsSet t π i).card := by
      intro i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hstep i))
    have h1 := hgrow_lin (t.peeled.card + 1)
    have h2 : (bfsSet t π (t.peeled.card + 1)).card ≤ t.peeled.card :=
      Finset.card_le_card (bfsSet_subset_peeled t π (t.peeled.card + 1))
    omega
  have hex_len : ∃ n : ℕ, ∃ p : List t.reservedMultigraph.edgeSet,
      t.IsCandidateRepairPath π p ∧ p.length = n := by
    rcases hcand with ⟨p, hp⟩
    exact ⟨p.length, p, hp, rfl⟩
  let n := Nat.find hex_len
  obtain ⟨p, hp_cand, hp_len⟩ := Nat.find_spec hex_len
  refine ⟨p, hp_cand, fun q hq_cand => ?_⟩
  rw [hp_len]
  exact Nat.find_min' hex_len ⟨q, hq_cand, rfl⟩

private lemma repairPath_nodup {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet} (hrep : t.IsRepairPath π p) :
    p.Nodup := by
  by_contra hnot
  have hdup : ∃ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i < j ∧ p[i] = p[j] := by
    rw [List.nodup_iff_injective_getElem] at hnot
    unfold Function.Injective at hnot
    push_neg at hnot
    rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
    have hne_val : i ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hij | hji
    · exact ⟨i, j, hi, hj, hij, heq⟩
    · exact ⟨j, i, hj, hi, hji, heq.symm⟩
  rcases hdup with ⟨i, j, hi, hj, hij, heq⟩
  rcases hrep.1 with ⟨hp, hpath, hstart, hend⟩
  let q := p.take i ++ p.drop j
  have hdrop_ne : p.drop j ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  have hq_ne : q ≠ [] := List.append_ne_nil_of_right_ne_nil _ hdrop_ne
  have hq_len : q.length < p.length := by
    simp only [q, List.length_append, List.length_take, List.length_drop]
    omega
  have hq_in : ∀ e ∈ q, t.IsInsidePeeled e.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hpath.1 e (List.mem_of_mem_take he)
    · exact hpath.1 e (List.mem_of_mem_drop he)
  have hq_chain : q.IsChain (fun e₁ e₂ => π.head e₁ = π.tail e₂) := by
    rw [List.isChain_append]
    refine ⟨hpath.2.take i, hpath.2.drop j, ?_⟩
    intro x hx y hy
    have htake_ne : p.take i ≠ [] := by
      intro hnil
      rw [hnil] at hx
      simp at hx
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact htake_ne rfl
    have htake_len : (p.take i).length = i := by
      rw [List.length_take]; omega
    have hx_eq : x = p[i - 1]'(by omega) := by
      rw [Option.mem_def, List.getLast?_eq_some_getLast htake_ne] at hx
      cases hx
      rw [List.getLast_eq_getElem]
      simp [htake_len]
    have hy_eq : y = p[j]'hj := by
      rw [Option.mem_def, List.head?_eq_some_head hdrop_ne] at hy
      cases hy
      rw [List.head_eq_getElem]
      simp
    rw [hx_eq, hy_eq, ← heq]
    have hchain_get := (List.isChain_iff_getElem.mp hpath.2) (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simpa [hidx] using hchain_get
  have hq_head : q.head hq_ne = p.head hp := by
    by_cases hi0 : i = 0
    · subst hi0
      have hq_eq : q = p.drop j := by simp [q]
      rw [List.head_eq_getElem, List.head_eq_getElem]
      simp [q, heq]
    · have htake_ne : p.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        omega
      rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem, List.head_eq_getElem]
      simp
  have hq_last : q.getLast hq_ne = p.getLast hp := by
    rw [List.getLast_append_of_ne_nil _ hdrop_ne]
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [List.getElem_drop, List.length_drop]
    congr 1
    omega
  have hq_cand : t.IsCandidateRepairPath π q :=
    ⟨hq_ne, ⟨hq_in, hq_chain⟩, hq_head ▸ hstart, hq_last ▸ hend⟩
  have hle := hrep.2 q hq_cand
  omega

private lemma map_tail_append_last_eq_cons_map_head {V E : Type*} {M : Graph V E}
    (π : GraphOrientation M) :
    ∀ (p : List M.edgeSet) (hp : p ≠ []),
      p.IsChain (fun e₁ e₂ => π.head e₁ = π.tail e₂) →
      p.map π.tail ++ [π.head (p.getLast hp)] = π.tail (p.head hp) :: p.map π.head
  | [], hp, _ => False.elim (hp rfl)
  | [e], _, _ => rfl
  | e₁ :: e₂ :: rest, _, hchain => by
    have h12 : π.head e₁ = π.tail e₂ := (List.isChain_cons_cons.mp hchain).1
    have hrest : (e₂ :: rest).IsChain (fun a b => π.head a = π.tail b) :=
      (List.isChain_cons_cons.mp hchain).2
    have ih := map_tail_append_last_eq_cons_map_head π (e₂ :: rest) (List.cons_ne_nil _ _) hrest
    change π.tail e₁ ::
        ((e₂ :: rest).map π.tail ++ [π.head ((e₂ :: rest).getLast (List.cons_ne_nil _ _))]) =
      π.tail e₁ :: π.head e₁ :: (e₂ :: rest).map π.head
    rw [ih, h12]
    rfl

private lemma card_filter_mem_eq_count_map {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (v : β) :
    ∀ (p : List α), p.Nodup →
      ∀ [DecidablePred (fun e : α => e ∈ p ∧ f e = v)],
      (Finset.univ.filter (fun e : α => e ∈ p ∧ f e = v)).card = (p.map f).count v
  | [], _, _ => by simp
  | e₀ :: rest, hnodup, _ => by
    classical
    rcases List.nodup_cons.mp hnodup with ⟨he₀, hrest⟩
    rw [Finset.card_filter]
    have hsplit : ∀ e : α,
        (if e ∈ e₀ :: rest ∧ f e = v then (1 : ℕ) else 0) =
          (if e = e₀ ∧ f e = v then 1 else 0) + (if e ∈ rest ∧ f e = v then 1 else 0) := by
      intro e
      by_cases h1 : e = e₀
      · subst h1
        simp [he₀]
      · simp [h1]
    have hsum_eq :
        (∑ e : α, if e ∈ e₀ :: rest ∧ f e = v then (1 : ℕ) else 0) =
          (∑ e : α, if e = e₀ ∧ f e = v then (1 : ℕ) else 0) +
          (∑ e : α, if e ∈ rest ∧ f e = v then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => hsplit e
    have hrest_eq :
        (∑ e : α, if e ∈ rest ∧ f e = v then (1 : ℕ) else 0) = (rest.map f).count v := by
      rw [← Finset.card_filter]
      exact card_filter_mem_eq_count_map f v rest hrest
    have hsingle : (∑ e : α, if e = e₀ ∧ f e = v then (1 : ℕ) else 0) =
        if f e₀ = v then 1 else 0 := by
      by_cases hf : f e₀ = v
      · have hcongr : ∀ e : α,
            (if e = e₀ ∧ f e = v then (1 : ℕ) else 0) = if e = e₀ then 1 else 0 := by
          intro e
          by_cases h : e = e₀ <;> simp [h, hf]
        simp_rw [hcongr]
        simp [hf]
      · have hcongr : ∀ e : α, (if e = e₀ ∧ f e = v then (1 : ℕ) else 0) = 0 := by
          intro e
          by_cases h : e = e₀ <;> simp [h, hf]
        simp_rw [hcongr]
        simp [hf]
    have hgoal_conv :
        (∑ e : α, @ite ℕ (e ∈ e₀ :: rest ∧ f e = v) (‹DecidablePred _› e) 1 0) =
          ∑ e : α, if e ∈ e₀ :: rest ∧ f e = v then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e ∈ e₀ :: rest ∧ f e = v <;> simp [h]
    rw [hgoal_conv, hsum_eq, hsingle, hrest_eq, List.map_cons, List.count_cons]
    by_cases hf : f e₀ = v <;> simp [hf, add_comm]

private lemma reverseEdges_outdegree_eq {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet} (hrep : t.IsRepairPath π p) (v : V) :
    open scoped Classical in
    let hp : p ≠ [] := hrep.1.1
    (π.flipEdges p).outdegree v + (if π.tail (p.head hp) = v then 1 else 0) =
      π.outdegree v + (if π.head (p.getLast hp) = v then 1 else 0) := by
  open scoped Classical in
  dsimp only
  have hp : p ≠ [] := hrep.1.1
  have hnodup : p.Nodup := repairPath_nodup t π hrep
  have hchain : p.IsChain (fun e₁ e₂ => π.head e₁ = π.tail e₂) := hrep.1.2.1.2
  have hbalance :
      (π.flipEdges p).outdegree v +
        (Finset.univ.filter (fun e : t.reservedMultigraph.edgeSet => e ∈ p ∧ π.tail e = v)).card =
      π.outdegree v +
        (Finset.univ.filter (fun e : t.reservedMultigraph.edgeSet => e ∈ p ∧ π.head e = v)).card := by
    unfold GraphOrientation.outdegree GraphOrientation.flipEdges
    dsimp only
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ p <;> by_cases ht : π.tail e = v <;> by_cases hh : π.head e = v <;>
      simp [he, ht, hh]
  rw [card_filter_mem_eq_count_map π.tail v p hnodup,
      card_filter_mem_eq_count_map π.head v p hnodup] at hbalance
  have hlist := map_tail_append_last_eq_cons_map_head π p hp hchain
  have hcnt := congrArg (List.count v) hlist
  simp only [List.count_append, List.count_singleton, List.count_cons] at hcnt
  by_cases hs : π.tail (p.head hp) = v <;> by_cases hu : π.head (p.getLast hp) = v <;>
    simp [hs, hu] at hcnt ⊢ <;> omega

private lemma reverseEdges_satisfiesP1 {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet}
    (hP1 : t.SatisfiesP1 π) (hpath : t.IsDirectedPathInPeeled π p) :
    t.SatisfiesP1 (π.flipEdges p) := by
  classical
  intro e hcross
  have hnotMem : e ∉ p := fun hmem =>
    not_isInsidePeeled_of_isCrossingEdge hcross (hpath.1 e hmem)
  simp [GraphOrientation.flipEdges, hnotMem, hP1 e hcross]

private lemma reverseEdges_excess {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet} (hrep : t.IsRepairPath π p) :
    t.excess (π.flipEdges p) + 1 = t.excess π := by
  open scoped Classical in
  rcases hrep.1 with ⟨hp, _, hstart, hend⟩
  set s := π.tail (p.head hp)
  set u := π.head (p.getLast hp)
  have hsu : s ≠ u := by
    intro h
    have h1 := hstart.2
    have h2 := hend.2
    rw [h] at h1
    omega
  have hpoint : ∀ v ∈ t.peeled,
      ((π.flipEdges p).outdegree v - 4 * a) + (if v = s then 1 else 0) =
        π.outdegree v - 4 * a := by
    intro v _
    have hout : (π.flipEdges p).outdegree v + (if s = v then 1 else 0) =
        π.outdegree v + (if u = v then 1 else 0) :=
      reverseEdges_outdegree_eq t π hrep v
    by_cases hvs : v = s
    · rw [hvs] at hout ⊢
      have hne : u ≠ s := hsu.symm
      have hgt : 4 * a < π.outdegree s := hstart.2
      simp only [↓reduceIte, hne] at hout ⊢
      omega
    · by_cases hvu : v = u
      · rw [hvu] at hout ⊢
        have hlt : π.outdegree u < 4 * a := hend.2
        have hne : s ≠ u := hsu
        have hne' : u ≠ s := hsu.symm
        simp only [hne, hne', ↓reduceIte] at hout ⊢
        omega
      · have hns : s ≠ v := fun h => hvs h.symm
        have hnu : u ≠ v := fun h => hvu h.symm
        simp only [hvs, hns, hnu, ↓reduceIte] at hout ⊢
        omega
  have hsum : (∑ v ∈ t.peeled, ((π.flipEdges p).outdegree v - 4 * a)) +
      (∑ v ∈ t.peeled, if v = s then (1 : ℕ) else 0) =
      ∑ v ∈ t.peeled, (π.outdegree v - 4 * a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpoint
  have h1 : (∑ v ∈ t.peeled, if v = s then (1 : ℕ) else 0) = 1 := by
    simp [hstart.1]
  simpa [Hierarchy.excess, h1] using hsum

private lemma repairOrientAfter_invariants {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (ha : 1 ≤ a)
    (hpeel : t.SatisfiesP1 t.peelingOrientation)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (O : Orientation (extendedSeq G t.interval.leftFin)) :
    ∀ i : ℕ, i ≤ t.initialExcess O →
      t.SatisfiesP1 (t.repairOrientAfter (t.initialOrientation O) i) ∧
      t.excess (t.repairOrientAfter (t.initialOrientation O) i) = t.initialExcess O - i := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [Hierarchy.repairOrientAfter] using initialOrientation_satisfiesP1 t O hpeel
    · simp [Hierarchy.repairOrientAfter, Hierarchy.initialExcess]
  | succ i ih =>
    obtain ⟨hP1_i, hex_i⟩ := ih (Nat.le_of_succ_le hi)
    let π_i := t.repairOrientAfter (t.initialOrientation O) i
    have hex_pos : 0 < t.excess π_i := by
      change 0 < t.excess (t.repairOrientAfter (t.initialOrientation O) i)
      omega
    have hover : ∃ v : V, t.IsOverfull π_i v :=
      (excess_pos_iff_exists_overfull t π_i).mp hex_pos
    have hexist : ∃ p : List t.reservedMultigraph.edgeSet, t.IsRepairPath π_i p :=
      exists_repairPath_of_overfull t ha h_sparse π_i hover
    have hpath_rep : t.IsRepairPath π_i (t.repairStepPath π_i) := by
      unfold Hierarchy.repairStepPath Hierarchy.chooseRepairPath
      rw [dif_pos hexist]
      exact hexist.choose_spec
    have hstep_eq : t.repairOrientAfter (t.initialOrientation O) (i + 1) =
        π_i.flipEdges (t.repairStepPath π_i) := by
      simp [Hierarchy.repairOrientAfter, Function.iterate_succ_apply', Hierarchy.repairStep, π_i]
    rw [hstep_eq]
    refine ⟨reverseEdges_satisfiesP1 t π_i hP1_i hpath_rep.1.2.1, ?_⟩
    have hdec := reverseEdges_excess t π_i hpath_rep
    have hex_i' : t.excess π_i = t.initialExcess O - i := hex_i
    omega

private lemma repairPathAt_isRepairPath {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (ha : 1 ≤ a)
    (hpeel : t.SatisfiesP1 t.peelingOrientation)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    {i : ℕ} (hi : i < t.initialExcess O) :
    t.IsRepairPath (t.repairOrientAfter (t.initialOrientation O) i)
      (t.repairPathAt (t.initialOrientation O) i) := by
  let π_i := t.repairOrientAfter (t.initialOrientation O) i
  have hinv := repairOrientAfter_invariants t ha hpeel h_sparse O i (Nat.le_of_lt hi)
  have hex_pos : 0 < t.excess π_i := by
    have hEq : t.excess π_i = t.initialExcess O - i := hinv.2
    omega
  have hover : ∃ v : V, t.IsOverfull π_i v :=
    (excess_pos_iff_exists_overfull t π_i).mp hex_pos
  have hexist : ∃ p : List t.reservedMultigraph.edgeSet, t.IsRepairPath π_i p :=
    exists_repairPath_of_overfull t ha h_sparse π_i hover
  unfold Hierarchy.repairPathAt Hierarchy.repairStepPath Hierarchy.chooseRepairPath
  rw [dif_pos hexist]
  exact hexist.choose_spec

private lemma excess_le_of_lt_repairPath_length {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (t : Hierarchy G a)
    (ha : 1 ≤ a)
    (h_sparse : ∀ Z : Finset V, Z ⊆ t.peeled →
      (t.reservedMultigraph.induce ((Z : Set V) ∪ (t.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card)
    (π : GraphOrientation t.reservedMultigraph)
    {p : List t.reservedMultigraph.edgeSet} (hrep : t.IsRepairPath π p)
    {h : ℕ} (hh : h < p.length) :
    (t.excess π : ℝ) ≤ 3 * (a : ℝ) * (t.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h := by
  have hgrow : ∀ m : ℕ, m ≤ h →
      4 * a * (bfsSet t π m).card + t.excess π ≤ 3 * a * (bfsSet t π (m + 1)).card := by
    intro m hm
    exact bfs_growth t π h_sparse m
      (fun v hv => not_underfull_of_lt_repairPath_length t π hrep hh hm hv)
  have h0 : (t.excess π : ℝ) ≤ 3 * (a : ℝ) * ((bfsSet t π 1).card : ℝ) := by
    have h0_nat : t.excess π ≤ 3 * a * (bfsSet t π 1).card :=
      le_trans (Nat.le_add_left _ _) (hgrow 0 (Nat.zero_le h))
    exact_mod_cast h0_nat
  have hchain : ∀ r : ℕ, r ≤ h →
      ((bfsSet t π 1).card : ℝ) ≤ ((bfsSet t π (r + 1)).card : ℝ) * (3 / 4 : ℝ) ^ r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep_nat : 4 * (bfsSet t π (r + 1)).card ≤ 3 * (bfsSet t π (r + 2)).card := by
        have hg := hgrow (r + 1) hr
        have ha_pos : 0 < a := by omega
        have hmul : a * (4 * (bfsSet t π (r + 1)).card) ≤
            a * (3 * (bfsSet t π (r + 2)).card) := by
          nlinarith
        exact Nat.le_of_mul_le_mul_left hmul ha_pos
      have hstep_real : ((bfsSet t π (r + 1)).card : ℝ) ≤
          ((bfsSet t π (r + 2)).card : ℝ) * (3 / 4 : ℝ) := by
        have hcast : (4 : ℝ) * ((bfsSet t π (r + 1)).card : ℝ) ≤
            (3 : ℝ) * ((bfsSet t π (r + 2)).card : ℝ) := by
          exact_mod_cast hstep_nat
        linarith
      have hpow_nonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ r := by positivity
      calc
        ((bfsSet t π 1).card : ℝ)
            ≤ ((bfsSet t π (r + 1)).card : ℝ) * (3 / 4 : ℝ) ^ r := ih (Nat.le_of_succ_le hr)
        _ ≤ (((bfsSet t π (r + 2)).card : ℝ) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hstep_real hpow_nonneg
        _ = ((bfsSet t π (r + 2)).card : ℝ) * (3 / 4 : ℝ) ^ (r + 1) := by
            rw [pow_succ]; ring
  have hzh : ((bfsSet t π (h + 1)).card : ℝ) ≤ (t.peeled.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (bfsSet_subset_peeled t π (h + 1))
  have ha_nonneg : (0 : ℝ) ≤ 3 * (a : ℝ) := by positivity
  have hpow_nonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ h := by positivity
  calc
    (t.excess π : ℝ)
        ≤ 3 * (a : ℝ) * ((bfsSet t π 1).card : ℝ) := h0
    _ ≤ 3 * (a : ℝ) * (((bfsSet t π (h + 1)).card : ℝ) * (3 / 4 : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left (hchain h le_rfl) ha_nonneg
    _ ≤ 3 * (a : ℝ) * ((t.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzh hpow_nonneg) ha_nonneg
    _ = 3 * (a : ℝ) * (t.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h := by ring

private lemma countP_nodup_eq_sum_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Bool) :
    ∀ (l : List α), l.Nodup →
      l.countP P = ∑ x : α, if x ∈ l ∧ P x = true then 1 else 0
  | [], _ => by simp
  | a :: rest, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨ha, hrest⟩
    have hsplit : ∀ x : α,
        (if x ∈ a :: rest ∧ P x = true then (1 : ℕ) else 0) =
          (if x = a ∧ P x = true then 1 else 0) + (if x ∈ rest ∧ P x = true then 1 else 0) := by
      intro x
      by_cases hx : x = a
      · subst hx; simp [ha]
      · simp [hx]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [← countP_nodup_eq_sum_indicator P rest hrest]
    have hsingle : (∑ x : α, if x = a ∧ P x = true then (1 : ℕ) else 0) =
        if P a = true then 1 else 0 := by
      by_cases hpa : P a = true
      · have hcongr : ∀ x : α,
            (if x = a ∧ P x = true then (1 : ℕ) else 0) = if x = a then 1 else 0 := by
          intro x
          by_cases hx : x = a <;> simp [hx, hpa]
        simp_rw [hcongr]
        simp [hpa]
      · have hcongr : ∀ x : α, (if x = a ∧ P x = true then (1 : ℕ) else 0) = 0 := by
          intro x
          by_cases hx : x = a <;> simp [hx, hpa]
        simp_rw [hcongr]
        simp [hpa]
    rw [hsingle, List.countP_cons]
    by_cases hpa : P a = true <;> simp [hpa, add_comm]

private lemma countP_finRange_eq_card_filter {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (List.finRange k).countP (fun i => decide (P i)) = (Finset.univ.filter P).card := by
  rw [countP_nodup_eq_sum_indicator (fun i => decide (P i)) (List.finRange k) (List.nodup_finRange k)]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.mem_finRange]

end Lem9Helpers

/-- Lemma 9 (Batched repair paths) (Section 4.2): for any interval `I` in the hierarchy,
in every orientation of `M_I` satisfying (P1) with at least one overfull vertex a repair path
exists; in particular, the `k_I` repair steps terminate with a valid orientation `π_I` of `M_I`,
and for every `h ≥ 0` at most `3α |P_I| (3/4)^h` of the `k_I` repair paths have more than `h`
edges. -/
theorem batched_repair_paths :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (I : (hierarchy G α).Node),
        (∀ (π : GraphOrientation I.reservedMultigraph),
          I.SatisfiesP1 π →
          (∃ v : V, I.IsOverfull π v) →
          ∃ p : List I.reservedMultigraph.edgeSet, I.IsRepairPath π p) ∧
        (∀ (O : Orientation (extendedSeq G I.interval.leftFin)),
          I.IsValidOrientation (I.repairOrient O) ∧
          ∀ (h : ℕ),
            ((I.repairPaths O).countP (fun p => decide (h < p.length)) : ℝ) ≤
              3 * (α : ℝ) * (I.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h) := by
  have h_lem_4 := single_interval_properties
  intro V _ T G a hStream I
  classical
  have h4 := (h_lem_4 V T G a hStream I).2
  dsimp only at h4
  have hpeel : I.subtree.SatisfiesP1 I.subtree.peelingOrientation := h4.2.1
  have h_sparse : ∀ Z : Finset V, Z ⊆ I.subtree.peeled →
      (I.subtree.reservedMultigraph.induce ((Z : Set V) ∪ (I.subtree.core : Set V))).edgeSet.ncard ≤
        3 * a * Z.card := h4.2.2.2
  have ha : 1 ≤ a := hStream.ha_pos
  constructor
  · intro π _ hover
    exact exists_repairPath_of_overfull I.subtree ha h_sparse π hover
  · intro O
    let t := I.subtree
    let k := t.initialExcess O
    constructor
    · have hinv := repairOrientAfter_invariants t ha hpeel h_sparse O k le_rfl
      have hP1 : t.SatisfiesP1 (t.repairOrient O) := hinv.1
      have hP2 : t.SatisfiesP2 (t.repairOrient O) := by
        rw [← excess_eq_zero_iff_satisfiesP2]
        simpa [Hierarchy.repairOrient, k] using hinv.2
      exact ⟨hP1, hP2⟩
    · intro h
      let B : ℝ := 3 * (a : ℝ) * (t.peeled.card : ℝ) * (3 / 4 : ℝ) ^ h
      have hB_nonneg : 0 ≤ B := by positivity
      let S : Finset (Fin k) :=
        Finset.univ.filter (fun i : Fin k => h < (t.repairPathAt (t.initialOrientation O) i.val).length)
      have hcnt_eq : (I.repairPaths O).countP (fun p => decide (h < p.length)) = S.card := by
        change ((List.finRange k).map (fun i : Fin k =>
          t.repairPathAt (t.initialOrientation O) i.val)).countP (fun p => decide (h < p.length)) = S.card
        rw [List.countP_map]
        exact countP_finRange_eq_card_filter
          (fun i : Fin k => h < (t.repairPathAt (t.initialOrientation O) i.val).length)
      have hS_le : S.card ≤ Nat.floor B := by
        let g : Fin k → ℕ := fun i => k - i.val
        have hmaps : ∀ i ∈ S, g i ∈ Finset.Icc 1 (Nat.floor B) := by
          intro i hi
          have hlt : h < (t.repairPathAt (t.initialOrientation O) i.val).length :=
            (Finset.mem_filter.mp hi).2
          have hrep := repairPathAt_isRepairPath t ha hpeel h_sparse O i.isLt
          have hinv := repairOrientAfter_invariants t ha hpeel h_sparse O i.val (Nat.le_of_lt i.isLt)
          have hbd := excess_le_of_lt_repairPath_length t ha h_sparse
            (t.repairOrientAfter (t.initialOrientation O) i.val) hrep hlt
          rw [hinv.2] at hbd
          have hle_floor : k - i.val ≤ Nat.floor B := Nat.le_floor hbd
          have hge_one : 1 ≤ k - i.val := by
            have := i.isLt
            omega
          exact Finset.mem_Icc.mpr ⟨hge_one, hle_floor⟩
        have hinj : Set.InjOn g (S : Set (Fin k)) := by
          intro i₁ _ i₂ _ hEq
          dsimp only [g] at hEq
          have h1 := i₁.isLt
          have h2 := i₂.isLt
          exact Fin.ext (by omega)
        have himg_sub : S.image g ⊆ Finset.Icc 1 (Nat.floor B) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          exact hmaps i hi
        have hcard_img : S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
        calc
          S.card = (S.image g).card := hcard_img
          _ ≤ (Finset.Icc 1 (Nat.floor B)).card := Finset.card_le_card himg_sub
          _ = Nat.floor B := by simp
      rw [hcnt_eq]
      calc
        (S.card : ℝ) ≤ (Nat.floor B : ℝ) := by exact_mod_cast hS_le
        _ ≤ B := Nat.floor_le hB_nonneg

end DynamicOrientation
