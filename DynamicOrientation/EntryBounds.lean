import Mathlib
import DynamicOrientation.TreeCounting
import DynamicOrientation.Sweep
import DynamicOrientation.Repair
set_option autoImplicit false

/-! # Repair Sweep and Entry Bounds

Instantiating the recursive sweep with the shortest-path repair constructor and proving Lemma 10
bounding future edges (`∑ f_I ≤ T`), forced crossing edges (`∑ w_I ≤ 22T`), and total initial
excess (`∑ k_I ≤ 23T`) (Section 4.3). -/

namespace DynamicOrientation

/-- The orientation-choosing function for Step 1 of `Visit` on a hierarchy `H` that constructs each node's
valid orientation `π_I` from the current orientation `O` of `G_ℓ` using the shortest-path repair procedure of
`the shortest-path repair procedure`. -/
noncomputable def repairOrientChooser {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (H : Hierarchy G a) : ValidOrientChooser H :=
  fun I O => I.repairOrient O

/-- Execute the recursive sweep on `hierarchy G α`, constructing each valid orientation `π_I` by the repair
procedure (`repairOrientChooser`) and using `arb` to orient unreserved insertions in Step 2 of
leaves. -/
noncomputable def repairSweepWith {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) (arb : UnreservedDirChooser G) :
    SweepExecution G a :=
  runSweep G a (repairOrientChooser (hierarchy G a)) arb

/-- The repair sweep execution on `hierarchy G α`: instantiates `runSweep` with the repair
orientation constructor `repairOrientChooser` and the arbitrary fixed rule `defaultUnreservedDirChooser G`
for unreserved leaf insertions. -/
noncomputable def repairSweep {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) : SweepExecution G a :=
  repairSweepWith G a (defaultUnreservedDirChooser G)

/-- The bundled repair output (initial orientation, repaired orientation `π_I`, sequence of `k_I` repair
paths, and counts `w_I`, `f_I`, `k_I`) at node `I` evaluated on the entry orientation
`S.entryOrient I` of a sweep execution `S`. For `S = repairSweep G a` (or `repairSweepWith`), this
is the repair computation performed in Step 1 of `Visit(I)`. -/
noncomputable def SweepExecution.repairOutput {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : RepairOutput I.subtree :=
  I.runRepair (S.entryOrient I)

/-- The initial orientation of `M_I` formed by rules (a)--(b) from the entry orientation
`S.entryOrient I` at node `I` of a sweep execution `S`. -/
noncomputable def SweepExecution.initialOrientation {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : GraphOrientation I.reservedMultigraph :=
  I.initialOrientation (S.entryOrient I)

/-- The count `f_I` of future edges in `M_I` at node `I` of a sweep execution `S`. -/
noncomputable def SweepExecution.futureEdgeCount {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (_ : SweepExecution G a) (I : (hierarchy G a).Node) : ℕ :=
  I.futureEdgeCount

/-- The finite set of forced crossing edges at node `I` with respect to the entry orientation
`S.entryOrient I` of a sweep execution `S`. -/
noncomputable def SweepExecution.forcedCrossingEdges {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : Finset (Fin T) :=
  I.forcedCrossingEdges (S.entryOrient I)

/-- The count `w_I` of forced crossing edges at node `I` with respect to the entry orientation
`S.entryOrient I` of a sweep execution `S`. -/
noncomputable def SweepExecution.forcedCrossingCount {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : ℕ :=
  I.forcedCrossingCount (S.entryOrient I)

/-- The initial excess `k_I` at node `I` with respect to the entry orientation `S.entryOrient I`
of a sweep execution `S`. -/
noncomputable def SweepExecution.initialExcess {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) : ℕ :=
  I.initialExcess (S.entryOrient I)

/-- The sequence of `k_I` repair paths at node `I` starting from the entry orientation
`S.entryOrient I` of a sweep execution `S`. -/
noncomputable def SweepExecution.repairPaths {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (S : SweepExecution G a) (I : (hierarchy G a).Node) :
    List (List I.reservedMultigraph.edgeSet) :=
  I.repairPaths (S.entryOrient I)

/-- The offline orientation sequence `O_0, ..., O_T` produced by `repairSweep G α`. -/
noncomputable def repairSweepOfflineSeq {V : Type*} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) : OfflineSequence G :=
  (repairSweep G a).offlineSeq

namespace EntryBoundsInternal

open scoped Classical
open SweepInternal

/-! ### Tree-node structural helpers (lift, sum decomposition, parent-child characterization) -/

section TreeStructure

variable {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}

def liftLeft {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} :
    L.Node ↪ (Hierarchy.nonLeaf I B p L R).Node where
  toFun n := ⟨.left :: n.path, by simp [Hierarchy.nodePaths, n.mem]⟩
  inj' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl

def liftRight {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} :
    R.Node ↪ (Hierarchy.nonLeaf I B p L R).Node where
  toFun n := ⟨.right :: n.path, by simp [Hierarchy.nodePaths, n.mem]⟩
  inj' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl

lemma mem_nodes {H : Hierarchy G a} (n : H.Node) : n ∈ H.nodes :=
  Finset.mem_map.mpr ⟨⟨n.path, n.mem⟩, Finset.mem_attach _ _, rfl⟩

lemma sum_nodes_leaf (I : Interval T) (B : Finset V)
    (p : Peeling (intervalMultigraph G I) B (3 * a))
    (f : (Hierarchy.leaf I B p).Node → ℕ) :
    ∑ n ∈ (Hierarchy.leaf I B p).nodes, f n = f (Hierarchy.leaf I B p).rootNode := by
  have h : (Hierarchy.leaf I B p).nodes = {(Hierarchy.leaf I B p).rootNode} := by
    ext ⟨path, hp⟩
    have hpath : path = [] := by simpa [Hierarchy.nodePaths] using hp
    subst hpath
    simp [mem_nodes, Hierarchy.rootNode]
  rw [h, Finset.sum_singleton]

lemma sum_nodes_internal (I : Interval T) (B : Finset V)
    (p : Peeling (intervalMultigraph G I) B (3 * a)) (L R : Hierarchy G a)
    (f : (Hierarchy.nonLeaf I B p L R).Node → ℕ) :
    ∑ n ∈ (Hierarchy.nonLeaf I B p L R).nodes, f n =
      f (Hierarchy.nonLeaf I B p L R).rootNode +
        ((∑ n ∈ L.nodes, f (liftLeft n)) + (∑ n ∈ R.nodes, f (liftRight n))) := by
  let H := Hierarchy.nonLeaf I B p L R
  let lL : L.Node ↪ H.Node := liftLeft
  let lR : R.Node ↪ H.Node := liftRight
  have hnodes : H.nodes = insert H.rootNode (L.nodes.map lL ∪ R.nodes.map lR) := by
    ext ⟨path, hp⟩
    refine ⟨fun _ => ?_, fun _ => mem_nodes _⟩
    cases path with
    | nil => exact Finset.mem_insert_self _ _
    | cons b q =>
      apply Finset.mem_insert_of_mem
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨q, hq⟩, mem_nodes _, rfl⟩)
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [H, Hierarchy.nodePaths] using hp
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨q, hq⟩, mem_nodes _, rfl⟩)
  have hnotmem : H.rootNode ∉ L.nodes.map lL ∪ R.nodes.map lR := by
    intro hm
    rcases Finset.mem_union.mp hm with hmL | hmR
    · rcases Finset.mem_map.mp hmL with ⟨_, _, heq⟩
      cases heq
    · rcases Finset.mem_map.mp hmR with ⟨_, _, heq⟩
      cases heq
  have hdisj : Disjoint (L.nodes.map lL) (R.nodes.map lR) := by
    rw [Finset.disjoint_left]
    intro _ hxL hxR
    rcases Finset.mem_map.mp hxL with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hxR with ⟨_, _, heq⟩
    cases heq
  change ∑ n ∈ H.nodes, f n = _
  rw [hnodes, Finset.sum_insert hnotmem, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]

lemma sum_internalNodes_internal (I : Interval T) (B : Finset V)
    (p : Peeling (intervalMultigraph G I) B (3 * a)) (L R : Hierarchy G a)
    (f : (Hierarchy.nonLeaf I B p L R).Node → ℕ) :
    ∑ n ∈ (Hierarchy.nonLeaf I B p L R).nonLeafNodes, f n =
      f (Hierarchy.nonLeaf I B p L R).rootNode +
        ((∑ n ∈ L.nonLeafNodes, f (liftLeft n)) + (∑ n ∈ R.nonLeafNodes, f (liftRight n))) := by
  simp only [Hierarchy.nonLeafNodes, Finset.sum_filter]
  rw [sum_nodes_internal]
  have hroot : (Hierarchy.nonLeaf I B p L R).rootNode.IsNonLeaf := rfl
  rw [if_pos hroot]
  rfl

lemma leftChild?_liftLeft {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} (n : L.Node) :
    (liftLeft (I := I) (B := B) (p := p) (L := L) (R := R) n).leftChild? =
      n.leftChild?.map liftLeft := by
  by_cases h : n.IsNonLeaf
  · rw [Hierarchy.Node.leftChild?, Hierarchy.Node.leftChild?,
      dif_pos (show (liftLeft n).IsNonLeaf from h), dif_pos h]
    rfl
  · rw [Hierarchy.Node.leftChild?, Hierarchy.Node.leftChild?,
      dif_neg (show ¬(liftLeft n).IsNonLeaf from h), dif_neg h]
    rfl

lemma rightChild?_liftLeft {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} (n : L.Node) :
    (liftLeft (I := I) (B := B) (p := p) (L := L) (R := R) n).rightChild? =
      n.rightChild?.map liftLeft := by
  by_cases h : n.IsNonLeaf
  · rw [Hierarchy.Node.rightChild?, Hierarchy.Node.rightChild?,
      dif_pos (show (liftLeft n).IsNonLeaf from h), dif_pos h]
    rfl
  · rw [Hierarchy.Node.rightChild?, Hierarchy.Node.rightChild?,
      dif_neg (show ¬(liftLeft n).IsNonLeaf from h), dif_neg h]
    rfl

lemma leftChild?_liftRight {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} (n : R.Node) :
    (liftRight (I := I) (B := B) (p := p) (L := L) (R := R) n).leftChild? =
      n.leftChild?.map liftRight := by
  by_cases h : n.IsNonLeaf
  · rw [Hierarchy.Node.leftChild?, Hierarchy.Node.leftChild?,
      dif_pos (show (liftRight n).IsNonLeaf from h), dif_pos h]
    rfl
  · rw [Hierarchy.Node.leftChild?, Hierarchy.Node.leftChild?,
      dif_neg (show ¬(liftRight n).IsNonLeaf from h), dif_neg h]
    rfl

lemma rightChild?_liftRight {I : Interval T} {B : Finset V}
    {p : Peeling (intervalMultigraph G I) B (3 * a)} {L R : Hierarchy G a} (n : R.Node) :
    (liftRight (I := I) (B := B) (p := p) (L := L) (R := R) n).rightChild? =
      n.rightChild?.map liftRight := by
  by_cases h : n.IsNonLeaf
  · rw [Hierarchy.Node.rightChild?, Hierarchy.Node.rightChild?,
      dif_pos (show (liftRight n).IsNonLeaf from h), dif_pos h]
    rfl
  · rw [Hierarchy.Node.rightChild?, Hierarchy.Node.rightChild?,
      dif_neg (show ¬(liftRight n).IsNonLeaf from h), dif_neg h]
    rfl

lemma elim_map {α β γ : Type*} (o : Option α) (f : α → β) (b : γ) (g : β → γ) :
    (o.map f).elim b g = o.elim b (fun x => g (f x)) := by
  cases o <;> rfl

/-- Sum over all nodes splits into root plus left and right children of all non-leaf intervals. -/
lemma sum_nodes_eq_root_add_children (H : Hierarchy G a) (f : H.Node → ℕ) :
    ∑ n ∈ H.nodes, f n =
      f H.rootNode +
        ∑ J ∈ H.nonLeafNodes, (J.leftChild?.elim 0 f + J.rightChild?.elim 0 f) := by
  induction H with
  | leaf I B p =>
    rw [sum_nodes_leaf]
    have hint : (Hierarchy.leaf I B p).nonLeafNodes = ∅ := by
      rw [Hierarchy.nonLeafNodes, Finset.filter_eq_empty_iff]
      intro ⟨path, hp⟩ _
      have hpath : path = [] := by simpa [Hierarchy.nodePaths] using hp
      subst hpath
      simp [Hierarchy.Node.IsNonLeaf, Hierarchy.Node.subtree, Hierarchy.subtree,
        Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf]
    rw [hint, Finset.sum_empty, Nat.add_zero]
  | nonLeaf I B p L R ihL ihR =>
    rw [sum_nodes_internal, sum_internalNodes_internal]
    have hroot_int : (Hierarchy.nonLeaf I B p L R).rootNode.IsNonLeaf := rfl
    have hrootL :
        (Hierarchy.nonLeaf I B p L R).rootNode.leftChild? = some (liftLeft L.rootNode) := by
      rw [Hierarchy.Node.leftChild?, dif_pos hroot_int]; rfl
    have hrootR :
        (Hierarchy.nonLeaf I B p L R).rootNode.rightChild? = some (liftRight R.rootNode) := by
      rw [Hierarchy.Node.rightChild?, dif_pos hroot_int]; rfl
    have hL := ihL (fun n => f (liftLeft n))
    have hR := ihR (fun n => f (liftRight n))
    simp only [hrootL, hrootR, Option.elim_some,
      leftChild?_liftLeft, rightChild?_liftLeft,
      leftChild?_liftRight, rightChild?_liftRight, elim_map]
    omega

/-- Every node of a hierarchy is either the root or a left/right child of an non-leaf interval. -/
lemma node_eq_root_or_child : ∀ (H : Hierarchy G a) (n : H.Node),
    n = H.rootNode ∨
      (∃ (J : H.Node) (hJ : J.IsNonLeaf), n = J.leftChild hJ) ∨
      (∃ (J : H.Node) (hJ : J.IsNonLeaf), n = J.rightChild hJ)
  | .leaf I B p, ⟨path, hp⟩ => by
    have hpath : path = [] := by simpa [Hierarchy.nodePaths] using hp
    subst hpath
    exact Or.inl rfl
  | .nonLeaf I B p L R, ⟨path, hp⟩ => by
    cases path with
    | nil => exact Or.inl rfl
    | cons b q =>
      cases b with
      | left =>
        have hq : q ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp
        rcases node_eq_root_or_child L ⟨q, hq⟩ with hroot | ⟨J, hJ, hL⟩ | ⟨J, hJ, hR⟩
        · right; left
          refine ⟨(Hierarchy.nonLeaf I B p L R).rootNode, rfl, ?_⟩
          have hq' : q = [] := congrArg Hierarchy.Node.path hroot
          subst hq'
          rfl
        · right; left
          refine ⟨liftLeft J, hJ, ?_⟩
          have hpath : q = (L.leftChild J hJ).path := congrArg Hierarchy.Node.path hL
          apply node_eq_of_path_eq
          change HierarchyBranch.left :: q = HierarchyBranch.left :: (L.leftChild J hJ).path
          rw [hpath]
        · right; right
          refine ⟨liftLeft J, hJ, ?_⟩
          have hpath : q = (L.rightChild J hJ).path := congrArg Hierarchy.Node.path hR
          apply node_eq_of_path_eq
          change HierarchyBranch.left :: q = HierarchyBranch.left :: (L.rightChild J hJ).path
          rw [hpath]
      | right =>
        have hq : q ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp
        rcases node_eq_root_or_child R ⟨q, hq⟩ with hroot | ⟨J, hJ, hL⟩ | ⟨J, hJ, hR⟩
        · right; right
          refine ⟨(Hierarchy.nonLeaf I B p L R).rootNode, rfl, ?_⟩
          have hq' : q = [] := congrArg Hierarchy.Node.path hroot
          subst hq'
          rfl
        · right; left
          refine ⟨liftRight J, hJ, ?_⟩
          have hpath : q = (R.leftChild J hJ).path := congrArg Hierarchy.Node.path hL
          apply node_eq_of_path_eq
          change HierarchyBranch.right :: q = HierarchyBranch.right :: (R.leftChild J hJ).path
          rw [hpath]
        · right; right
          refine ⟨liftRight J, hJ, ?_⟩
          have hpath : q = (R.rightChild J hJ).path := congrArg Hierarchy.Node.path hR
          apply node_eq_of_path_eq
          change HierarchyBranch.right :: q = HierarchyBranch.right :: (R.rightChild J hJ).path
          rw [hpath]

/-- If two nodes of a well-formed hierarchy contain the same 0-based step `k`, one is an ancestor
of the other. -/
lemma prefix_or_prefix_of_step_mem : ∀ (H : Hierarchy G a), WF H →
    ∀ (I₁ I₂ : H.Node) (k : ℕ),
      I₁.interval.left ≤ k → k < I₁.interval.right →
      I₂.interval.left ≤ k → k < I₂.interval.right →
      I₁.path <+: I₂.path ∨ I₂.path <+: I₁.path
  | .leaf I B p, _, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, _, _, _, _, _ => by
    have h1 : p₁ = [] := by simpa [Hierarchy.nodePaths] using hp₁
    have h2 : p₂ = [] := by simpa [Hierarchy.nodePaths] using hp₂
    subst h1; subst h2
    exact Or.inl (List.prefix_refl _)
  | .nonLeaf I B p L R, hWF, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, k, h1l, h1r, h2l, h2r => by
    rcases hWF with ⟨_, _, _, hLR, _, hWFL, hWFR⟩
    cases p₁ with
    | nil => exact Or.inl (List.nil_prefix)
    | cons b₁ q₁ =>
      cases p₂ with
      | nil => exact Or.inr (List.nil_prefix)
      | cons b₂ q₂ =>
        cases b₁ with
        | left =>
          have hq₁ : q₁ ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp₁
          cases b₂ with
          | left =>
            have hq₂ : q₂ ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp₂
            rcases prefix_or_prefix_of_step_mem L hWFL ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ k h1l h1r h2l h2r
              with h | h
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
          | right =>
            have hq₂ : q₂ ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp₂
            have hL := subtree_interval_nested L hWFL q₁ hq₁
            have hR := subtree_interval_nested R hWFR q₂ hq₂
            change k < (L.subtree q₁ hq₁).interval.right at h1r
            change (R.subtree q₂ hq₂).interval.left ≤ k at h2l
            omega
        | right =>
          have hq₁ : q₁ ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp₁
          cases b₂ with
          | left =>
            have hq₂ : q₂ ∈ L.nodePaths := by simpa [Hierarchy.nodePaths] using hp₂
            have hR := subtree_interval_nested R hWFR q₁ hq₁
            have hL := subtree_interval_nested L hWFL q₂ hq₂
            change (R.subtree q₁ hq₁).interval.left ≤ k at h1l
            change k < (L.subtree q₂ hq₂).interval.right at h2r
            omega
          | right =>
            have hq₂ : q₂ ∈ R.nodePaths := by simpa [Hierarchy.nodePaths] using hp₂
            rcases prefix_or_prefix_of_step_mem R hWFR ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ k h1l h1r h2l h2r
              with h | h
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

end TreeStructure

/-! ### Part 0: Entry orientations are `4α`-orientations -/

lemma isKOrientation_of_dir_eq {V : Type*} [Fintype V] {Γ₁ Γ₂ : SimpleGraph V} {k : ℕ}
    {O₁ : Orientation Γ₁} {O₂ : Orientation Γ₂} (hdir : O₁.dir = O₂.dir)
    (hO₂ : O₂.IsKOrientation k) : O₁.IsKOrientation k := by
  intro v
  have h := hO₂ v
  unfold Orientation.outdegree at h ⊢
  convert h using 2
  ext w
  simp [hdir]

lemma entryOrient_isKOrientation {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a)
    
    (arb : UnreservedDirChooser G)
    (I : (hierarchy G a).Node) :
    ((repairSweepWith G a arb).entryOrient I).IsKOrientation (4 * a) := by
  let H := hierarchy G a
  let cp := repairOrientChooser H
  have hplans : ∀ J : H.Node, J.IsValidOrientation ((runSweep G a cp arb).reservedOrient J) := by
    intro J
    rw [g_plan cp arb J]
    exact ((batched_repair_paths V T G a hG J).2 ((runSweep G a cp arb).entryOrient J)).1
  have hmoments : ∀ m : SweepCheckpoint H, ((runSweep G a cp arb).orientAt m).IsKOrientation (4 * a) :=
    (sweep_correctness V T G a hG cp arb hplans).1.1
  rcases node_eq_root_or_child H I with rfl | ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩
  · exact isKOrientation_of_dir_eq (g_entry_root cp arb) (hmoments .start)
  · exact isKOrientation_of_dir_eq (g_entry_left cp arb J hJ) (hmoments (.afterStep1 J))
  · have SJ := internalSetup wf_hierarchy J hJ
    have hLlt := (J.leftChild hJ).interval.lt
    have hRlt := (J.rightChild hJ).interval.lt
    have hRle := (J.rightChild hJ).interval.right_le
    have hLR := SJ.hLR
    let s : Fin (extendedLen T) := ⟨(J.rightChild hJ).interval.left - 1, by omega⟩
    have hs : s.val + 1 = (J.rightChild hJ).interval.left := by
      show (J.rightChild hJ).interval.left - 1 + 1 = _; omega
    exact isKOrientation_of_dir_eq (g_entry_right cp arb J hJ s hs) (hmoments (.afterStep s))

/-! ### Part 1: Future edge bound `∑_I f_I ≤ T` -/

lemma sum_futureEdgeCount_le {V : Type} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) (arb : UnreservedDirChooser G) :
    (∑ I ∈ (hierarchy G a).nodes, (repairSweepWith G a arb).futureEdgeCount I) ≤ T := by
  let H := hierarchy G a
  have hdisj : (H.nodes : Set H.Node).PairwiseDisjoint (fun I => I.futureReservedEdges) := by
    intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Hierarchy.Node.futureReservedEdges, Hierarchy.futureReservedEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, Hierarchy.IsFutureReservedEdge,
      Interval.steps, Finset.mem_Ioc] at hs₁ hs₂
    have hpre := prefix_or_prefix_of_step_mem H wf_hierarchy I₁ I₂ s.val
      (by change I₁.subtree.interval.left ≤ s.val; omega)
      (by change s.val < I₁.subtree.interval.right; omega)
      (by change I₂.subtree.interval.left ≤ s.val; omega)
      (by change s.val < I₂.subtree.interval.right; omega)
    rcases hpre with h12 | h21
    · exact hne (reserved_unique_on_path wf_hierarchy h12 (List.prefix_refl _) hs₁.1 hs₂.1)
    · exact hne (reserved_unique_on_path wf_hierarchy (List.prefix_refl _) h21 hs₁.1 hs₂.1)
  have hsum : (∑ I ∈ H.nodes, (repairSweepWith G a arb).futureEdgeCount I) =
      (H.nodes.biUnion (fun I => I.futureReservedEdges)).card := by
    rw [Finset.card_biUnion hdisj]
    rfl
  rw [hsum]
  calc (H.nodes.biUnion (fun I => I.futureReservedEdges)).card
      ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_le_univ _
    _ = T := Fintype.card_fin T

/-! ### Part 2: Forced crossing edge bound `∑_I w_I ≤ 22 * T` -/

lemma forcedEdgeCount_root_eq_zero {V : Type} [Fintype V] {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) (arb : UnreservedDirChooser G) :
    (repairSweepWith G a arb).forcedCrossingCount (hierarchy G a).rootNode = 0 := by
  unfold SweepExecution.forcedCrossingCount Hierarchy.Node.forcedCrossingCount Hierarchy.forcedCrossingCount
    Hierarchy.forcedCrossingEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  rcases hs.2.1 with ⟨_, _, hle, _, _⟩
  have h0 : (hierarchy G a).rootNode.subtree.interval.left = 0 := root_left
  rw [h0] at hle
  omega

lemma mem_coreEdges_iff {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    {t : Hierarchy G a} {s : Fin T} :
    s ∈ t.coreEdges ↔
      ∃ u v : V, IsInsertionAt G s s(u, v) ∧ IsLiveIn G s t.interval ∧
        u ∈ t.core ∧ v ∈ t.core := by
  unfold Hierarchy.coreEdges
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, intervalSubmultigraph]
  rw [Graph.edge_mem_iff_exists_isLink]
  constructor
  · rintro ⟨u, v, hlink⟩
    exact ⟨u, v, hlink.1.1, hlink.1.2, hlink.2.1, hlink.2.2⟩
  · rintro ⟨u, v, hins, hlive, hu, hv⟩
    exact ⟨u, v, ⟨⟨hins, hlive⟩, hu, hv⟩⟩

lemma child_forcedEdgeCount_le {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a)
    {J I I' : (hierarchy G a).Node}
    (hI_avail : I.avail = J.core)
    (hI_left : J.interval.left ≤ I.interval.left)
    (hI_right : I.interval.right ≤ J.interval.right)
    (hY : J.siblingOverlap = I.core ∩ I'.core)
    (hN : J.terminalEdges = J.coreEdges \ (I.coreEdges ∪ I'.coreEdges))
    (O : Orientation (extendedSeq G I.interval.leftFin))
    (hO : O.IsKOrientation (4 * a)) :
    I.forcedCrossingCount O ≤ 4 * a * J.siblingOverlap.card + J.terminalEdges.card := by
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.ha_pos; have := hG.ha_le; omega)
  let F : Finset (Fin T) := I.forcedCrossingEdges O
  let Y : Finset V := I.core ∩ I'.core
  let P1 : Fin T → Prop := fun s =>
    ∃ u v : V, I.reservedMultigraph.IsLink s u v ∧ u ∈ Y ∧ O.dir u v
  let F1 : Finset (Fin T) := F.filter P1
  let F2 : Finset (Fin T) := F.filter (fun s => ¬ P1 s)
  have hsplit : F.card = F1.card + F2.card := by
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      exact (Finset.mem_filter.mp hs2).2 (Finset.mem_filter.mp hs1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext s
    by_cases h : P1 s <;> simp [F1, F2, h]
  -- Case 1: F1.card ≤ 4 * a * Y.card
  have hF1 : F1.card ≤ 4 * a * Y.card := by
    let Eout : Finset (V × V) := (Y ×ˢ (Finset.univ : Finset V)).filter (fun p => O.dir p.1 p.2)
    let f : Fin T → V × V := fun s =>
      if h : P1 s then (h.choose, h.choose_spec.choose)
      else (Classical.arbitrary V, Classical.arbitrary V)
    have hmaps : Set.MapsTo f F1 Eout := by
      intro s hs
      have hP1 : P1 s := (Finset.mem_filter.mp hs).2
      simp only [f, dif_pos hP1]
      have hspec := hP1.choose_spec.choose_spec
      simp only [Eout, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true]
      exact ⟨hspec.2.1, hspec.2.2⟩
    have hinj : Set.InjOn f F1 := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hF₁ := (Finset.mem_filter.mp hs₁).1
      have hP₁ : P1 s₁ := (Finset.mem_filter.mp hs₁).2
      have hF₂ := (Finset.mem_filter.mp hs₂).1
      have hP₂ : P1 s₂ := (Finset.mem_filter.mp hs₂).2
      have hlive₁ : IsLiveAt G s₁ I.interval.left :=
        (Finset.mem_filter.mp hF₁).2.2.1
      have hlive₂ : IsLiveAt G s₂ I.interval.left :=
        (Finset.mem_filter.mp hF₂).2.2.1
      simp only [f, dif_pos hP₁, dif_pos hP₂] at hEq
      have hlink₁ := hP₁.choose_spec.choose_spec.1
      have hlink₂ := hP₂.choose_spec.choose_spec.1
      have hins₁ : IsInsertionAt G s₁ s(hP₁.choose, hP₁.choose_spec.choose) :=
        ((reserved_isLink_iff I.subtree s₁ _ _).mp hlink₁).1.1
      have hins₂ : IsInsertionAt G s₂ s(hP₂.choose, hP₂.choose_spec.choose) :=
        ((reserved_isLink_iff I.subtree s₂ _ _).mp hlink₂).1.1
      have heq_sym : s(hP₁.choose, hP₁.choose_spec.choose) =
          s(hP₂.choose, hP₂.choose_spec.choose) :=
        congrArg (fun p : V × V => s(p.1, p.2)) hEq
      rw [← heq_sym] at hins₂
      exact isLiveAt_unique_of_edge hG.toIsUpdateStream hins₁ hlive₁ hins₂ hlive₂
    have hcard_le : F1.card ≤ Eout.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hEout : Eout.card ≤ 4 * a * Y.card := by
      have hEeq : Eout.card = ∑ u ∈ Y, O.outdegree u := by
        rw [show Eout = Y.biUnion (fun u =>
              (Finset.univ.filter (fun v : V => O.dir u v)).image (fun v => (u, v))) by
            ext ⟨u, v⟩
            simp [Eout]]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          unfold Orientation.outdegree
          convert rfl
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hEeq]
      calc ∑ u ∈ Y, O.outdegree u
          ≤ ∑ _u ∈ Y, 4 * a := Finset.sum_le_sum fun u _ => hO u
        _ = Y.card * (4 * a) := by simp
        _ = 4 * a * Y.card := Nat.mul_comm _ _
    exact le_trans hcard_le hEout
  -- Case 2: F2 ⊆ J.coreEdges \ (I.coreEdges ∪ I'.coreEdges)
  have hF2 : F2.card ≤ (J.coreEdges \ (I.coreEdges ∪ I'.coreEdges)).card := by
    refine Finset.card_le_card ?_
    intro s hs
    have hFs : I.IsForcedCrossingEdge O s := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have hnotP1 : ¬ P1 s := (Finset.mem_filter.mp hs).2
    rcases hFs with ⟨_, hlive_left, u, v, hlink, hu_core, hv_peeled, hdir⟩
    have hlink_info := (reserved_isLink_iff I.subtree s u v).mp hlink
    have hins : IsInsertionAt G s s(u, v) := hlink_info.1.1
    have hu_avail : u ∈ I.avail := hlink_info.1.2.2.1
    have hv_avail : v ∈ I.avail := hlink_info.1.2.2.2
    have hu_not_I' : u ∉ I'.core := fun hu' =>
      hnotP1 ⟨u, v, hlink, Finset.mem_inter.mpr ⟨hu_core, hu'⟩, hdir⟩
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [Hierarchy.Node.coreEdges, mem_coreEdges_iff]
      refine ⟨u, v, hins, ?_, ?_, ?_⟩
      · refine ⟨I.interval.left, Finset.mem_Icc.mpr ⟨hI_left, le_trans I.interval.lt.le hI_right⟩,
          hlive_left⟩
      · change u ∈ J.core; rw [← hI_avail]; exact hu_avail
      · change v ∈ J.core; rw [← hI_avail]; exact hv_avail
    · rw [Finset.mem_union, not_or]
      constructor
      · intro hsI
        have hmem : s ∈ (intervalSubmultigraph G I.interval (I.core : Set V)).edgeSet :=
          (Finset.mem_filter.mp hsI).2
        exact hlink_info.2 hmem
      · intro hsI'
        rw [Hierarchy.Node.coreEdges, mem_coreEdges_iff] at hsI'
        rcases hsI' with ⟨x, y, hins', _, hx', hy'⟩
        have heq : s(u, v) = s(x, y) := isInsertionAt_unique_edge hins hins'
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu_not_I' hx'
        · exact hu_not_I' hy'
  rw [hY, hN]
  change F.card ≤ 4 * a * Y.card + (J.coreEdges \ (I.coreEdges ∪ I'.coreEdges)).card
  omega

lemma internal_children_forced_le {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a)
    
    (arb : UnreservedDirChooser G)
    (J : (hierarchy G a).Node) (hJ : J.IsNonLeaf) :
    let S := repairSweepWith G a arb
    S.forcedCrossingCount (J.leftChild hJ) + S.forcedCrossingCount (J.rightChild hJ) ≤
      8 * (a * J.siblingOverlap.card) + 2 * J.terminalEdges.card := by
  intro S
  let H := hierarchy G a
  have SJ := internalSetup wf_hierarchy J hJ
  rcases children_spec H J hJ with ⟨I₀, B₀, p₀, L₀, R₀, hJsub, hLsub, hRsub, _, _⟩
  have hLsub' : (J.leftChild hJ).subtree = L₀ := hLsub
  have hRsub' : (J.rightChild hJ).subtree = R₀ := hRsub
  have hY_LR : J.siblingOverlap = (J.leftChild hJ).core ∩ (J.rightChild hJ).core := by
    rw [Hierarchy.Node.siblingOverlap, Hierarchy.Node.core, Hierarchy.Node.core,
      hJsub, hLsub', hRsub']
    ext v
    simp [Hierarchy.siblingOverlap]
  have hY_RL : J.siblingOverlap = (J.rightChild hJ).core ∩ (J.leftChild hJ).core := by
    rw [hY_LR, Finset.inter_comm]
  have hN_LR : J.terminalEdges =
      J.coreEdges \ ((J.leftChild hJ).coreEdges ∪ (J.rightChild hJ).coreEdges) := by
    rw [Hierarchy.Node.terminalEdges, Hierarchy.Node.coreEdges, Hierarchy.Node.coreEdges,
      Hierarchy.Node.coreEdges, hJsub, hLsub', hRsub']
    ext s
    simp [Hierarchy.terminalEdges]
  have hN_RL : J.terminalEdges =
      J.coreEdges \ ((J.rightChild hJ).coreEdges ∪ (J.leftChild hJ).coreEdges) := by
    rw [hN_LR, Finset.union_comm]
  have hLlt := (J.leftChild hJ).interval.lt
  have hRlt := (J.rightChild hJ).interval.lt
  have hL_bound := child_forcedEdgeCount_le hG SJ.hLa (le_of_eq SJ.hLl.symm)
    (by have := SJ.hLR; have := SJ.hRr; omega) hY_LR hN_LR
    (S.entryOrient (J.leftChild hJ))
    (entryOrient_isKOrientation hG  arb (J.leftChild hJ))
  have hR_bound := child_forcedEdgeCount_le hG SJ.hRa
    (by have := SJ.hLl; have := SJ.hLR; omega) (le_of_eq SJ.hRr) hY_RL hN_RL
    (S.entryOrient (J.rightChild hJ))
    (entryOrient_isKOrientation hG  arb (J.rightChild hJ))
  change (J.leftChild hJ).forcedCrossingCount (S.entryOrient (J.leftChild hJ)) +
      (J.rightChild hJ).forcedCrossingCount (S.entryOrient (J.rightChild hJ)) ≤ _
  linarith

lemma sum_forcedEdgeCount_le {V : Type} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsBoundedArboricityStream G a)
    (arb : UnreservedDirChooser G) :
    (∑ I ∈ (hierarchy G a).nodes, (repairSweepWith G a arb).forcedCrossingCount I) ≤ 22 * T := by
  let H := hierarchy G a
  let S := repairSweepWith G a arb
  rw [sum_nodes_eq_root_add_children H S.forcedCrossingCount, forcedEdgeCount_root_eq_zero, zero_add]
  have hstep :
      ∑ J ∈ H.nonLeafNodes,
          (J.leftChild?.elim 0 S.forcedCrossingCount + J.rightChild?.elim 0 S.forcedCrossingCount) ≤
        ∑ J ∈ H.nonLeafNodes, (8 * (a * J.siblingOverlap.card) + 2 * J.terminalEdges.card) := by
    refine Finset.sum_le_sum fun J hJmem => ?_
    have hJ : J.IsNonLeaf := (Finset.mem_filter.mp hJmem).2
    rw [Hierarchy.Node.leftChild?, Hierarchy.Node.rightChild?, dif_pos hJ, dif_pos hJ]
    exact internal_children_forced_le hG  arb J hJ
  have hlem6 := overlaps_and_terminal_edges V T G a hG
  have hsub : H.nonLeafNodes ⊆ H.nodes := Finset.filter_subset _ _
  have hN_sub :
      (∑ J ∈ H.nonLeafNodes, J.terminalEdges.card) ≤ ∑ J ∈ H.nodes, J.terminalEdges.card :=
    Finset.sum_le_sum_of_subset hsub
  calc ∑ J ∈ H.nonLeafNodes,
          (J.leftChild?.elim 0 S.forcedCrossingCount + J.rightChild?.elim 0 S.forcedCrossingCount)
      ≤ ∑ J ∈ H.nonLeafNodes, (8 * (a * J.siblingOverlap.card) + 2 * J.terminalEdges.card) := hstep
    _ = 8 * (∑ J ∈ H.nonLeafNodes, a * J.siblingOverlap.card) +
          2 * (∑ J ∈ H.nonLeafNodes, J.terminalEdges.card) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> rw [← Finset.mul_sum]
    _ ≤ 8 * (2 * T) + 2 * (3 * T) :=
        Nat.add_le_add (Nat.mul_le_mul_left 8 hlem6.1)
          (Nat.mul_le_mul_left 2 (le_trans hN_sub hlem6.2))
    _ = 22 * T := by omega

/-! ### Part 3: Initial excess bound `k_I ≤ w_I + f_I` and `∑_I k_I ≤ 23 * T` -/

lemma isLiveAt_left_or_future {V : Type*} {T : ℕ} {G : Fin (T + 1) → SimpleGraph V}
    {I : Interval T} {s : Fin T} (hlive : IsLiveIn G s I) :
    IsLiveAt G s I.left ∨ s.val + 1 ∈ I.steps := by
  rcases hlive with ⟨t, ht, e, hins, hst, htle, hnodel⟩
  rcases Finset.mem_Icc.mp ht with ⟨hlt, htr⟩
  by_cases hle : s.val + 1 ≤ I.left
  · left
    refine ⟨e, hins, hle, le_trans I.lt.le I.right_le, ?_⟩
    intro d hsd hdle
    exact hnodel d hsd (le_trans hdle hlt)
  · right
    exact Finset.mem_Ioc.mpr ⟨by omega, le_trans hst htr⟩

lemma initialOrientation_dir_of_insidePeeled_live {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsUpdateStream G) (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (e : t.reservedMultigraph.edgeSet)
    (hinsP : t.IsInsidePeeled e.1)
    (hlive : IsLiveAt G e.1 t.interval.left) :
    O.dir ((t.initialOrientation O).tail e) ((t.initialOrientation O).head e) := by
  let P := t.peelingOrientation
  have hins : IsInsertionAt G e.1 s(P.tail e, P.head e) :=
    (graphOrientation_insertion t P e).1
  have hadj : (extendedSeq G t.interval.leftFin).Adj (P.tail e) (P.head e) :=
    (SimpleGraph.mem_edgeSet _).mp
      (mem_edgeSet_of_isLiveAt hG (le_trans t.interval.lt.le t.interval.right_le) hins hlive)
  unfold Hierarchy.initialOrientation
  dsimp only
  split_ifs with h1 h2
  · exact h2
  · rcases O.total hadj with h | h
    · exact h
    · exact False.elim (h2 h)
  · exact False.elim (h1 ⟨hinsP, hlive⟩)

lemma node_initialExcess_le {V : Type*} [Fintype V] {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ}
    (hG : IsUpdateStream G) (t : Hierarchy G a)
    (O : Orientation (extendedSeq G t.interval.leftFin))
    (hO : O.IsKOrientation (4 * a)) :
    t.initialExcess O ≤ t.forcedCrossingCount O + t.futureEdgeCount := by
  let π₀ := t.initialOrientation O
  let A : V → Finset t.reservedMultigraph.edgeSet := fun v =>
    Finset.univ.filter (fun e => π₀.tail e = v ∧ IsLiveAt G e.1 t.interval.left ∧
      O.dir (π₀.tail e) (π₀.head e))
  let B : V → Finset t.reservedMultigraph.edgeSet := fun v =>
    Finset.univ.filter (fun e => π₀.tail e = v ∧ t.IsForcedCrossingEdge O e.1)
  let C : V → Finset t.reservedMultigraph.edgeSet := fun v =>
    Finset.univ.filter (fun e => π₀.tail e = v ∧ t.IsFutureReservedEdge e.1)
  -- Per-vertex bound: outdegree(v) - 4α ≤ |B(v)| + |C(v)|
  have hv_bound : ∀ v ∈ t.peeled, π₀.outdegree v - 4 * a ≤ (B v).card + (C v).card := by
    intro v hv
    let Out : Finset t.reservedMultigraph.edgeSet := Finset.univ.filter (fun e => π₀.tail e = v)
    have hOut_eq : π₀.outdegree v = Out.card := by
      unfold GraphOrientation.outdegree
      convert rfl
    have hcover : Out ⊆ A v ∪ (B v ∪ C v) := by
      intro e he
      have htail : π₀.tail e = v := (Finset.mem_filter.mp he).2
      have hinfo := graphOrientation_insertion t π₀ e
      rcases isLiveAt_left_or_future hinfo.2.1 with hlive | hfut
      · by_cases hdir : O.dir (π₀.tail e) (π₀.head e)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail, hlive, hdir⟩)
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail, ?_⟩
          have hadj : (extendedSeq G t.interval.leftFin).Adj (π₀.tail e) (π₀.head e) :=
            (SimpleGraph.mem_edgeSet _).mp
              (mem_edgeSet_of_isLiveAt hG (le_trans t.interval.lt.le t.interval.right_le)
                hinfo.1 hlive)
          have hrev : O.dir (π₀.head e) (π₀.tail e) := by
            rcases O.total hadj with h | h
            · exact False.elim (hdir h)
            · exact h
          have hhead_core : π₀.head e ∈ t.core := by
            by_contra hnotcore
            have hhead_peeled : π₀.head e ∈ t.peeled :=
              (mem_peeled_iff t (π₀.head e)).mpr ⟨hinfo.2.2.2.1, hnotcore⟩
            have hinsP : t.IsInsidePeeled e.1 :=
              ⟨π₀.tail e, π₀.head e, π₀.isLink e, htail.symm ▸ hv, hhead_peeled⟩
            exact hdir (initialOrientation_dir_of_insidePeeled_live hG t O e hinsP hlive)
          have hcross : t.IsCrossingEdge e.1 :=
            ⟨π₀.tail e, π₀.head e, π₀.isLink e, htail.symm ▸ hv, hhead_core⟩
          exact ⟨hcross, hlive, π₀.head e, π₀.tail e, (π₀.isLink e).symm, hhead_core,
            htail.symm ▸ hv, hrev⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail, e.2, hfut⟩
    have hA_le : (A v).card ≤ 4 * a := by
      have hmaps : Set.MapsTo π₀.head (A v) (Finset.univ.filter (fun w : V => O.dir v w)) := by
        intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨htail, _, hdir⟩
        rw [htail] at hdir
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir⟩
      have hinj : Set.InjOn π₀.head (A v) := by
        intro e₁ he₁ e₂ he₂ hEq
        rcases (Finset.mem_filter.mp he₁).2 with ⟨htail₁, hlive₁, _⟩
        rcases (Finset.mem_filter.mp he₂).2 with ⟨htail₂, hlive₂, _⟩
        have hins₁ := (graphOrientation_insertion t π₀ e₁).1
        have hins₂ := (graphOrientation_insertion t π₀ e₂).1
        rw [htail₁] at hins₁
        rw [htail₂, ← hEq] at hins₂
        exact Subtype.ext (isLiveAt_unique_of_edge hG hins₁ hlive₁ hins₂ hlive₂)
      calc (A v).card
          ≤ (Finset.univ.filter (fun w : V => O.dir v w)).card :=
            Finset.card_le_card_of_injOn π₀.head hmaps hinj
        _ = O.outdegree v := by
            unfold Orientation.outdegree
            convert rfl
        _ ≤ 4 * a := hO v
    have hOut_le : Out.card ≤ (A v).card + (B v).card + (C v).card := by
      calc Out.card
          ≤ (A v ∪ (B v ∪ C v)).card := Finset.card_le_card hcover
        _ ≤ (A v).card + (B v ∪ C v).card := Finset.card_union_le _ _
        _ ≤ (A v).card + ((B v).card + (C v).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = (A v).card + (B v).card + (C v).card := (Nat.add_assoc _ _ _).symm
    rw [hOut_eq]
    omega
  -- Sum over v ∈ t.peeled; B(v) are pairwise disjoint and inject into forcedCrossingEdges, likewise C(v)
  have hB_sum : (∑ v ∈ t.peeled, (B v).card) ≤ t.forcedCrossingCount O := by
    have hdisj : (t.peeled : Set V).PairwiseDisjoint B := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.1.symm.trans (Finset.mem_filter.mp he₂).2.1)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, _, hvB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvB).2.2⟩
  have hC_sum : (∑ v ∈ t.peeled, (C v).card) ≤ t.futureEdgeCount := by
    have hdisj : (t.peeled : Set V).PairwiseDisjoint C := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.1.symm.trans (Finset.mem_filter.mp he₂).2.1)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, _, hvC⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvC).2.2⟩
  calc t.initialExcess O
      = ∑ v ∈ t.peeled, (π₀.outdegree v - 4 * a) := rfl
    _ ≤ ∑ v ∈ t.peeled, ((B v).card + (C v).card) := Finset.sum_le_sum hv_bound
    _ = (∑ v ∈ t.peeled, (B v).card) + (∑ v ∈ t.peeled, (C v).card) := Finset.sum_add_distrib
    _ ≤ t.forcedCrossingCount O + t.futureEdgeCount := Nat.add_le_add hB_sum hC_sum

end EntryBoundsInternal

open EntryBoundsInternal

/-- Lemma 10 (Forced crossing edges and initial excess, explicit constants) (Section 4.3):
summed over all intervals `I` of the hierarchy during the repair sweep,
`∑_I f_I ≤ T`, `∑_I w_I ≤ 22 T`, and `∑_I k_I ≤ 23 T`. -/
theorem forced_crossings_and_excess_explicit :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (unres : UnreservedDirChooser G),
        let S := repairSweepWith G α unres
        (∑ I ∈ (hierarchy G α).nodes, S.futureEdgeCount I) ≤ T ∧
        (∑ I ∈ (hierarchy G α).nodes, S.forcedCrossingCount I) ≤ 22 * T ∧
        (∑ I ∈ (hierarchy G α).nodes, S.initialExcess I) ≤ 23 * T := by
  intro V _ T G a hG arb
  let H := hierarchy G a
  let S := repairSweepWith G a arb
  have hfut : (∑ I ∈ H.nodes, S.futureEdgeCount I) ≤ T :=
    sum_futureEdgeCount_le G a arb
  have hforc : (∑ I ∈ H.nodes, S.forcedCrossingCount I) ≤ 22 * T :=
    sum_forcedEdgeCount_le hG  arb
  have hexcess : (∑ I ∈ H.nodes, S.initialExcess I) ≤ 23 * T := by
    have hper : ∀ I ∈ H.nodes, S.initialExcess I ≤ S.forcedCrossingCount I + S.futureEdgeCount I := by
      intro I _
      exact node_initialExcess_le hG.toIsUpdateStream I.subtree (S.entryOrient I)
        (entryOrient_isKOrientation hG  arb I)
    calc (∑ I ∈ H.nodes, S.initialExcess I)
        ≤ ∑ I ∈ H.nodes, (S.forcedCrossingCount I + S.futureEdgeCount I) := Finset.sum_le_sum hper
      _ = (∑ I ∈ H.nodes, S.forcedCrossingCount I) + (∑ I ∈ H.nodes, S.futureEdgeCount I) :=
          Finset.sum_add_distrib
      _ ≤ 22 * T + T := Nat.add_le_add hforc hfut
      _ = 23 * T := by omega
  exact ⟨hfut, hforc, hexcess⟩

/-- Lemma 10 (Forced crossing edges and initial excess, asymptotic form as stated in
Section 4.3): `∑_I f_I ≤ T`, `∑_I w_I = O(T)`, and `∑_I k_I = O(T)`. -/
theorem forced_crossings_and_excess :
    ∃ C_w C_k : ℝ, 0 < C_w ∧ 0 < C_k ∧
      ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
        IsBoundedArboricityStream G α →
        ∀ (unres : UnreservedDirChooser G),
          let S := repairSweepWith G α unres
          (∑ I ∈ (hierarchy G α).nodes, S.futureEdgeCount I) ≤ T ∧
          ((∑ I ∈ (hierarchy G α).nodes, S.forcedCrossingCount I : ℕ) : ℝ) ≤ C_w * (T : ℝ) ∧
          ((∑ I ∈ (hierarchy G α).nodes, S.initialExcess I : ℕ) : ℝ) ≤ C_k * (T : ℝ) := by
  have h_lem_10 := forced_crossings_and_excess_explicit
  refine ⟨22, 23, by norm_num, by norm_num, ?_⟩
  intro V _ T G α hG unres
  have h := h_lem_10 V T G α hG unres
  refine ⟨h.1, ?_, ?_⟩
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2

end DynamicOrientation
