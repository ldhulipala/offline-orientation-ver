import Mathlib
import DynamicOrientation.Stream
set_option autoImplicit false

/-! # Extended Sequence, Dyadic Intervals, and Interval Multigraphs

Padding the update sequence to a power of two `T'`, dyadic intervals `I = [ℓ, r]`, edge lifetimes,
interval multigraphs `𝒢_I`, and Properties (L1)--(L2) (Section 3). -/

namespace DynamicOrientation

/-- The extended sequence length `T' = 2 ^ ⌈log₂ T⌉` (so for `T ≥ 1`, `T ≤ T' < 2T`). -/
def extendedLen (T : ℕ) : ℕ :=
  2 ^ Nat.clog 2 T

/-- The extended sequence of snapshots `G_0, G_1, ..., G_{T'}` obtained by appending `T' - T` idle
updates that leave the graph unchanged (`G_t = G_T` for `T < t ≤ T'`). -/
def extendedSeq {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) :
    Fin (extendedLen T + 1) → SimpleGraph V :=
  fun t => G ⟨min t.val T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- `IsIdleStep T t` holds when step `t` (`1 ≤ t ≤ T'`) is one of the `T' - T` appended idle
updates (`T < t ≤ T'`), leaving the graph unchanged (`G_{t-1} = G_t = G_T`). -/
def IsIdleStep (T : ℕ) (t : ℕ) : Prop :=
  T < t ∧ t ≤ extendedLen T

/-- An interval `I = [ℓ, r]` of the extended sequence of length `T' = extendedLen T` is a pair
of natural numbers satisfying `0 ≤ ℓ < r ≤ T'`. -/
structure Interval (T : ℕ) where
  /-- Left endpoint `ℓ`. -/
  left : ℕ
  /-- Right endpoint `r`. -/
  right : ℕ
  /-- Strict ordering `ℓ < r`. -/
  lt : left < right
  /-- Upper bound `r ≤ T'`. -/
  right_le : right ≤ extendedLen T

/-- The length `t_I = r - ℓ` of an interval `I = [ℓ, r]`. -/
def Interval.length {T : ℕ} (I : Interval T) : ℕ :=
  I.right - I.left

/-- The finite set of snapshot indices `ℓ, ℓ + 1, ..., r` contained in `I = [ℓ, r]`. -/
def Interval.snapshots {T : ℕ} (I : Interval T) : Finset ℕ :=
  Finset.Icc I.left I.right

/-- The finite set of step indices `ℓ + 1, ..., r` contained in `I = [ℓ, r]`, where step `t` is
the `t`-th update of the extended sequence transforming `G_{t-1}` into `G_t`. -/
def Interval.steps {T : ℕ} (I : Interval T) : Finset ℕ :=
  Finset.Ioc I.left I.right

/-- The full interval `[0, T']` covering all snapshots and steps of the extended sequence. -/
def Interval.full (T : ℕ) : Interval T where
  left := 0
  right := extendedLen T
  lt := Nat.two_pow_pos (Nat.clog 2 T)
  right_le := le_rfl

/-- The midpoint `m = (ℓ + r) / 2` of an interval `I = [ℓ, r]`. -/
def Interval.midpoint {T : ℕ} (I : Interval T) : ℕ :=
  (I.left + I.right) / 2

/-- The left half `L = [ℓ, m]` obtained by bisecting an even-length interval `I = [ℓ, r]` at
its midpoint `m = (ℓ + r) / 2`. -/
def Interval.leftHalf {T : ℕ} (I : Interval T) (heven : Even I.length) : Interval T where
  left := I.left
  right := I.midpoint
  lt := by
    rcases heven with ⟨k, hk⟩
    have hlt := I.lt
    dsimp [Interval.midpoint, Interval.length] at *
    omega
  right_le := by
    have hlt := I.lt
    have hle := I.right_le
    dsimp [Interval.midpoint] at *
    omega

/-- The right half `R = [m, r]` obtained by bisecting an even-length interval `I = [ℓ, r]` at
its midpoint `m = (ℓ + r) / 2`. -/
def Interval.rightHalf {T : ℕ} (I : Interval T) (heven : Even I.length) : Interval T where
  left := I.midpoint
  right := I.right
  lt := by
    rcases heven with ⟨k, hk⟩
    have hlt := I.lt
    dsimp [Interval.midpoint, Interval.length] at *
    omega
  right_le := I.right_le

/-- The left endpoint `ℓ` of `I = [ℓ, r]` as an index into `extendedSeq G`. -/
def Interval.leftFin {T : ℕ} (I : Interval T) : Fin (extendedLen T + 1) :=
  ⟨I.left, Nat.lt_succ_of_le (I.lt.le.trans I.right_le)⟩

/-- The right endpoint `r` of `I = [ℓ, r]` as an index into `extendedSeq G`. -/
def Interval.rightFin {T : ℕ} (I : Interval T) : Fin (extendedLen T + 1) :=
  ⟨I.right, Nat.lt_succ_of_le I.right_le⟩

/-- The midpoint `m = (ℓ + r) / 2` of `I = [ℓ, r]` as an index into `extendedSeq G`. -/
def Interval.midpointFin {T : ℕ} (I : Interval T) : Fin (extendedLen T + 1) :=
  ⟨I.midpoint, by
    have hlt := I.lt
    have hle := I.right_le
    dsimp [Interval.midpoint] at *
    omega⟩

/-- Step `s : Fin T` (representing the `(s.val + 1)`-th update from `G s.castSucc` to `G s.succ`)
inserts the undirected edge `e`. -/
def IsInsertionAt {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (s : Fin T) (e : Sym2 V) : Prop :=
  IsEdgeInsertion (G s.castSucc) (G s.succ) e

/-- Step `d : Fin T` (representing the `(d.val + 1)`-th update from `G d.castSucc` to `G d.succ`)
deletes the undirected edge `e`. -/
def IsDeletionAt {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (d : Fin T) (e : Sym2 V) : Prop :=
  IsEdgeDeletion (G d.castSucc) (G d.succ) e

/-- Step `s : Fin T` starts an edge lifetime (i.e. inserts some edge). Because `G_0` is empty and
each of the `T` non-idle updates inserts at most one edge, lifetimes are uniquely identified by
their insertion step `s : Fin T`. -/
def IsLifetime {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) (s : Fin T) : Prop :=
  ∃ e : Sym2 V, IsInsertionAt G s e

/-- The finite set of all edge lifetimes of the update stream `G` (represented by their insertion
steps in `Fin T`; there are at most `T` lifetimes in total). -/
noncomputable def lifetimes {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V) :
    Finset (Fin T) :=
  open scoped Classical in
  Finset.univ.filter (fun s : Fin T => IsLifetime G s)

/-- The lifetime inserted at step `s : Fin T` (1-based step `s₀ = s.val + 1`) is live at extended
snapshot `G_t` (`t : ℕ`, `0 ≤ t ≤ extendedLen T`) when `s` inserts some edge `e`, `s.val + 1 ≤ t`,
`t ≤ extendedLen T`, and `e` is not deleted at any step `d` with `s < d` and `d.val + 1 ≤ t`.
Equivalently, it is live at snapshots `G_{s₀}, ..., G_{d₀ - 1}` if `e` is next deleted at 1-based
step `d₀ = d.val + 1`, and at `G_{s₀}, ..., G_{T'}` if `e` is never deleted after step `s₀`. -/
def IsLiveAt {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (s : Fin T) (t : ℕ) : Prop :=
  ∃ e : Sym2 V, IsInsertionAt G s e ∧ s.val + 1 ≤ t ∧ t ≤ extendedLen T ∧
    ∀ d : Fin T, s < d → d.val + 1 ≤ t → ¬IsDeletionAt G d e

/-- The lifetime inserted at step `s : Fin T` is live at some snapshot of the interval
`I = [ℓ, r]`. -/
def IsLiveIn {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (s : Fin T) (I : Interval T) : Prop :=
  ∃ t ∈ I.snapshots, IsLiveAt G s t

/-- For an interval `I = [ℓ, r]`, the interval multigraph `𝒢_I` on `V` (with ambient edge type
`Fin T`) has vertex set `Set.univ` and one edge `s` between `u` and `v` for every lifetime of
`{u, v}` inserted at step `s` that is live at some snapshot of `I`. -/
def intervalMultigraph {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (I : Interval T) : Graph V (Fin T) where
  vertexSet := Set.univ
  IsLink s u v := IsInsertionAt G s s(u, v) ∧ IsLiveIn G s I
  edgeSet := {s : Fin T | IsLiveIn G s I}
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨Sym2.eq_swap ▸ h.1, h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun s u v x y h1 h2 => by
    have heq : s(u, v) = s(x, y) := by
      have hmem : s(u, v) ∈ (G s.succ).edgeSet := by
        rw [h1.1.2.2]
        exact Set.mem_insert _ _
      rw [h2.1.2.2] at hmem
      rcases Set.mem_insert_iff.mp hmem with h | h
      · exact h
      · exact False.elim (h1.1.2.1 h)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink := fun s => by
    constructor
    · rintro ⟨t, ht, e, he, hlive⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, v, he, t, ht, s(u, v), he, hlive⟩
    · rintro ⟨_, _, _, hlive⟩
      exact hlive
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

/-- For an interval `I = [ℓ, r]` and a vertex subset `B ⊆ V`, the sub-multigraph `𝒢_I[B]` of `𝒢_I`
on vertex set `B` consisting of all edges of `𝒢_I` with both endpoints in `B`. -/
def intervalSubmultigraph {V : Type*} {T : ℕ} (G : Fin (T + 1) → SimpleGraph V)
    (I : Interval T) (B : Set V) : Graph V (Fin T) :=
  (intervalMultigraph G I).induce B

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

private lemma mem_edgeSet_of_live {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V}
    (hvalid : ∀ d : Fin T, IsEdgeUpdate (G d.castSucc) (G d.succ))
    {s : Fin T} {e : Sym2 V} (hins : IsInsertionAt G s e)
    {k : ℕ} (hs_le : s.val + 1 ≤ k) (hk_le : k ≤ T)
    (hnodel : ∀ d : Fin T, s < d → d.val + 1 ≤ k → ¬IsDeletionAt G d e) :
    e ∈ (G ⟨k, Nat.lt_succ_of_le hk_le⟩).edgeSet := by
  induction k, hs_le using Nat.le_induction with
  | base =>
    have hidx : (⟨s.val + 1, Nat.lt_succ_of_le hk_le⟩ : Fin (T + 1)) = s.succ := by
      ext
      rfl
    rw [hidx, hins.2.2]
    exact Set.mem_insert _ _
  | succ k hs_le ih =>
    have hk_le' : k ≤ T := Nat.le_of_succ_le hk_le
    have hprev : e ∈ (G ⟨k, Nat.lt_succ_of_le hk_le'⟩).edgeSet :=
      ih hk_le' (fun d hlt hd => hnodel d hlt (Nat.le_succ_of_le hd))
    let d : Fin T := ⟨k, Nat.lt_of_succ_le hk_le⟩
    have hd_cast : d.castSucc = ⟨k, Nat.lt_succ_of_le hk_le'⟩ := by
      ext
      rfl
    have hd_succ : d.succ = ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ := by
      ext
      rfl
    rw [← hd_succ]
    rw [← hd_cast] at hprev
    rcases hvalid d with ⟨e', hins'⟩ | ⟨e', hdel'⟩
    · rw [hins'.2.2]
      exact Set.mem_insert_of_mem _ hprev
    · rw [hdel'.2]
      refine ⟨hprev, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff] at heq
      subst heq
      have hslt : s < d := by
        change s.val < k
        omega
      exact hnodel d hslt le_rfl hdel'

private lemma eq_of_isLiveAt_same_edge {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V}
    (hvalid : ∀ d : Fin T, IsEdgeUpdate (G d.castSucc) (G d.succ))
    {s₁ s₂ : Fin T} {e : Sym2 V} {t : ℕ}
    (hins₁ : IsInsertionAt G s₁ e) (hins₂ : IsInsertionAt G s₂ e)
    (hs₁ : s₁.val + 1 ≤ t) (hs₂ : s₂.val + 1 ≤ t)
    (hnodel₁ : ∀ d : Fin T, s₁ < d → d.val + 1 ≤ t → ¬IsDeletionAt G d e)
    (hnodel₂ : ∀ d : Fin T, s₂ < d → d.val + 1 ≤ t → ¬IsDeletionAt G d e) :
    s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exfalso
    have hmem : e ∈ (G ⟨s₂.val, Nat.lt_succ_of_le (Nat.le_of_lt s₂.isLt)⟩).edgeSet :=
      mem_edgeSet_of_live hvalid hins₁ hlt (Nat.le_of_lt s₂.isLt)
        (fun d hd1 hd2 => hnodel₁ d hd1 (by omega))
    have hidx : (⟨s₂.val, Nat.lt_succ_of_le (Nat.le_of_lt s₂.isLt)⟩ : Fin (T + 1)) = s₂.castSucc := by
      ext
      rfl
    rw [hidx] at hmem
    exact hins₂.2.1 hmem
  · exact heq
  · exfalso
    have hmem : e ∈ (G ⟨s₁.val, Nat.lt_succ_of_le (Nat.le_of_lt s₁.isLt)⟩).edgeSet :=
      mem_edgeSet_of_live hvalid hins₂ hgt (Nat.le_of_lt s₁.isLt)
        (fun d hd1 hd2 => hnodel₂ d hd1 (by omega))
    have hidx : (⟨s₁.val, Nat.lt_succ_of_le (Nat.le_of_lt s₁.isLt)⟩ : Fin (T + 1)) = s₁.castSucc := by
      ext
      rfl
    rw [hidx] at hmem
    exact hins₁.2.1 hmem

/-- Properties (L1)--(L2) of interval multigraphs `𝒢_I` (Section 3):
- (L1) For every `W ⊆ V`, at most `α |W| + t_I` edges of `𝒢_I` have both endpoints in `W`.
- (L2) When `I` is bisected at `m` into `L` and `R`, every edge of `𝒢_L` or `𝒢_R` belongs to
  `𝒢_I`, and every edge belonging to both `𝒢_L` and `𝒢_R` is live at `G_m`. -/
theorem interval_multigraph_properties :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      ∀ (I : Interval T),
        (∀ (W : Finset V),
          (intervalSubmultigraph G I (W : Set V)).edgeSet.ncard ≤ α * W.card + I.length) ∧
        (∀ (heven : Even I.length),
          let L := I.leftHalf heven
          let R := I.rightHalf heven
          (∀ e : Fin T,
            e ∈ (intervalMultigraph G L).edgeSet ∨ e ∈ (intervalMultigraph G R).edgeSet →
              e ∈ (intervalMultigraph G I).edgeSet) ∧
          (∀ e : Fin T,
            e ∈ (intervalMultigraph G L).edgeSet ∧ e ∈ (intervalMultigraph G R).edgeSet →
              IsLiveAt G e I.midpoint)) := by
  have h_clm_arboricity := arboricity_edge_bound
  intro V _ T G a hstream I
  constructor
  · -- Part (L1)
    intro W
    let S : Set (Fin T) := (intervalSubmultigraph G I (W : Set V)).edgeSet
    let S_live : Set (Fin T) := {s ∈ S | IsLiveAt G s I.left}
    let S_ins : Set (Fin T) := {s ∈ S | I.left < s.val + 1 ∧ s.val + 1 ≤ I.right}
    have hcover : S ⊆ S_live ∪ S_ins := by
      intro s hs
      have hliveIn : IsLiveIn G s I := by
        rcases ((intervalSubmultigraph G I (W : Set V)).edge_mem_iff_exists_isLink s).mp hs with
          ⟨u, v, huv⟩
        rw [intervalSubmultigraph, Graph.induce_isLink] at huv
        exact huv.1.2
      rcases hliveIn with ⟨t, ht, e, hins, hs_le, ht_ext, hnodel⟩
      have ht_bounds : I.left ≤ t ∧ t ≤ I.right := Finset.mem_Icc.mp ht
      by_cases hle : s.val + 1 ≤ I.left
      · left
        refine ⟨hs, e, hins, hle, le_trans ht_bounds.1 ht_ext, ?_⟩
        intro d hlt hd
        exact hnodel d hlt (le_trans hd ht_bounds.1)
      · right
        exact ⟨hs, by omega, by omega⟩
    have hncard_le : S.ncard ≤ S_live.ncard + S_ins.ncard := by
      calc
        S.ncard ≤ (S_live ∪ S_ins).ncard := Set.ncard_le_ncard hcover (Set.toFinite _)
        _ ≤ S_live.ncard + S_ins.ncard := Set.ncard_union_le S_live S_ins
    have hS_ins : S_ins.ncard ≤ I.length := by
      let g : S_ins → (Finset.Ioc I.left I.right : Set ℕ) :=
        fun x => ⟨x.1.val + 1, Finset.mem_Ioc.mpr x.2.2⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        apply Subtype.ext
        apply Fin.ext
        have hval : x.1.val + 1 = y.1.val + 1 := congrArg Subtype.val hxy
        omega
      have hcard : Nat.card S_ins ≤ Nat.card (Finset.Ioc I.left I.right : Set ℕ) :=
        Nat.card_le_card_of_injective g hg_inj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ioc] at hcard
      exact hcard
    have hS_live : S_live.ncard ≤ a * W.card := by
      let t₀ : Fin (T + 1) := ⟨min I.left T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      have hex_sym2 : ∀ s ∈ S_live,
          ∃ e' : Sym2 (W : Set V), IsInsertionAt G s (Sym2.map Subtype.val e') := by
        intro s hs
        rcases ((intervalSubmultigraph G I (W : Set V)).edge_mem_iff_exists_isLink s).mp hs.1 with
          ⟨u, v, huv⟩
        rw [intervalSubmultigraph, Graph.induce_isLink] at huv
        refine ⟨s(⟨u, huv.2.1⟩, ⟨v, huv.2.2⟩), ?_⟩
        simpa [Sym2.map_pair_eq] using huv.1.1
      let f : S_live → ((G t₀).induce (W : Set V)).edgeSet := fun x =>
        ⟨Classical.choose (hex_sym2 x.1 x.2), by
          set e' : Sym2 (W : Set V) := Classical.choose (hex_sym2 x.1 x.2)
          have he' : IsInsertionAt G x.1 (Sym2.map Subtype.val e') :=
            Classical.choose_spec (hex_sym2 x.1 x.2)
          rcases x.2.2 with ⟨e₁, hins₁, hs_le, _, hnodel₁⟩
          have heq : Sym2.map Subtype.val e' = e₁ := isInsertionAt_unique he' hins₁
          have hmem : Sym2.map Subtype.val e' ∈ (G t₀).edgeSet := by
            rw [heq]
            exact mem_edgeSet_of_live hstream.valid_update hins₁
              (le_min hs_le x.1.isLt) (Nat.min_le_right _ _)
              (fun d hlt hd => hnodel₁ d hlt (le_trans hd (Nat.min_le_left _ _)))
          have hmem' : ∀ e'' : Sym2 (W : Set V),
              Sym2.map Subtype.val e'' ∈ (G t₀).edgeSet →
              e'' ∈ ((G t₀).induce (W : Set V)).edgeSet := by
            intro e'' h''
            induction e'' using Sym2.ind with
            | _ u v =>
              simpa [Sym2.map_pair_eq, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using h''
          exact hmem' e' hmem⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        have hchoose : Classical.choose (hex_sym2 x.1 x.2) =
            Classical.choose (hex_sym2 y.1 y.2) := congrArg Subtype.val hxy
        set e : Sym2 V := Sym2.map Subtype.val (Classical.choose (hex_sym2 x.1 x.2))
        have hins_x : IsInsertionAt G x.1 e := Classical.choose_spec (hex_sym2 x.1 x.2)
        have hins_y : IsInsertionAt G y.1 e := by
          dsimp [e]
          rw [hchoose]
          exact Classical.choose_spec (hex_sym2 y.1 y.2)
        rcases x.2.2 with ⟨e₁, hins₁, hs₁, _, hnodel₁⟩
        rcases y.2.2 with ⟨e₂, hins₂, hs₂, _, hnodel₂⟩
        have heq₁ : e = e₁ := isInsertionAt_unique hins_x hins₁
        have heq₂ : e = e₂ := isInsertionAt_unique hins_y hins₂
        rw [← heq₁] at hnodel₁
        rw [← heq₂] at hnodel₂
        exact eq_of_isLiveAt_same_edge hstream.valid_update hins_x hins_y hs₁ hs₂ hnodel₁ hnodel₂
      have hcard : Nat.card S_live ≤ Nat.card ((G t₀).induce (W : Set V)).edgeSet :=
        Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
      exact le_trans hcard ((h_clm_arboricity V).2 T G a hstream t₀ W)
    change S.ncard ≤ a * W.card + I.length
    omega
  · -- Part (L2)
    intro heven
    dsimp only
    constructor
    · intro e he
      have hleft_le : I.left ≤ I.midpoint := by
        have hlt := I.lt
        dsimp [Interval.midpoint]
        omega
      have hmid_le : I.midpoint ≤ I.right := by
        have hlt := I.lt
        dsimp [Interval.midpoint]
        omega
      rcases he with heL | heR
      · rcases heL with ⟨t, ht, hlive⟩
        refine ⟨t, ?_, hlive⟩
        exact Finset.Icc_subset_Icc_right hmid_le ht
      · rcases heR with ⟨t, ht, hlive⟩
        refine ⟨t, ?_, hlive⟩
        exact Finset.Icc_subset_Icc_left hleft_le ht
    · intro e ⟨heL, heR⟩
      rcases heL with ⟨t₁, ht₁, ed₁, _, hs₁, _, _⟩
      rcases heR with ⟨t₂, ht₂, ed₂, hins₂, _, ht₂_ext, hnodel₂⟩
      have ht₁_le : t₁ ≤ I.midpoint := (Finset.mem_Icc.mp ht₁).2
      have hmid_le : I.midpoint ≤ t₂ := (Finset.mem_Icc.mp ht₂).1
      refine ⟨ed₂, hins₂, le_trans hs₁ ht₁_le, le_trans hmid_le ht₂_ext, ?_⟩
      intro d hlt hd
      exact hnodel₂ d hlt (le_trans hd hmid_le)

end DynamicOrientation
