import Mathlib
import DynamicOrientation.SingleInterval
set_option autoImplicit false

/-! # Total Core Size Across the Hierarchy

Lemma 7: summing `α |C_I|` over all non-leaf intervals yields at most `2 T' H < 4 T H = O(T H)`,
where `H = 1 + log₂(n/α)` (Section 3). -/

namespace DynamicOrientation

private lemma buildHierarchy_subtree_props {V : Type*} {T : ℕ}
    (G : Fin (T + 1) → SimpleGraph V) (a : ℕ) :
    ∀ (j : ℕ) (I : Interval T) (hlen : I.length = 2 ^ j) (B : Finset V)
      (p : List HierarchyBranch) (hp : p ∈ (buildHierarchy G a j I hlen B).nodePaths),
      p.length ≤ j ∧
      ((buildHierarchy G a j I hlen B).subtree p hp).interval.length = 2 ^ (j - p.length) ∧
      (((buildHierarchy G a j I hlen B).subtree p hp).IsNonLeaf →
        4 * a < ((buildHierarchy G a j I hlen B).subtree p hp).core.card)
  | 0, I, hlen, B, p, hp => by
      simp only [buildHierarchy, Hierarchy.nodePaths, Finset.mem_singleton] at hp
      subst hp
      refine ⟨by simp, ?_, ?_⟩
      · simpa [buildHierarchy, Hierarchy.subtree, Hierarchy.interval] using hlen
      · intro h
        simp [buildHierarchy, Hierarchy.subtree, Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h
  | k + 1, I, hlen, B, p, hp => by
      simp only [buildHierarchy] at hp ⊢
      split_ifs at hp ⊢ with hstop
      · simp only [Hierarchy.nodePaths, Finset.mem_singleton] at hp
        subst hp
        refine ⟨by simp, ?_, ?_⟩
        · simpa [Hierarchy.subtree, Hierarchy.interval] using hlen
        · intro h
          simp [Hierarchy.subtree, Hierarchy.IsNonLeaf, Hierarchy.isNonLeaf] at h
      · cases p with
        | nil =>
            refine ⟨by simp, ?_, ?_⟩
            · simpa [Hierarchy.subtree, Hierarchy.interval] using hlen
            · intro _
              change 4 * a < (peelInterval G I B a).core.card
              omega
        | cons b q =>
            cases b with
            | left =>
                have hq := buildHierarchy_subtree_props G a k _ _ _ q
                  (by simpa [Hierarchy.nodePaths] using hp)
                refine ⟨Nat.succ_le_succ hq.1, ?_, ?_⟩
                · simpa [Hierarchy.subtree, Nat.succ_sub_succ_eq_sub] using hq.2.1
                · simpa [Hierarchy.subtree] using hq.2.2
            | right =>
                have hq := buildHierarchy_subtree_props G a k _ _ _ q
                  (by simpa [Hierarchy.nodePaths] using hp)
                refine ⟨Nat.succ_le_succ hq.1, ?_, ?_⟩
                · simpa [Hierarchy.subtree, Nat.succ_sub_succ_eq_sub] using hq.2.1
                · simpa [Hierarchy.subtree] using hq.2.2

private lemma card_filter_path_length_le {V : Type*} {T : ℕ}
    {G : Fin (T + 1) → SimpleGraph V} {a : ℕ} (H : Hierarchy G a)
    (S : Finset H.Node) (d : ℕ) :
    (S.filter (fun m => m.path.length = d)).card ≤ 2 ^ d := by
  let f : H.Node → (Fin d → Bool) := fun m i =>
    match m.path[i.val]? with
    | some .left => false
    | _ => true
  have hinj : Set.InjOn f (S.filter (fun m => m.path.length = d) : Set H.Node) := by
    intro m₁ hm₁ m₂ hm₂ hf
    have hlen₁ : m₁.path.length = d := (Finset.mem_filter.mp hm₁).2
    have hlen₂ : m₂.path.length = d := (Finset.mem_filter.mp hm₂).2
    rcases m₁ with ⟨p₁, hp₁⟩
    rcases m₂ with ⟨p₂, hp₂⟩
    dsimp only at hlen₁ hlen₂
    congr 1
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    have hi : i < d := hlen₁ ▸ hi₁
    have hfi := congr_fun hf ⟨i, hi⟩
    dsimp only [f] at hfi
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hfi
    cases h₁ : p₁[i] <;> cases h₂ : p₂[i] <;> simp_all
  calc
    (S.filter (fun m => m.path.length = d)).card
        ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 ^ d := by simp

private lemma extendedLen_lt_two_mul {T : ℕ} (hT : 1 ≤ T) :
    2 ^ Nat.clog 2 T < 2 * T := by
  by_cases h1 : T = 1
  · subst h1; norm_num
  · have h2 : 1 < T := by omega
    have hpos : 0 < Nat.clog 2 T := Nat.clog_pos (by norm_num) h2
    have hlt : 2 ^ (Nat.clog 2 T - 1) < T :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos (by norm_num))
    have hpow : 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private lemma H_ge_one {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) :
    1 ≤ 1 + Real.logb 2 ((n : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h1 : (1 : ℝ) ≤ (n : ℝ) / (a : ℝ) :=
    (one_le_div ha_pos).mpr (by exact_mod_cast hn)
  have hlog : 0 ≤ Real.logb 2 ((n : ℝ) / (a : ℝ)) :=
    Real.logb_nonneg (by norm_num) h1
  linarith

private lemma high_range_sum_le (a n K : ℕ) :
    ∑ k ∈ (Finset.range (K + 1)).filter (fun k => a * n ≤ 2 ^ k),
      ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 2 := by
  set k₀ := Nat.clog 2 (a * n)
  have hsub : (Finset.range (K + 1)).filter (fun k => a * n ≤ 2 ^ k) ⊆
      Finset.Ico k₀ (K + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
    exact ⟨(Nat.clog_le_iff_le_pow (by norm_num)).mpr hk.2, hk.1⟩
  have hnonneg : ∀ k ∈ Finset.Ico k₀ (K + 1),
      (0 : ℝ) ≤ ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := fun _ _ => by positivity
  calc
    ∑ k ∈ (Finset.range (K + 1)).filter (fun k => a * n ≤ 2 ^ k),
        ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Ico k₀ (K + 1), ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
    _ = ∑ j ∈ Finset.range (K + 1 - k₀), ((a * n : ℕ) : ℝ) / ((2 ^ (k₀ + j) : ℕ) : ℝ) :=
        Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ j ∈ Finset.range (K + 1 - k₀), (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
        have hpow_j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        push_cast
        rw [pow_add, one_div, inv_pow, div_le_iff₀ (mul_pos hpow_pos hpow_j_pos)]
        have hcancel : ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ j) = (2 : ℝ) ^ k₀ := by
          field_simp
        rw [hcancel]
        exact_mod_cast Nat.le_pow_clog (by norm_num) (a * n)
    _ ≤ 2 := sum_geometric_two_le (K + 1 - k₀)

private lemma mid_range_card_le_logb {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 2 * a ^ 2 < 2 ^ k ∧ 2 ^ k < a * n) :
    (S.card : ℝ) ≤ Real.logb 2 ((n : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact Real.logb_nonneg (by norm_num) ((one_le_div ha_pos).mpr (by exact_mod_cast hn))
  · set q := S.card
    set kmin := S.min' hne
    set kmax := S.max' hne
    have hq_pos : 1 ≤ q := hne.card_pos
    have hsub : S ⊆ Finset.Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hcard_le : q ≤ kmax + 1 - kmin := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    have hk_le : kmin + (q - 1) ≤ kmax := by
      have : kmin ≤ kmax := S.min'_le kmax (S.max'_mem hne)
      omega
    have hmin_gt : 2 * a ^ 2 < 2 ^ kmin := (hS kmin (S.min'_mem hne)).1
    have hmax_lt : 2 ^ kmax < a * n := (hS kmax (S.max'_mem hne)).2
    have hpow_nat : a ^ 2 * 2 ^ q < a * n := by
      have h1 : a ^ 2 * 2 ^ q = (2 * a ^ 2) * 2 ^ (q - 1) := by
        have hqpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
        rw [hqpow]; ring
      have h2 : (2 * a ^ 2) * 2 ^ (q - 1) < 2 ^ kmin * 2 ^ (q - 1) :=
        Nat.mul_lt_mul_of_pos_right hmin_gt (Nat.two_pow_pos _)
      have h3 : 2 ^ kmin * 2 ^ (q - 1) ≤ 2 ^ kmax := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) hk_le
      omega
    have hpow_nat' : a * 2 ^ q < n := by
      have : a * (a * 2 ^ q) < a * n := by
        calc a * (a * 2 ^ q) = a ^ 2 * 2 ^ q := by ring
        _ < a * n := hpow_nat
      exact Nat.lt_of_mul_lt_mul_left this
    have hpow_real : (2 : ℝ) ^ q < (n : ℝ) / (a : ℝ) := by
      rw [lt_div_iff₀ ha_pos]
      have : ((a * 2 ^ q : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hpow_nat'
      push_cast at this
      linarith
    have hlt_log : (q : ℝ) < Real.logb 2 ((n : ℝ) / (a : ℝ)) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num)
        (div_pos (by exact_mod_cast (by omega : 0 < n)) ha_pos)]
      simpa [Real.rpow_natCast] using hpow_real
    exact le_of_lt hlt_log

private lemma abstract_lem_7 {ι : Type*} [DecidableEq ι]
    (IntNodes : Finset ι) (exp coreCard : ι → ℕ) {a n T : ℕ}
    (ha : 1 ≤ a) (hn : a ≤ n) (hT : 1 ≤ T)
    (hK : ∀ I ∈ IntNodes, exp I ≤ Nat.clog 2 T)
    (hstop : ∀ I ∈ IntNodes, 4 * a < coreCard I)
    (hcore_le_n : ∀ I ∈ IntNodes, coreCard I ≤ n)
    (hlem4 : ∀ I ∈ IntNodes, a * coreCard I ≤ 2 * 2 ^ exp I)
    (hlevel : ∀ k ≤ Nat.clog 2 T,
      (IntNodes.filter (fun I => exp I = k)).card * 2 ^ k ≤ 2 ^ Nat.clog 2 T) :
    let T' : ℕ := 2 ^ Nat.clog 2 T
    let H : ℝ := 1 + Real.logb 2 ((n : ℝ) / (a : ℝ))
    (∑ I ∈ IntNodes, ((a * coreCard I : ℕ) : ℝ)) ≤ 2 * (T' : ℝ) * H ∧
      2 * (T' : ℝ) * H < 4 * (T : ℝ) * H := by
  intro T' H
  set K := Nat.clog 2 T
  have hT'_pos : (0 : ℝ) < T' := by exact_mod_cast Nat.two_pow_pos K
  have hexp_gt : ∀ I ∈ IntNodes, 2 * a ^ 2 < 2 ^ exp I := by
    intro I hI
    have h1 : 4 * a < coreCard I := hstop I hI
    have h2 : a * coreCard I ≤ 2 * 2 ^ exp I := hlem4 I hI
    have h3 : 4 * a ^ 2 < a * coreCard I := by
      calc 4 * a ^ 2 = a * (4 * a) := by ring
      _ < a * coreCard I := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    omega
  have hgroup : ∑ I ∈ IntNodes, ((a * coreCard I : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (K + 1),
        ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := exp) (t := Finset.range (K + 1))]
    intro I hI
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK I hI))
  set S_all := (Finset.range (K + 1)).filter (fun k => 2 * a ^ 2 < 2 ^ k)
  set S_high := S_all.filter (fun k => a * n ≤ 2 ^ k)
  set S_mid := S_all.filter (fun k => ¬ a * n ≤ 2 ^ k)
  have hzero_inactive : ∀ k ∈ Finset.range (K + 1), ¬ 2 * a ^ 2 < 2 ^ k →
      ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) = 0 := by
    intro k _ hnot
    apply Finset.sum_eq_zero
    intro I hI
    simp only [Finset.mem_filter] at hI
    exfalso; exact hnot (hI.2 ▸ hexp_gt I hI.1)
  have hsplit : ∑ I ∈ IntNodes, ((a * coreCard I : ℕ) : ℝ) =
      (∑ k ∈ S_high, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)) +
      (∑ k ∈ S_mid, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)) := by
    rw [hgroup]
    have hfilt : ∑ k ∈ Finset.range (K + 1),
        ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) =
        ∑ k ∈ S_all, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (K + 1)) (fun k => 2 * a ^ 2 < 2 ^ k)]
      have h2 : ∑ k ∈ (Finset.range (K + 1)).filter (fun k => ¬ 2 * a ^ 2 < 2 ^ k),
          ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun k hk =>
          hzero_inactive k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
      rw [h2, add_zero]
    rw [hfilt, ← Finset.sum_filter_add_sum_filter_not S_all (fun k => a * n ≤ 2 ^ k)]
  have hhigh : ∑ k ∈ S_high, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
      ≤ 2 * (T' : ℝ) := by
    have hstep1 : ∑ k ∈ S_high, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
        ≤ ∑ k ∈ S_high, (T' : ℝ) * (((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k ≤ K :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      have h1 : ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ) ≤
          ((IntNodes.filter (fun I => exp I = k)).card : ℝ) * ((a * n : ℕ) : ℝ) := by
        calc ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
            ≤ ∑ _I ∈ IntNodes.filter (fun I => exp I = k), ((a * n : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro I hI
              exact_mod_cast Nat.mul_le_mul_left a (hcore_le_n I (Finset.mem_filter.mp hI).1)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ((IntNodes.filter (fun I => exp I = k)).card : ℝ) ≤ (T' : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.two_pow_pos k)]
        exact_mod_cast hlevel k hkK
      calc ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
          ≤ ((IntNodes.filter (fun I => exp I = k)).card : ℝ) * ((a * n : ℕ) : ℝ) := h1
        _ ≤ ((T' : ℝ) / ((2 ^ k : ℕ) : ℝ)) * ((a * n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (T' : ℝ) * (((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by ring
    have hsub_high : S_high ⊆ (Finset.range (K + 1)).filter (fun k => a * n ≤ 2 ^ k) := by
      intro k hk
      simp only [S_high, S_all, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    have htail : ∑ k ∈ S_high, ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_high (fun _ _ _ => by positivity)).trans
        (high_range_sum_le a n K)
    calc ∑ k ∈ S_high, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
        ≤ ∑ k ∈ S_high, (T' : ℝ) * (((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := hstep1
      _ = (T' : ℝ) * ∑ k ∈ S_high, ((a * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (T' : ℝ) * 2 := mul_le_mul_of_nonneg_left htail hT'_pos.le
      _ = 2 * (T' : ℝ) := by ring
  have hmid : ∑ k ∈ S_mid, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
      ≤ 2 * (T' : ℝ) * Real.logb 2 ((n : ℝ) / (a : ℝ)) := by
    have hstep1 : ∑ k ∈ S_mid, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
        ≤ ∑ _k ∈ S_mid, (2 * (T' : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k ≤ K :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      have hnat : ∑ I ∈ IntNodes.filter (fun I => exp I = k), a * coreCard I ≤ 2 * T' := by
        calc ∑ I ∈ IntNodes.filter (fun I => exp I = k), a * coreCard I
            ≤ ∑ _I ∈ IntNodes.filter (fun I => exp I = k), (2 * 2 ^ k) := by
              apply Finset.sum_le_sum
              intro I hI
              rw [← (Finset.mem_filter.mp hI).2]
              exact hlem4 I (Finset.mem_filter.mp hI).1
          _ = (IntNodes.filter (fun I => exp I = k)).card * (2 * 2 ^ k) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * ((IntNodes.filter (fun I => exp I = k)).card * 2 ^ k) := by ring
          _ ≤ 2 * T' := Nat.mul_le_mul_left 2 (hlevel k hkK)
      exact_mod_cast hnat
    have hSmid_spec : ∀ k ∈ S_mid, 2 * a ^ 2 < 2 ^ k ∧ 2 ^ k < a * n := by
      intro k hk
      simp only [S_mid, S_all, Finset.mem_filter] at hk
      exact ⟨hk.1.2, Nat.lt_of_not_ge hk.2⟩
    have hq : (S_mid.card : ℝ) ≤ Real.logb 2 ((n : ℝ) / (a : ℝ)) :=
      mid_range_card_le_logb ha hn S_mid hSmid_spec
    calc ∑ k ∈ S_mid, ∑ I ∈ IntNodes.filter (fun I => exp I = k), ((a * coreCard I : ℕ) : ℝ)
        ≤ ∑ _k ∈ S_mid, (2 * (T' : ℝ)) := hstep1
      _ = (S_mid.card : ℝ) * (2 * (T' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.logb 2 ((n : ℝ) / (a : ℝ)) * (2 * (T' : ℝ)) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 2 * (T' : ℝ) * Real.logb 2 ((n : ℝ) / (a : ℝ)) := by ring
  constructor
  · rw [hsplit]
    dsimp only [H]
    linarith
  · have hH_pos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one (H_ge_one ha hn)
    have hT'_lt : (T' : ℝ) < 2 * (T : ℝ) := by exact_mod_cast extendedLen_lt_two_mul hT
    nlinarith

/-- Lemma 7 (Total size of the cores, explicit constants) (Section 3): letting
`H = 1 + log₂(n/α)` and `T' = extendedLen T`,
`∑_{I non-leaf} α |C_I| ≤ 2 T' H < 4 T H`. -/
theorem total_core_size_explicit :
    ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
      IsBoundedArboricityStream G α →
      let H : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ))
      ((∑ I ∈ (hierarchy G α).nonLeafNodes, α * I.core.card : ℕ) : ℝ) ≤
          2 * (extendedLen T : ℝ) * H ∧
        2 * (extendedLen T : ℝ) * H < 4 * (T : ℝ) * H := by
  have h_lem_4 := single_interval_properties
  intro V _ T G a hstream
  let K : ℕ := Nat.clog 2 T
  let exp : (hierarchy G a).Node → ℕ := fun m => K - m.path.length
  letI : DecidableEq (hierarchy G a).Node := fun m₁ m₂ =>
    decidable_of_iff (m₁.path = m₂.path)
      ⟨fun h => by cases m₁; cases m₂; cases h; rfl, congrArg Hierarchy.Node.path⟩
  have hprops : ∀ m : (hierarchy G a).Node,
      m.path.length ≤ K ∧
      m.interval.length = 2 ^ exp m ∧
      (m.IsNonLeaf → 4 * a < m.core.card) := by
    intro m
    exact buildHierarchy_subtree_props G a (Nat.clog 2 T) (Interval.full T)
      (by simp [Interval.length, Interval.full, extendedLen]) Finset.univ m.path m.mem
  have hlevel : ∀ k ≤ K,
      ((hierarchy G a).nonLeafNodes.filter (fun m => exp m = k)).card * 2 ^ k ≤ 2 ^ K := by
    intro k hk
    have hsub : (hierarchy G a).nonLeafNodes.filter (fun m => exp m = k) ⊆
        (hierarchy G a).nonLeafNodes.filter (fun m => m.path.length = K - k) := by
      intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      have hlen_le : m.path.length ≤ K := (hprops m).1
      exact ⟨hm.1, by dsimp only [exp] at hm; omega⟩
    have hcard : ((hierarchy G a).nonLeafNodes.filter (fun m => exp m = k)).card ≤ 2 ^ (K - k) :=
      (Finset.card_le_card hsub).trans
        (card_filter_path_length_le (hierarchy G a) (hierarchy G a).nonLeafNodes (K - k))
    calc ((hierarchy G a).nonLeafNodes.filter (fun m => exp m = k)).card * 2 ^ k
        ≤ 2 ^ (K - k) * 2 ^ k := Nat.mul_le_mul_right _ hcard
      _ = 2 ^ (K - k + k) := (pow_add 2 (K - k) k).symm
      _ = 2 ^ K := by rw [Nat.sub_add_cancel hk]
  have habs := abstract_lem_7 (hierarchy G a).nonLeafNodes exp (fun m => m.core.card)
    hstream.ha_pos hstream.ha_le hstream.hT
    (fun m _ => Nat.sub_le K m.path.length)
    (fun m hm => (hprops m).2.2 (Finset.mem_filter.mp hm).2)
    (fun m _ => Finset.card_le_univ m.core)
    (fun m _ => by
      by_cases hne : m.core = ∅
      · simp [hne]
      · have h4 := ((h_lem_4 V T G a hstream m).1 hne).le
        rwa [(hprops m).2.1] at h4)
    hlevel
  simpa only [Nat.cast_sum, extendedLen] using habs

/-- Lemma 7 (Total size of the cores, asymptotic form as stated in Section 3):
`∑_{I non-leaf} α |C_I| = O(T H)`, with universal constant independent of `V, T, G, α`. -/
theorem total_core_size :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (T : ℕ) (G : Fin (T + 1) → SimpleGraph V) (α : ℕ),
        IsBoundedArboricityStream G α →
        let H : ℝ := 1 + Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ))
        ((∑ I ∈ (hierarchy G α).nonLeafNodes, α * I.core.card : ℕ) : ℝ) ≤ C * (T : ℝ) * H := by
  have h_lem_7 := total_core_size_explicit
  refine ⟨4, by norm_num, ?_⟩
  intro V _ T G α hstream
  have h := h_lem_7 V T G α hstream
  exact le_of_lt (lt_of_le_of_lt h.1 h.2)

end DynamicOrientation
