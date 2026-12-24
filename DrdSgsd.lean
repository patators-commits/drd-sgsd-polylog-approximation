module

public import DrdSgsd.Defs
public import DrdSgsd.Core

@[expose] public section

namespace DrdSgsd

open scoped BigOperators Classical

private def toCoreTree {E R J : Type} : DecisionTree E R J → Core.DecisionTree E R J
  | .leaf j => .leaf j
  | .node e k => .node e (fun r => toCoreTree (k r))

private def ofCoreTree {E R J : Type} : Core.DecisionTree E R J → DecisionTree E R J
  | .leaf j => .leaf j
  | .node e k => .node e (fun r => ofCoreTree (k r))

private lemma toCore_ofCore {E R J : Type} (t : DecisionTree E R J) :
    ofCoreTree (toCoreTree t) = t := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      simp only [toCoreTree, ofCoreTree]
      congr
      funext r
      exact ih r

private lemma ofCore_toCore {E R J : Type} (t : Core.DecisionTree E R J) :
    toCoreTree (ofCoreTree t) = t := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      simp only [toCoreTree, ofCoreTree]
      congr
      funext r
      exact ih r

private def mkWeightedModel {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h) : Core.Model H E R J where
  eval := eval
  region := region
  price := price
  weight := weight
  price_nonneg := hprice
  weight_nonneg := hweight

private def mkModel {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e) : Core.Model H E R J :=
  mkWeightedModel eval region price (fun _ => 0) hprice (fun _ => le_rfl)

private lemma pay_eq_core {E : Type} (c : E → ℚ) (L : List E) :
    pay c L = Core.pay c L := by
  induction L with
  | nil => rfl
  | cons e es ih => simp [pay, Core.pay, ih]

private lemma harmonic_eq_core (n : ℕ) : harmonic n = Core.harmonic n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [harmonic, Core.harmonic, ih]

private lemma toCore_answer {H E R J : Type} (M : Core.Model H E R J)
    (t : DecisionTree E R J) (h : H) :
    M.answer (toCoreTree t) h = treeAnswer M.eval t h := by
  induction t with
  | leaf j => rfl
  | node e k ih => exact ih (M.eval e h)

private lemma ofCore_answer {H E R J : Type} (M : Core.Model H E R J)
    (t : Core.DecisionTree E R J) (h : H) :
    treeAnswer M.eval (ofCoreTree t) h = M.answer t h := by
  induction t with
  | leaf j => rfl
  | node e k ih => exact ih (M.eval e h)

private lemma toCore_path {H E R J : Type} (M : Core.Model H E R J)
    (t : DecisionTree E R J) (h : H) :
    M.path (toCoreTree t) h = treePath M.eval M.price t h := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      show M.price e + M.path (toCoreTree (k (M.eval e h))) h =
        M.price e + treePath M.eval M.price (k (M.eval e h)) h
      rw [ih (M.eval e h)]

private lemma ofCore_path {H E R J : Type} (M : Core.Model H E R J)
    (t : Core.DecisionTree E R J) (h : H) :
    treePath M.eval M.price (ofCoreTree t) h = M.path t h := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      show M.price e + treePath M.eval M.price (ofCoreTree (k (M.eval e h))) h =
        M.price e + M.path (k (M.eval e h)) h
      rw [ih (M.eval e h)]

private lemma core_hit_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (s : Finset H) (e : E) : M.hit b s e = hit M.eval b s e := by
  ext x; simp [Core.Model.hit, hit]

private lemma core_keep_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (s : Finset H) (e : E) : M.keep b s e = keep M.eval b s e := by
  ext x; simp [Core.Model.keep, keep]

private lemma core_side_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (s : Finset H) (e : E) (r : R) : M.side s e r = side M.eval s e r := by
  ext x; simp [Core.Model.side, side]

private lemma core_survivors_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (U : Finset H) (L : List E) : M.survivors b U L = survivors M.eval b U L := by
  ext x; simp [Core.Model.survivors, Core.Model.Follows, survivors]

private lemma core_obstacles_eq {H E R J : Type} (M : Core.Model H E R J)
    (U : Finset H) (j : J) : M.obstacles U j = obstacles M.region U j := by
  ext x; simp [Core.Model.obstacles, obstacles]

private lemma greedy_to_core {H E R J : Type} [DecidableEq R]
    (M : Core.Model H E R J) {b : E → R} {B : ℚ} {s : Finset H} {G : List E}
    (hg : GreedyCover M.eval M.price b B s G) :
    M.Greedy b B s G := by
  induction hg with
  | done => exact .done
  | step s e L rate ha hp hr hex hb _ ih =>
      have hp' : 0 < (M.hit b s e).card := by rwa [core_hit_eq]
      have hex' : rate * ((M.hit b s e).card : ℚ) = M.price e := by rwa [core_hit_eq]
      have hb' : ∀ f, M.price f ≤ B → rate * ((M.hit b s f).card : ℚ) ≤ M.price f := by
        intro f hf; rw [core_hit_eq]; exact hb f hf
      have ih' : M.Greedy b B (M.keep b s e) L := by rwa [core_keep_eq]
      exact .step s e L rate ha hp' hr hex' hb' ih'

private lemma greedy_of_core {H E R J : Type} [DecidableEq R]
    (M : Core.Model H E R J) {b : E → R} {B : ℚ} {s : Finset H} {G : List E}
    (hg : M.Greedy b B s G) :
    GreedyCover M.eval M.price b B s G := by
  induction hg with
  | done => exact .done
  | step s e L rate ha hp hr hex hb _ ih =>
      have hp' : 0 < (hit M.eval b s e).card := by rwa [← core_hit_eq M]
      have hex' : rate * ((hit M.eval b s e).card : ℚ) = M.price e := by rwa [← core_hit_eq M]
      have hb' : ∀ f, M.price f ≤ B → rate * ((hit M.eval b s f).card : ℚ) ≤ M.price f := by
        intro f hf; rw [← core_hit_eq M]; exact hb f hf
      have ih' : GreedyCover M.eval M.price b B (keep M.eval b s e) L := by rwa [← core_keep_eq M]
      exact .step s e L rate ha hp' hr hex' hb' ih'

theorem chvatal_greedy_harmonic_and_obstacle_certificate
    {H E R J : Type} [Fintype E] [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (b : E → R) (B : ℚ) :
    (∀ s : Finset H,
      (∃ P : List E, Affordable price B P ∧ Covered eval b s P) →
      ∃ G : List E, GreedyCover eval price b B s G) ∧
    (∀ (s : Finset H) (G : List E),
      GreedyCover eval price b B s G →
      Covered eval b s G ∧
      ∀ (P : List E), Affordable price B P → Covered eval b s P →
        ∀ m : ℕ, s.card ≤ m → pay price G ≤ harmonic m * pay price P) ∧
    (∀ (U : Finset H) (m : ℕ), U.card ≤ m →
      (∀ j : J, (∃ P : List E, Affordable price B P ∧ Covered eval b (obstacles region U j) P) →
        ∃ G : List E, GreedyCover eval price b B (obstacles region U j) G ∧
          harmonic m * B < pay price G) →
      NoCheapCover eval region price b U B) := by
  let M := mkModel eval region price hprice
  have hMeval : M.eval = eval := rfl
  have hMprice : M.price = price := rfl
  have hMreg : M.region = region := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨P, ha, hc⟩
    obtain ⟨G, hG⟩ := M.greedy_exists (b := b) (P := P) ha s hc
    exact ⟨G, greedy_of_core M hG⟩
  · intro s G hG
    have hGc : M.Greedy b B s G := greedy_to_core M hG
    refine ⟨M.greedy_covers hGc, ?_⟩
    intro P ha hc m hm
    rw [pay_eq_core, pay_eq_core, harmonic_eq_core]
    exact M.greedy_harmonic hGc P ha hc m hm
  · intro U m hm hblk
    have hMblk : M.Blocked b U B m := by
      intro j hex
      rw [core_obstacles_eq, hMreg] at hex
      obtain ⟨G, hG, hgt⟩ := hblk j hex
      have hG' : GreedyCover M.eval M.price b B (M.obstacles U j) G := by
        rwa [core_obstacles_eq, hMreg]
      refine ⟨G, greedy_to_core M hG', ?_⟩
      rwa [← harmonic_eq_core, ← pay_eq_core]
    have hnc := M.blocked_no_cover hm hMblk
    intro L hL j
    rw [pay_eq_core] at hL
    have h1 := hnc L hL j
    rwa [core_survivors_eq, hMeval, hMreg] at h1

/-! ### Helper lemmas for `SGSD` minimax and expected-cost policies -/

private lemma stem_cert_local {H E R J : Type} [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e)
    (b : E → R) (t : DecisionTree E R J) (U : Finset H) (B : ℚ)
    (hB : 0 ≤ B) (ht : ValidTree eval region t U)
    (hn : NoCheapCover eval region price b U B) :
    ∃ h ∈ U, (∀ e ∈ (mkModel eval region price hprice).stem b (toCoreTree t) B,
      eval e h = b e) ∧ B < treePath eval price t h := by
  let M := mkModel eval region price hprice
  have hMeval : M.eval = eval := rfl
  have hMprice : M.price = price := rfl
  have hMreg : M.region = region := rfl
  have hvalid : M.Valid (toCoreTree t) U := by
    intro h hh
    rw [toCore_answer M]
    exact ht h hh
  have hnc : M.NoCheapCover b U B := by
    intro L hL j
    rw [← pay_eq_core] at hL
    rw [core_survivors_eq, hMeval, hMreg]
    exact hn L hL j
  have hres := M.stem_certificate b (toCoreTree t) U B hB hvalid hnc
  obtain ⟨h, hh⟩ := hres.1
  have hh' : h ∈ survivors eval b U (M.stem b (toCoreTree t) B) := by
    rwa [core_survivors_eq, hMeval] at hh
  obtain ⟨hhU, hfol⟩ := Finset.mem_filter.mp hh'
  have hp := toCore_path M t h
  rw [hMeval, hMprice] at hp
  exact ⟨h, hhU, hfol, hp ▸ hres.2.2 h hh⟩

private def maxListPrice {E : Type} (price : E → ℚ) : List E → ℚ
  | [] => 0
  | e :: es => max (price e) (maxListPrice price es)

private lemma maxListPrice_mem_budgets {E : Type} [Fintype E] (price : E → ℚ) (L : List E) :
    maxListPrice price L ∈ insert (0 : ℚ) (Finset.univ.image price) := by
  induction L with
  | nil => simp [maxListPrice]
  | cons e es ih =>
      simp only [maxListPrice]
      rcases max_choice (price e) (maxListPrice price es) with h | h
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem price (Finset.mem_univ e))
      · rw [h]
        exact ih

private lemma maxListPrice_affordable {E : Type} (price : E → ℚ) (L : List E) :
    Affordable price (maxListPrice price L) L := by
  induction L with
  | nil => intro e he; cases he
  | cons e es ih =>
      intro f hf
      simp only [maxListPrice]
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih f hmem) (le_max_right _ _)

private lemma treePath_nonneg {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (t : DecisionTree E R J) (h : H) :
    0 ≤ treePath eval price t h := by
  induction t with
  | leaf _ => exact le_rfl
  | node e _ ih =>
      show 0 ≤ price e + treePath eval price _ h
      exact add_nonneg (hprice e) (ih (eval e h))

private lemma treeExpectedCost_nonneg {H E R J : Type} (eval : E → H → R)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (t : DecisionTree E R J) (U : Finset H) :
    0 ≤ treeExpectedCost eval price weight t U :=
  Finset.sum_nonneg (fun h _ => mul_nonneg (hweight h) (treePath_nonneg eval price hprice t h))

private lemma pay_nonneg_local {E : Type} (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (L : List E) : 0 ≤ pay price L := by
  rw [pay_eq_core]
  exact Core.pay_nonneg price hprice L

private lemma harmonic_nonneg_local (n : ℕ) : 0 ≤ harmonic n := by
  rw [harmonic_eq_core]
  exact Core.harmonic_nonneg n

private lemma harmonic_pos_local {n : ℕ} (hn : 0 < n) : 0 < harmonic n := by
  rw [harmonic_eq_core]
  exact Core.harmonic_pos hn

private lemma harmonic_mono_local {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  rw [harmonic_eq_core, harmonic_eq_core]
  exact Core.harmonic_mono h

private lemma mem_survivors_iff_local {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (b : E → R) (s : Finset H) (L : List E) (h : H) :
    h ∈ survivors eval b s L ↔ h ∈ s ∧ ∀ e ∈ L, eval e h = b e := by
  unfold survivors
  exact @Finset.mem_filter H _ _ s h

private lemma treeAnswer_leaf_eq {H E R J : Type} (eval : E → H → R) (j : J) (h : H) :
    treeAnswer eval (.leaf j : DecisionTree E R J) h = j := rfl

private lemma treeAnswer_node_eq {H E R J : Type} (eval : E → H → R)
    (e : E) (k : R → DecisionTree E R J) (h : H) :
    treeAnswer eval (.node e k) h = treeAnswer eval (k (eval e h)) h := rfl

private lemma treePath_leaf_eq {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (j : J) (h : H) :
    treePath eval price (.leaf j : DecisionTree E R J) h = 0 := rfl

private lemma treePath_node_eq {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (e : E) (k : R → DecisionTree E R J) (h : H) :
    treePath eval price (.node e k) h = price e + treePath eval price (k (eval e h)) h := rfl

private lemma side_half_of_majority {H E R : Type} [DecidableEq R]
    (eval : E → H → R) {W : Finset H} {b : E → R}
    (hmaj : MajorityOutcome eval W b) (e : E) (r : R) (hr : r ≠ b e) :
    (side eval W e r).card ≤ W.card / 2 := by
  let M : Core.Model H E R Unit :=
    mkModel eval (fun _ _ => True) (fun _ => 0) (fun _ => le_rfl)
  have hM : M.Majority W b := by
    intro e' r'
    rw [core_side_eq M, core_keep_eq M]
    exact hmaj e' r'
  change (side M.eval W e r).card ≤ W.card / 2
  rw [← core_side_eq M W e r]
  exact M.side_half hM e r hr

private lemma exists_majority_map {H E R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (eval : E → H → R) (W : Finset H) :
    ∃ b : E → R, MajorityOutcome eval W b := by
  have hex : ∀ e : E, ∃ r₀ : R, ∀ r : R,
      (side eval W e r).card ≤ (side eval W e r₀).card := by
    intro e
    obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset R) (fun r => (side eval W e r).card) Finset.univ_nonempty
    exact ⟨r₀, fun r => hmax r (Finset.mem_univ r)⟩
  exact ⟨fun e => Classical.choose (hex e), fun e r => Classical.choose_spec (hex e) r⟩

private lemma card_ge_two_of_uncovered_feasible {H E R J : Type} [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (W : Finset H)
    (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t W) :
    2 ≤ W.card := by
  by_contra hlt
  have hle1 : W.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hem : W = ∅ := Finset.card_eq_zero.mp h0
    subst hem
    exact huncov ⟨Classical.arbitrary J, fun _ hh => False.elim (Finset.notMem_empty _ hh)⟩
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    obtain ⟨t₀, ht₀⟩ := hfeas
    refine huncov ⟨treeAnswer eval t₀ x₀, fun h hh => ?_⟩
    rw [hx₀] at hh
    have heq : h = x₀ := Finset.mem_singleton.mp hh
    rw [heq]
    apply ht₀ x₀
    rw [hx₀]
    exact Finset.mem_singleton_self x₀

private lemma cand_from_valid_tree {H E R J : Type} [Fintype E] [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (W : Finset H) (b : E → R)
    (t_opt : DecisionTree E R J) (B : ℚ)
    (hB : 0 ≤ B) (ht_opt : ValidTree eval region t_opt W)
    (hB_bound : ∀ h ∈ W, treePath eval price t_opt h ≤ B) :
    ∃ B_c ∈ insert (0 : ℚ) (Finset.univ.image price), ∃ j : J, ∃ P : List E,
      pay price P ≤ B ∧ Affordable price B_c P ∧
      Covered eval b (obstacles region W j) P := by
  have hnot_nc : ¬ NoCheapCover eval region price b W B := by
    intro hnc
    obtain ⟨h, hhW, _, hgt⟩ := stem_cert_local eval region price hprice b t_opt W B hB ht_opt hnc
    exact not_lt_of_ge (hB_bound h hhW) hgt
  have hnot_nc' : ∃ L : List E, pay price L ≤ B ∧
      ∃ j : J, ∀ h ∈ survivors eval b W L, region j h := by
    by_contra hall
    apply hnot_nc
    intro L hL j hallj
    exact hall ⟨L, hL, j, hallj⟩
  obtain ⟨P, hP_pay, j, hj_surv⟩ := hnot_nc'
  have hcov : Covered eval b (obstacles region W j) P := by
    intro h hh
    obtain ⟨hhW, hnot_reg⟩ := Finset.mem_filter.mp hh
    by_contra hnone
    have hallP : ∀ e ∈ P, eval e h = b e := by
      intro e heP
      by_contra hne
      exact hnone ⟨e, heP, hne⟩
    have hmemS : h ∈ survivors eval b W P :=
      (mem_survivors_iff_local eval b W P h).mpr ⟨hhW, hallP⟩
    exact hnot_reg (hj_surv h hmemS)
  exact ⟨maxListPrice price P, maxListPrice_mem_budgets price P, j, P, hP_pay,
    maxListPrice_affordable price P, hcov⟩

/-! ### Theorem 2: Operational Minimax `SGSD` Policy Existence & Universal Guarantee -/

theorem sgsd_minimax_policy_polylog_approximation
    {H E R J : Type} [Fintype E] [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype J] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (U : Finset H)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t U) :
    (∃ t_alg : DecisionTree E R J, SgsdMinimaxTree eval region price U t_alg) ∧
    ∀ t_alg : DecisionTree E R J,
      SgsdMinimaxTree eval region price U t_alg →
      ValidTree eval region t_alg U ∧
      ∀ (t_opt : DecisionTree E R J) (B : ℚ),
        0 ≤ B →
        ValidTree eval region t_opt U →
        (∀ h ∈ U, treePath eval price t_opt h ≤ B) →
        ∀ h ∈ U,
          treePath eval price t_alg h ≤
            (Nat.log 2 U.card : ℚ) * harmonic U.card * B := by
  classical
  have hgreedy_all := chvatal_greedy_harmonic_and_obstacle_certificate eval region price hprice
  refine ⟨?_, ?_⟩
  · -- Part 1: Existence of an operational SgsdMinimaxTree execution on every feasible instance
    suffices hex : ∀ n : ℕ, ∀ W : Finset H, W.card = n →
        (∃ t : DecisionTree E R J, ValidTree eval region t W) →
        ∃ t_alg : DecisionTree E R J, SgsdMinimaxTree eval region price W t_alg by
      exact hex U.card U rfl hfeas
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro W hWcard hWfeas
        by_cases hcov : ∃ j : J, ∀ h ∈ W, region j h
        · obtain ⟨j₀, hj₀⟩ := hcov
          exact ⟨.leaf j₀, .covered W j₀ hj₀⟩
        · have hW2 : 2 ≤ W.card :=
            card_ge_two_of_uncovered_feasible eval region W hcov hWfeas
          obtain ⟨b, hmaj⟩ := exists_majority_map eval W
          let budgets : Finset ℚ := insert (0 : ℚ) (Finset.univ.image price)
          let Feas (B_c : ℚ) (j : J) : Prop :=
            ∃ P : List E, Affordable price B_c P ∧ Covered eval b (obstacles region W j) P
          let candG : ℚ → J → List E := fun B_c j =>
            if hf : Feas B_c j then
              Classical.choose ((hgreedy_all b B_c).1 (obstacles region W j) hf)
            else []
          have hcandG_spec : ∀ B_c j, (hf : Feas B_c j) →
              GreedyCover eval price b B_c (obstacles region W j) (candG B_c j) := by
            intro B_c j hf
            dsimp [candG]
            rw [dite_eq_left hf]
            exact Classical.choose_spec ((hgreedy_all b B_c).1 (obstacles region W j) hf)
          let Cands : Finset (ℚ × J) :=
            (budgets ×ˢ (Finset.univ : Finset J)).filter (fun p => Feas p.1 p.2)
          obtain ⟨t₀, ht₀⟩ := hWfeas
          let B₀ : ℚ := ∑ h ∈ W, treePath eval price t₀ h
          have hB₀_nn : 0 ≤ B₀ :=
            Finset.sum_nonneg (fun h _ => treePath_nonneg eval price hprice t₀ h)
          have hB₀_bd : ∀ h ∈ W, treePath eval price t₀ h ≤ B₀ :=
            fun h hh => Finset.single_le_sum (fun x _ => treePath_nonneg eval price hprice t₀ x) hh
          obtain ⟨Bp, hBp_mem, j₀, P₀, _, hP₀_aff, hP₀_cov⟩ :=
            cand_from_valid_tree eval region price hprice W b t₀ B₀ hB₀_nn ht₀ hB₀_bd
          have hCands_ne : Cands.Nonempty :=
            ⟨(Bp, j₀), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hBp_mem, Finset.mem_univ j₀⟩, ⟨P₀, hP₀_aff, hP₀_cov⟩⟩⟩
          obtain ⟨p_best, hp_mem, hp_min⟩ :=
            Finset.exists_min_image Cands (fun p => pay price (candG p.1 p.2)) hCands_ne
          obtain ⟨hp_prod, hp_feas⟩ := Finset.mem_filter.mp hp_mem
          have hp_B_mem : p_best.1 ∈ budgets := (Finset.mem_product.mp hp_prod).1
          have hsub_ex : ∀ (e : E) (r : R), r ≠ b e →
              ∃ t_sub : DecisionTree E R J,
                SgsdMinimaxTree eval region price (side eval W e r) t_sub := by
            intro e r hr
            have hhalf := side_half_of_majority eval hmaj e r hr
            have hlt : (side eval W e r).card < n := by omega
            have hsub_feas : ∃ t, ValidTree eval region t (side eval W e r) :=
              ⟨t₀, fun h hh => ht₀ h (Finset.mem_filter.mp hh).1⟩
            exact ih (side eval W e r).card hlt (side eval W e r) rfl hsub_feas
          let sub : ∀ (e : E) (r : R), r ≠ b e → DecisionTree E R J :=
            fun e r hr => Classical.choose (hsub_ex e r hr)
          refine ⟨stitchTree b p_best.2 sub (candG p_best.1 p_best.2),
            .phase W b p_best.1 p_best.2 (candG p_best.1 p_best.2) candG sub
              hcov hmaj hp_B_mem (hcandG_spec p_best.1 p_best.2 hp_feas) ?_ ?_⟩
          · intro B_c hBc j hj_feas
            have hmem_c : (B_c, j) ∈ Cands :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBc, Finset.mem_univ j⟩, hj_feas⟩
            exact ⟨hcandG_spec B_c j hj_feas, hp_min (B_c, j) hmem_c⟩
          · intro e r hr
            exact Classical.choose_spec (hsub_ex e r hr)
  · -- Part 2: Universal guarantee for EVERY SgsdMinimaxTree execution
    clear hfeas
    intro t_alg h_alg
    induction h_alg with
    | covered W j hcov =>
        refine ⟨hcov, ?_⟩
        intro _ B hB _ _ _ _
        have h1 : (0 : ℚ) ≤ (Nat.log 2 W.card : ℚ) := by positivity
        have h2 : 0 ≤ harmonic W.card := harmonic_nonneg_local W.card
        change (0 : ℚ) ≤ (Nat.log 2 W.card : ℚ) * harmonic W.card * B
        exact mul_nonneg (mul_nonneg h1 h2) hB
    | phase W b B_best j_best G_best candG sub huncov hmaj hB_mem hG_best hcand _ ih =>
        have hG_cov : Covered eval b (obstacles region W j_best) G_best :=
          ((hgreedy_all b B_best).2.1 _ G_best hG_best).1
        have hstitch_valid : ∀ (L : List E) (V : Finset H),
            V ⊆ W →
            (∀ x ∈ V, (∀ f ∈ L, eval f x = b f) → region j_best x) →
            ValidTree eval region (stitchTree b j_best sub L) V := by
          intro L
          induction L with
          | nil =>
              intro V _ hcovV h hh
              rw [stitchTree, treeAnswer_leaf_eq]
              exact hcovV h hh (fun _ hf => False.elim (List.not_mem_nil hf))
          | cons e es ihL =>
              intro V hVW hcovV h hh
              rw [stitchTree, treeAnswer_node_eq]
              by_cases hr : eval e h = b e
              · rw [dite_eq_left hr]
                apply ihL (keep eval b V e)
                  (Finset.Subset.trans (Finset.filter_subset _ _) hVW)
                · intro x hx hall
                  obtain ⟨hxV, hxe⟩ := Finset.mem_filter.mp hx
                  apply hcovV x hxV
                  intro f hf
                  rcases List.mem_cons.mp hf with rfl | hfes
                  · exact hxe
                  · exact hall f hfes
                · exact Finset.mem_filter.mpr ⟨hh, hr⟩
              · rw [dite_eq_right hr]
                exact (ih e (eval e h) hr).1 h (Finset.mem_filter.mpr ⟨hVW hh, rfl⟩)
        refine ⟨hstitch_valid G_best W (Finset.Subset.refl W) (fun x hxW hall => by
          by_contra hnot
          obtain ⟨f, hfG, hne⟩ := hG_cov x (Finset.mem_filter.mpr ⟨hxW, hnot⟩)
          exact hne (hall f hfG)), ?_⟩
        intro t_opt B hB ht_opt hB_bound
        have hW2 : 2 ≤ W.card :=
          card_ge_two_of_uncovered_feasible eval region W huncov ⟨t_opt, ht_opt⟩
        have hlog_pos : 1 ≤ Nat.log 2 W.card :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hW2)
        have hstitch_cost : ∀ (L : List E),
            ∀ h ∈ W,
              treePath eval price (stitchTree b j_best sub L) h ≤
                pay price L + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := by
          intro L
          induction L with
          | nil =>
              intro h _
              rw [stitchTree, treePath_leaf_eq, show pay price ([] : List E) = 0 from rfl]
              have h1 : (0 : ℚ) ≤ ((Nat.log 2 W.card - 1 : ℕ) : ℚ) := by positivity
              have h2 : 0 ≤ harmonic W.card := harmonic_nonneg_local W.card
              linarith [mul_nonneg (mul_nonneg h1 h2) hB]
          | cons e es ihL =>
              intro h hhW
              rw [stitchTree, treePath_node_eq,
                show pay price (e :: es) = price e + pay price es from rfl]
              by_cases hr : eval e h = b e
              · rw [dite_eq_left hr]
                linarith [ihL h hhW]
              · rw [dite_eq_right hr]
                let S := side eval W e (eval e h)
                have hhS : h ∈ S := Finset.mem_filter.mpr ⟨hhW, rfl⟩
                have hS_val : ValidTree eval region t_opt S :=
                  fun x hx => ht_opt x (Finset.mem_filter.mp hx).1
                have hS_bd : ∀ x ∈ S, treePath eval price t_opt x ≤ B :=
                  fun x hx => hB_bound x (Finset.mem_filter.mp hx).1
                have hsub_path := (ih e (eval e h) hr).2 t_opt B hB hS_val hS_bd h hhS
                have hS_half : S.card ≤ W.card / 2 :=
                  side_half_of_majority eval hmaj e (eval e h) hr
                have hlog_le : Nat.log 2 S.card ≤ Nat.log 2 W.card - 1 := by
                  have hm1 : Nat.log 2 S.card ≤ Nat.log 2 (W.card / 2) :=
                    Nat.log_mono_right hS_half
                  have hm2 : Nat.log 2 W.card = Nat.log 2 (W.card / 2) + 1 :=
                    Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2
                  omega
                have hlog_q : (Nat.log 2 S.card : ℚ) ≤ ((Nat.log 2 W.card - 1 : ℕ) : ℚ) := by
                  exact_mod_cast hlog_le
                have hharm_le : harmonic S.card ≤ harmonic W.card :=
                  harmonic_mono_local (by omega)
                have hprod_le :
                    (Nat.log 2 S.card : ℚ) * harmonic S.card * B ≤
                      ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := by
                  apply mul_le_mul_of_nonneg_right _ hB
                  exact mul_le_mul hlog_q hharm_le (harmonic_nonneg_local S.card) (by positivity)
                have hpay_es : 0 ≤ pay price es := pay_nonneg_local price hprice es
                linarith [hsub_path, hprod_le, hpay_es]
        intro h hhW
        obtain ⟨Bp, hBp_mem, j_opt, P, hP_pay, hP_aff, hP_cov⟩ :=
          cand_from_valid_tree eval region price hprice W b t_opt B hB ht_opt hB_bound
        obtain ⟨hGp_greedy, hmin_le⟩ := hcand Bp hBp_mem j_opt ⟨P, hP_aff, hP_cov⟩
        have hobs_le : (obstacles region W j_opt).card ≤ W.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hGp_harm : pay price (candG Bp j_opt) ≤ harmonic W.card * pay price P :=
          ((hgreedy_all b Bp).2.1 _ (candG Bp j_opt) hGp_greedy).2 P hP_aff hP_cov W.card hobs_le
        have hG_best_bd : pay price G_best ≤ harmonic W.card * B := by
          have hmul : harmonic W.card * pay price P ≤ harmonic W.card * B :=
            mul_le_mul_of_nonneg_left hP_pay (harmonic_nonneg_local W.card)
          linarith [hmin_le, hGp_harm, hmul]
        have hsc := hstitch_cost G_best h hhW
        have hlog_id : (1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) = (Nat.log 2 W.card : ℚ) := by
          have hnat : 1 + (Nat.log 2 W.card - 1) = Nat.log 2 W.card := by omega
          exact_mod_cast hnat
        calc
          treePath eval price (stitchTree b j_best sub G_best) h ≤
              pay price G_best + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := hsc
          _ ≤ harmonic W.card * B +
                ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := by linarith
          _ = ((1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ)) * harmonic W.card * B := by ring
          _ = (Nat.log 2 W.card : ℚ) * harmonic W.card * B := by rw [hlog_id]

/-! ### Theorem 3: Operational Expected-Cost `SGSD` Policy Existence & Universal Approximation -/

private lemma sum_fiberwise_sides {H E R : Type} [Fintype R] [DecidableEq R]
    (eval : E → H → R) (V : Finset H) (e : E) (f : H → ℚ) :
    (∑ r : R, ∑ h ∈ side eval V e r, f h) = ∑ h ∈ V, f h := by
  simpa [side] using
    (Finset.sum_fiberwise_of_maps_to (s := V) (t := (Finset.univ : Finset R))
      (g := eval e) (fun _ _ => Finset.mem_univ _) f)

private lemma treeExpectedCost_zero_of_mass_zero {H E R J : Type}
    (eval : E → H → R) (price : E → ℚ) (weight : H → ℚ)
    (hweight : ∀ h, 0 ≤ weight h) (t : DecisionTree E R J) (V : Finset H)
    (hmass : mass weight V = 0) :
    treeExpectedCost eval price weight t V = 0 := by
  have hw0 : ∀ h ∈ V, weight h = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hweight h)).mp hmass
  unfold treeExpectedCost
  apply Finset.sum_eq_zero
  intro h hh
  rw [hw0 h hh, zero_mul]

private lemma treeExpectedCost_node_split {H E R J : Type} [Fintype R] [DecidableEq R]
    (eval : E → H → R) (price : E → ℚ) (weight : H → ℚ)
    (V : Finset H) (b : E → R) (e : E)
    (t_maj : DecisionTree E R J)
    (sub : ∀ r : R, r ≠ b e → DecisionTree E R J) :
    treeExpectedCost eval price weight
      (.node e (fun r => if hr : r = b e then t_maj else sub r hr)) V =
      price e * mass weight V +
      treeExpectedCost eval price weight t_maj (keep eval b V e) +
      ∑ r ∈ (Finset.univ : Finset R).erase (b e),
        treeExpectedCost eval price weight
          (if hr : r = b e then t_maj else sub r hr) (side eval V e r) := by
  have h1 : treeExpectedCost eval price weight
      (.node e (fun r => if hr : r = b e then t_maj else sub r hr)) V =
      price e * mass weight V +
      ∑ h ∈ V, weight h *
        treePath eval price
          (if hr : eval e h = b e then t_maj else sub (eval e h) hr) h := by
    unfold treeExpectedCost mass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [treePath_node_eq]
    ring
  rw [h1, ← sum_fiberwise_sides eval V e
    (fun h => weight h * treePath eval price
      (if hr : eval e h = b e then t_maj else sub (eval e h) hr) h)]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset R)
    (fun r => ∑ h ∈ side eval V e r, weight h *
      treePath eval price (if hr : r = b e then t_maj else sub r hr) h)
    (Finset.mem_univ (b e))
  have hcongr :
      (∑ r : R, ∑ h ∈ side eval V e r, weight h *
        treePath eval price
          (if hr : eval e h = b e then t_maj else sub (eval e h) hr) h) =
      (∑ r : R, ∑ h ∈ side eval V e r, weight h *
        treePath eval price (if hr : r = b e then t_maj else sub r hr) h) := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro h hh
    have heq : eval e h = r := (Finset.mem_filter.mp hh).2
    simp only [heq]
  rw [hcongr, ← hsplit]
  have hmaj_side : side eval V e (b e) = keep eval b V e := rfl
  simp only [↓reduceDIte, hmaj_side, treeExpectedCost, add_assoc]

private lemma treeExpectedCost_opt_split {H E R J : Type} [Fintype R] [DecidableEq R]
    (eval : E → H → R) (price : E → ℚ) (weight : H → ℚ)
    (V : Finset H) (b : E → R) (e : E) (t_opt : DecisionTree E R J) :
    treeExpectedCost eval price weight t_opt V =
      treeExpectedCost eval price weight t_opt (keep eval b V e) +
      ∑ r ∈ (Finset.univ : Finset R).erase (b e),
        treeExpectedCost eval price weight t_opt (side eval V e r) := by
  unfold treeExpectedCost
  rw [← sum_fiberwise_sides eval V e (fun h => weight h * treePath eval price t_opt h)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset R)
    (fun r => ∑ h ∈ side eval V e r, weight h * treePath eval price t_opt h)
    (Finset.mem_univ (b e))]
  rfl

private lemma noCheapCover_of_not_step1 {H E R J : Type} [Fintype E] [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e)
    (m : ℕ) (b : E → R) (U W₀ : Finset H) (z : ℚ)
    (hUW : U ⊆ W₀) (hWm : W₀.card ≤ m)
    (hno : ¬ Step1Available eval region price m b U z) :
    (mkWeightedModel eval region price (fun _ => 0) hprice (fun _ => le_rfl)).NoCheapCover b W₀ z := by
  have hU_le : U.card ≤ m := le_trans (Finset.card_le_card hUW) hWm
  have hgreedy := chvatal_greedy_harmonic_and_obstacle_certificate eval region price hprice b z
  have hncU : NoCheapCover eval region price b U z := by
    apply hgreedy.2.2 U m hU_le
    intro j hex
    obtain ⟨G, hG⟩ := hgreedy.1 (obstacles region U j) hex
    refine ⟨G, hG, ?_⟩
    by_contra hle
    exact hno ⟨j, G, hG, not_lt.mp hle⟩
  intro L hL j hallW
  rw [← pay_eq_core] at hL
  apply hncU L hL j
  intro h hhU
  obtain ⟨hh_mem, hfol⟩ := (mem_survivors_iff_local eval b U L h).mp hhU
  apply hallW h
  exact Finset.mem_filter.mpr ⟨hUW hh_mem, hfol⟩

private lemma noCheapCover_model_irrel {H E R J : Type} [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (w₁ w₂ : H → ℚ) (hp : ∀ e, 0 ≤ price e) (hw₁ : ∀ h, 0 ≤ w₁ h) (hw₂ : ∀ h, 0 ≤ w₂ h)
    (b : E → R) (W₀ : Finset H) (z : ℚ) :
    (mkWeightedModel eval region price w₁ hp hw₁).NoCheapCover b W₀ z ↔
    (mkWeightedModel eval region price w₂ hp hw₂).NoCheapCover b W₀ z := Iff.rfl

private lemma mass_keep_le {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (weight : H → ℚ) (hweight : ∀ h, 0 ≤ weight h)
    (b : E → R) (V : Finset H) (e : E) :
    mass weight (keep eval b V e) ≤ mass weight V :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ => hweight h)

private lemma mass_keep_add_hit {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (weight : H → ℚ) (b : E → R) (V : Finset H) (e : E) :
    mass weight (keep eval b V e) + mass weight (hit eval b V e) = mass weight V := by
  unfold mass keep hit
  exact Finset.sum_filter_add_sum_filter_not V (fun h => eval e h = b e) weight

/-- Universal soundness & approximation proof for EVERY execution of `SgsdExec`. -/
private lemma sgsd_exec_sound
    {H E R J : Type} [Fintype E] [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype J] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (m : ℕ) :
    ∀ (st : SgsdStage H E R J) (t_alg : DecisionTree E R J),
      SgsdExec eval region price weight m st t_alg →
      let M := mkWeightedModel eval region price weight hprice hweight
      let Cm : ℚ := (5 : ℚ) + harmonic m
      match st with
      | .tree W =>
          ValidTree eval region t_alg W ∧
          (W.card ≤ m →
            ∀ t_opt : DecisionTree E R J,
              ValidTree eval region t_opt W →
              3 * treeExpectedCost eval price weight t_alg W ≤
                16 * Cm * (Nat.log 2 W.card : ℚ) *
                  treeExpectedCost eval price weight t_opt W)
      | .phase W₀ a U =>
          ValidTree eval region t_alg U ∧
          (U ⊆ W₀ → W₀.card ≤ m → 0 ≤ a →
            ∀ t_opt : DecisionTree E R J,
              ValidTree eval region t_opt W₀ →
              ∃ S D : ℚ,
                Core.Profile.Epochs (M.profile (toCoreTree t_opt) W₀) a (mass weight U) S D ∧
                3 * treeExpectedCost eval price weight t_alg U ≤
                  3 * Cm * S +
                  16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                    treeExpectedCost eval price weight t_opt U)
      | .round W₀ B τ U =>
          ValidTree eval region t_alg U ∧
          (U ⊆ W₀ → W₀.card ≤ m → 0 < B → 0 ≤ τ → τ ≤ 5 * B →
            ∀ t_opt : DecisionTree E R J,
              ValidTree eval region t_opt W₀ →
              ∃ w q_rem S_rest D_rest : ℚ,
                0 ≤ w ∧ w ≤ mass weight U ∧ 0 ≤ q_rem ∧
                Core.Profile.Epochs (M.profile (toCoreTree t_opt) W₀) B w S_rest D_rest ∧
                (w = 0 ∨
                  (Core.DensityTrace B ((M.profile (toCoreTree t_opt) W₀).strictTail B)
                    (mass weight U) w q_rem ∧
                    (4 * B ≤ τ + q_rem ∨
                      w ≤ (M.profile (toCoreTree t_opt) W₀).strictTail B))) ∧
                3 * treeExpectedCost eval price weight t_alg U ≤
                  3 * (((5 * B - τ) + harmonic m * B) * mass weight U + Cm * S_rest) +
                  16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                    treeExpectedCost eval price weight t_opt U)
      | .stitch W₀ U b _j G V =>
          ValidTree eval region t_alg V ∧
          (U ⊆ W₀ → V ⊆ U → W₀.card ≤ m → 2 ≤ W₀.card →
            MajorityOutcome eval U b →
            ∀ t_opt : DecisionTree E R J,
              ValidTree eval region t_opt V →
              3 * treeExpectedCost eval price weight t_alg V ≤
                3 * (pay price G * mass weight V) +
                16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                  treeExpectedCost eval price weight t_opt V) := by
  intro st t_alg hexec
  let M := mkWeightedModel eval region price weight hprice hweight
  let Cm : ℚ := (5 : ℚ) + harmonic m
  have hCm_nn : 0 ≤ Cm := by
    dsimp [Cm]
    linarith [harmonic_nonneg_local m]
  induction hexec with
  | tree_covered W j hcov =>
      refine ⟨hcov, fun _ t_opt _ => ?_⟩
      have h0 : treeExpectedCost eval price weight (.leaf j) W = 0 := by
        unfold treeExpectedCost; simp [treePath_leaf_eq]
      rw [h0, mul_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
        (treeExpectedCost_nonneg eval price weight hprice hweight t_opt W)
  | tree_zero_price W e k _ hzero _ _ ih =>
      refine ⟨fun h hh => (ih (eval e h)).1 h (Finset.mem_filter.mpr ⟨hh, rfl⟩), ?_⟩
      intro hWm t_opt ht_opt
      have hcost_node :
          treeExpectedCost eval price weight (.node e k) W =
            ∑ r : R, treeExpectedCost eval price weight (k r) (side eval W e r) := by
        unfold treeExpectedCost
        rw [← sum_fiberwise_sides eval W e
          (fun h => weight h * treePath eval price (.node e k) h)]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro h hh
        have hr : eval e h = r := (Finset.mem_filter.mp hh).2
        rw [treePath_node_eq, hzero, zero_add, hr]
      have hcost_opt :
          treeExpectedCost eval price weight t_opt W =
            ∑ r : R, treeExpectedCost eval price weight t_opt (side eval W e r) := by
        unfold treeExpectedCost
        exact (sum_fiberwise_sides eval W e
          (fun h => weight h * treePath eval price t_opt h)).symm
      rw [hcost_node, Finset.mul_sum, hcost_opt, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have hsub_le : (side eval W e r).card ≤ W.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hlog_le : (Nat.log 2 (side eval W e r).card : ℚ) ≤ (Nat.log 2 W.card : ℚ) := by
        exact_mod_cast Nat.log_mono_right hsub_le
      have hval_r : ValidTree eval region t_opt (side eval W e r) :=
        fun h hh => ht_opt h (Finset.mem_filter.mp hh).1
      have hih := (ih r).2 (le_trans hsub_le hWm) t_opt hval_r
      have hopt_nn := treeExpectedCost_nonneg eval price weight hprice hweight
        t_opt (side eval W e r)
      have hmul :
          16 * Cm * (Nat.log 2 (side eval W e r).card : ℚ) *
              treeExpectedCost eval price weight t_opt (side eval W e r) ≤
            16 * Cm * (Nat.log 2 W.card : ℚ) *
              treeExpectedCost eval price weight t_opt (side eval W e r) := by
        apply mul_le_mul_of_nonneg_right _ hopt_nn
        exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num) hCm_nn)
      exact le_trans hih hmul
  | tree_zero_mass W e k _ hmass _ _ ih =>
      refine ⟨fun h hh => (ih (eval e h)).1 h (Finset.mem_filter.mpr ⟨hh, rfl⟩), ?_⟩
      intro _ t_opt _
      rw [treeExpectedCost_zero_of_mass_zero eval price weight hweight (.node e k) W hmass,
        mul_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
        (treeExpectedCost_nonneg eval price weight hprice hweight t_opt W)
  | tree_phase_start W t huncov _ _ hW_le _ ih_phase =>
      refine ⟨ih_phase.1, ?_⟩
      intro _ t_opt ht_opt
      have hW2 : 2 ≤ W.card :=
        card_ge_two_of_uncovered_feasible eval region W huncov ⟨t_opt, ht_opt⟩
      have hlog_pos : 1 ≤ Nat.log 2 W.card :=
        Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hW2)
      obtain ⟨S, D, hep, hbd⟩ :=
        ih_phase.2 (Finset.Subset.refl W) hW_le le_rfl t_opt ht_opt
      have hu_nn : 0 ≤ mass weight W :=
        Finset.sum_nonneg (fun h _ => hweight h)
      have hD_nn : 0 ≤ D :=
        ((M.profile (toCoreTree t_opt) W).epochs_nonneg hep le_rfl hu_nn).2
      have hbs : 3 * S + 3 * D ≤ 16 * (M.profile (toCoreTree t_opt) W).total :=
        (M.profile (toCoreTree t_opt) W).budget_sum hep hu_nn
      have htot : (M.profile (toCoreTree t_opt) W).total =
          treeExpectedCost eval price weight t_opt W := by
        unfold Core.Profile.total Core.Model.profile treeExpectedCost
        apply Finset.sum_congr rfl
        intro x _
        have hp := toCore_path M t_opt x
        dsimp [M, mkWeightedModel] at hp ⊢
        rw [hp]
      rw [htot] at hbs
      have h3S : 3 * S ≤ 16 * treeExpectedCost eval price weight t_opt W := by linarith
      have hCmS : 3 * Cm * S ≤ 16 * Cm * treeExpectedCost eval price weight t_opt W := by
        have hm := mul_le_mul_of_nonneg_left h3S hCm_nn
        linarith
      have hlog_id : (1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) = (Nat.log 2 W.card : ℚ) := by
        have hnat : 1 + (Nat.log 2 W.card - 1) = Nat.log 2 W.card := by omega
        exact_mod_cast hnat
      calc
        3 * treeExpectedCost eval price weight t W ≤
            3 * Cm * S +
              16 * Cm * ((Nat.log 2 W.card - 1 : ℕ) : ℚ) *
                treeExpectedCost eval price weight t_opt W := hbd
        _ ≤ 16 * Cm * treeExpectedCost eval price weight t_opt W +
              16 * Cm * ((Nat.log 2 W.card - 1 : ℕ) : ℚ) *
                treeExpectedCost eval price weight t_opt W := by linarith
        _ = 16 * Cm * ((1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ)) *
              treeExpectedCost eval price weight t_opt W := by ring
        _ = 16 * Cm * (Nat.log 2 W.card : ℚ) *
              treeExpectedCost eval price weight t_opt W := by rw [hlog_id]
  | phase_done_covered W₀ U a j hcov =>
      refine ⟨hcov, fun _ _ _ t_opt _ => ⟨0, 0, .stop a (mass weight U), ?_⟩⟩
      have h0 : treeExpectedCost eval price weight (.leaf j) U = 0 := by
        unfold treeExpectedCost; simp [treePath_leaf_eq]
      rw [h0, mul_zero, mul_zero, zero_add]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
        (treeExpectedCost_nonneg eval price weight hprice hweight t_opt U)
  | phase_done_exit W₀ U a t huncov hexit _ ih_next =>
      refine ⟨ih_next.1, fun hUW hWm _ t_opt ht_opt => ⟨0, 0, .stop a (mass weight U), ?_⟩⟩
      rw [mul_zero, zero_add]
      have htU : ValidTree eval region t_opt U := fun h hh => ht_opt h (hUW hh)
      rcases hexit with hhalf | hmass0
      · have hU2 : 2 ≤ U.card :=
          card_ge_two_of_uncovered_feasible eval region U huncov ⟨t_opt, htU⟩
        have hW2 : 2 ≤ W₀.card := by omega
        have hlog_le : Nat.log 2 U.card ≤ Nat.log 2 W₀.card - 1 := by
          have hm1 : Nat.log 2 U.card ≤ Nat.log 2 (W₀.card / 2) := Nat.log_mono_right hhalf
          have hm2 : Nat.log 2 W₀.card = Nat.log 2 (W₀.card / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2
          omega
        have hlog_q : (Nat.log 2 U.card : ℚ) ≤ ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) := by
          exact_mod_cast hlog_le
        have hih := ih_next.2 (le_trans (Finset.card_le_card hUW) hWm) t_opt htU
        have hopt_nn := treeExpectedCost_nonneg eval price weight hprice hweight t_opt U
        have hmul :
            16 * Cm * (Nat.log 2 U.card : ℚ) * treeExpectedCost eval price weight t_opt U ≤
              16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                treeExpectedCost eval price weight t_opt U := by
          apply mul_le_mul_of_nonneg_right _ hopt_nn
          exact mul_le_mul_of_nonneg_left hlog_q (mul_nonneg (by norm_num) hCm_nn)
        exact le_trans hih hmul
      · rw [treeExpectedCost_zero_of_mass_zero eval price weight hweight t U hmass0, mul_zero]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
          (treeExpectedCost_nonneg eval price weight hprice hweight t_opt U)
  | phase_next_budget W₀ U a B b t _ _ _ _ ha hB_pos hdoub _ hpark _ ih_round =>
      refine ⟨ih_round.1, fun hUW hWm _ t_opt ht_opt => ?_⟩
      obtain ⟨w, q_rem, S_rest, D_rest, hw_nn, hw_le, _, hep_rest, hprog_src, hcost_bd⟩ :=
        ih_round.2 hUW hWm hB_pos le_rfl (by linarith) t_opt ht_opt
      have hprog : 5 * w ≤
          mass weight U + 4 * (M.profile (toCoreTree t_opt) W₀).strictTail B := by
        rcases hprog_src with rfl | ⟨htr, hstop⟩
        · have ht_nn := (M.profile (toCoreTree t_opt) W₀).strict_nonneg B
          have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
          linarith
        · rw [zero_add] at hstop
          exact Core.active_progress hB_pos htr hstop
      have hpark_tail : ∀ z : ℚ, 2 * a ≤ z → z < B →
          mass weight U ≤ (M.profile (toCoreTree t_opt) W₀).strictTail z := by
        intro z hz_lo hz_hi
        have hz_nn : 0 ≤ z := by linarith
        obtain ⟨hno1, hzero_gain⟩ := hpark z hz_lo hz_hi
        have hMvalid : M.Valid (toCoreTree t_opt) W₀ := by
          intro h hh; rw [toCore_answer M]; exact ht_opt h hh
        have hMnc : M.NoCheapCover b W₀ z :=
          (noCheapCover_model_irrel eval region price (fun _ => 0) weight
            hprice (fun _ => le_rfl) hweight b W₀ z).mp
            (noCheapCover_of_not_step1 eval region price hprice m b U W₀ z hUW hWm hno1)
        have hMgain0 : ∀ e : E, M.price e ≤ z → M.gain b U e = 0 := by
          intro e he
          unfold Core.Model.gain Core.amount
          rw [core_hit_eq]
          exact hzero_gain e he
        have hpt := M.park_tail b (toCoreTree t_opt) W₀ U z hUW hz_nn hMvalid hMnc hMgain0
        rw [← M.profile_tail (toCoreTree t_opt) W₀ z] at hpt
        exact hpt
      refine ⟨B * mass weight U + S_rest, (B - 2 * a) * mass weight U + D_rest,
        .next a B (mass weight U) w S_rest D_rest hdoub hw_nn hw_le hprog hpark_tail hep_rest,
        ?_⟩
      have hlin :
          ((5 * B - 0) + harmonic m * B) * mass weight U + Cm * S_rest =
            Cm * (B * mass weight U + S_rest) := by
        dsimp [Cm]; ring
      linarith [hcost_bd, hlin]
  | round_covered W₀ U B τ j hcov =>
      refine ⟨hcov, fun _ _ _ _ hτ5 t_opt _ => ?_⟩
      have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
      refine ⟨0, 0, 0, 0, le_rfl, hu_nn, le_rfl, .stop B 0, Or.inl rfl, ?_⟩
      have h0 : treeExpectedCost eval price weight (.leaf j) U = 0 := by
        unfold treeExpectedCost; simp [treePath_leaf_eq]
      rw [h0, mul_zero, mul_zero, add_zero]
      have h1 : 0 ≤ ((5 * B - τ) + harmonic m * B) * mass weight U :=
        mul_nonneg (add_nonneg (by linarith)
          (mul_nonneg (harmonic_nonneg_local m) (by linarith))) hu_nn
      have h2 : 0 ≤ 16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
          treeExpectedCost eval price weight t_opt U :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
          (treeExpectedCost_nonneg eval price weight hprice hweight t_opt U)
      linarith
  | round_exit W₀ U B τ t huncov hexit _ ih_next =>
      refine ⟨ih_next.1, fun hUW hWm hB_pos _ hτ5 t_opt ht_opt => ?_⟩
      have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
      refine ⟨0, 0, 0, 0, le_rfl, hu_nn, le_rfl, .stop B 0, Or.inl rfl, ?_⟩
      rw [mul_zero, add_zero]
      have h1 : 0 ≤ 3 * (((5 * B - τ) + harmonic m * B) * mass weight U) :=
        mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (by linarith)
          (mul_nonneg (harmonic_nonneg_local m) hB_pos.le)) hu_nn)
      have htU : ValidTree eval region t_opt U := fun h hh => ht_opt h (hUW hh)
      have hsub_bd : 3 * treeExpectedCost eval price weight t U ≤
          16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
            treeExpectedCost eval price weight t_opt U := by
        rcases hexit with hhalf | hmass0
        · have hU2 : 2 ≤ U.card :=
            card_ge_two_of_uncovered_feasible eval region U huncov ⟨t_opt, htU⟩
          have hW2 : 2 ≤ W₀.card := by omega
          have hlog_le : Nat.log 2 U.card ≤ Nat.log 2 W₀.card - 1 := by
            have hm1 : Nat.log 2 U.card ≤ Nat.log 2 (W₀.card / 2) := Nat.log_mono_right hhalf
            have hm2 : Nat.log 2 W₀.card = Nat.log 2 (W₀.card / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2
            omega
          have hlog_q : (Nat.log 2 U.card : ℚ) ≤ ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) := by
            exact_mod_cast hlog_le
          have hih := ih_next.2 (le_trans (Finset.card_le_card hUW) hWm) t_opt htU
          have hopt_nn := treeExpectedCost_nonneg eval price weight hprice hweight t_opt U
          have hmul :
              16 * Cm * (Nat.log 2 U.card : ℚ) * treeExpectedCost eval price weight t_opt U ≤
                16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                  treeExpectedCost eval price weight t_opt U := by
            apply mul_le_mul_of_nonneg_right _ hopt_nn
            exact mul_le_mul_of_nonneg_left hlog_q (mul_nonneg (by norm_num) hCm_nn)
          exact le_trans hih hmul
        · rw [treeExpectedCost_zero_of_mass_zero eval price weight hweight t U hmass0, mul_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
            (treeExpectedCost_nonneg eval price weight hprice hweight t_opt U)
      linarith
  | round_cap W₀ U B τ t _ _ _ hcap _ ih_more =>
      refine ⟨ih_more.1, fun hUW hWm hB_pos _ hτ5 t_opt ht_opt => ?_⟩
      obtain ⟨S_rest, D_rest, hep, hbd⟩ := ih_more.2 hUW hWm hB_pos.le t_opt ht_opt
      have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
      refine ⟨mass weight U, 0, S_rest, D_rest, hu_nn, le_rfl, le_rfl, hep,
        Or.inr ⟨.nil (mass weight U), Or.inl (by linarith)⟩, ?_⟩
      have hslack : 0 ≤ ((5 * B - τ) + harmonic m * B) * mass weight U :=
        mul_nonneg (add_nonneg (by linarith)
          (mul_nonneg (harmonic_nonneg_local m) hB_pos.le)) hu_nn
      linarith
  | round_step1 W₀ U B τ b j G t huncov _ _ hτ hmaj _ hpay _ ih_stitch =>
      refine ⟨ih_stitch.1, fun hUW hWm hB_pos _ _ t_opt ht_opt => ?_⟩
      have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
      have htU : ValidTree eval region t_opt U := fun h hh => ht_opt h (hUW hh)
      have hU2 : 2 ≤ U.card :=
        card_ge_two_of_uncovered_feasible eval region U huncov ⟨t_opt, htU⟩
      have hW2 : 2 ≤ W₀.card := le_trans hU2 (Finset.card_le_card hUW)
      have hst_bd := ih_stitch.2 hUW (Finset.Subset.refl U) hWm hW2 hmaj t_opt htU
      refine ⟨0, 0, 0, 0, le_rfl, hu_nn, le_rfl, .stop B 0, Or.inl rfl, ?_⟩
      rw [mul_zero, add_zero]
      have hpay_le : pay price G * mass weight U ≤
          ((5 * B - τ) + harmonic m * B) * mass weight U := by
        apply mul_le_mul_of_nonneg_right _ hu_nn
        linarith
      linarith
  | round_park W₀ U B τ b t _ _ _ _ _ hparked _ ih_more =>
      refine ⟨ih_more.1, fun hUW hWm hB_pos _ hτ5 t_opt ht_opt => ?_⟩
      obtain ⟨S_rest, D_rest, hep, hbd⟩ := ih_more.2 hUW hWm hB_pos.le t_opt ht_opt
      have hu_nn : 0 ≤ mass weight U := Finset.sum_nonneg (fun h _ => hweight h)
      have hMvalid : M.Valid (toCoreTree t_opt) W₀ := by
        intro h hh; rw [toCore_answer M]; exact ht_opt h hh
      have hMnc : M.NoCheapCover b W₀ B :=
        (noCheapCover_model_irrel eval region price (fun _ => 0) weight
          hprice (fun _ => le_rfl) hweight b W₀ B).mp
          (noCheapCover_of_not_step1 eval region price hprice m b U W₀ B hUW hWm hparked.1)
      have hMgain0 : ∀ e : E, M.price e ≤ B → M.gain b U e = 0 := by
        intro e he; unfold Core.Model.gain Core.amount; rw [core_hit_eq]; exact hparked.2 e he
      have hpt := M.park_tail b (toCoreTree t_opt) W₀ U B hUW hB_pos.le hMvalid hMnc hMgain0
      rw [← M.profile_tail (toCoreTree t_opt) W₀ B] at hpt
      refine ⟨mass weight U, 0, S_rest, D_rest, hu_nn, le_rfl, le_rfl, hep,
        Or.inr ⟨.nil (mass weight U), Or.inr hpt⟩, ?_⟩
      have hslack : 0 ≤ ((5 * B - τ) + harmonic m * B) * mass weight U :=
        mul_nonneg (add_nonneg (by linarith)
          (mul_nonneg (harmonic_nonneg_local m) hB_pos.le)) hu_nn
      linarith
  | round_step2 W₀ U B τ b e t_maj sub huncov _ _ hτ hmaj hno_step1 hprice_e _ hbest _ _
      ih_maj ih_sub =>
      have hval_node : ValidTree eval region
          (.node e (fun r => if hr : r = b e then t_maj else sub r hr)) U := by
        intro h hh
        rw [treeAnswer_node_eq]
        by_cases hr : eval e h = b e
        · rw [dite_eq_left hr]
          exact ih_maj.1 h (Finset.mem_filter.mpr ⟨hh, hr⟩)
        · rw [dite_eq_right hr]
          exact (ih_sub (eval e h) hr).1 h (Finset.mem_filter.mpr ⟨hh, rfl⟩)
      refine ⟨hval_node, fun hUW hWm hB_pos hτ_nn _ t_opt ht_opt => ?_⟩
      have hpe_nn : 0 ≤ price e := hprice e
      have hkeep_sub : keep eval b U e ⊆ W₀ :=
        Finset.Subset.trans (Finset.filter_subset _ _) hUW
      obtain ⟨w, q_rem, S_rest, D_rest, hw_nn, hw_le_keep, hq_nn, hep, hprog_keep, hbd_maj⟩ :=
        ih_maj.2 hkeep_sub hWm hB_pos (add_nonneg hτ_nn hpe_nn) (by linarith) t_opt ht_opt
      have hkeep_le_U : mass weight (keep eval b U e) ≤ mass weight U :=
        mass_keep_le eval weight hweight b U e
      have hw_le_U : w ≤ mass weight U := le_trans hw_le_keep hkeep_le_U
      -- Density step
      have hMvalid : M.Valid (toCoreTree t_opt) W₀ := by
        intro h hh; rw [toCore_answer M]; exact ht_opt h hh
      have hMnc : M.NoCheapCover b W₀ B :=
        (noCheapCover_model_irrel eval region price (fun _ => 0) weight
          hprice (fun _ => le_rfl) hweight b W₀ B).mp
          (noCheapCover_of_not_step1 eval region price hprice m b U W₀ B hUW hWm hno_step1)
      have hbestM : ∀ f : E, M.price f ≤ B →
          M.price e * M.gain b U f ≤ M.gain b U e * M.price f := by
        intro f hf
        unfold Core.Model.gain Core.amount
        rw [core_hit_eq, core_hit_eq]
        exact hbest f hf
      have hwd := M.weighted_density b (toCoreTree t_opt) W₀ U B e hUW hB_pos.le hMvalid hMnc hbestM
      rw [← M.profile_tail (toCoreTree t_opt) W₀ B] at hwd
      have hgain_diff : M.gain b U e = mass weight U - mass weight (keep eval b U e) := by
        have hsp := mass_keep_add_hit eval weight b U e
        have hg_eq : M.gain b U e = mass weight (hit eval b U e) := by
          unfold Core.Model.gain Core.amount; rw [core_hit_eq]; rfl
        linarith
      have hwd' :
          price e * (mass weight U - (M.profile (toCoreTree t_opt) W₀).strictTail B) ≤
            B * (mass weight U - mass weight (keep eval b U e)) := by
        have h1 : M.price e = price e := rfl
        have h2 : Core.amount M.weight U = mass weight U := rfl
        rw [h1, h2, hgain_diff] at hwd
        exact hwd
      have hprog_U :
          w = 0 ∨
            (Core.DensityTrace B ((M.profile (toCoreTree t_opt) W₀).strictTail B)
              (mass weight U) w (price e + q_rem) ∧
              (4 * B ≤ τ + (price e + q_rem) ∨
                w ≤ (M.profile (toCoreTree t_opt) W₀).strictTail B)) := by
        rcases hprog_keep with rfl | ⟨htr, hstop⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨.step (mass weight U) (mass weight (keep eval b U e)) w (price e) q_rem
            hpe_nn hkeep_le_U hwd' htr, ?_⟩
          rcases hstop with hcap | htail
          · exact Or.inl (by linarith)
          · exact Or.inr htail
      -- Minority branches bound
      have htU : ValidTree eval region t_opt U := fun h hh => ht_opt h (hUW hh)
      have hU2 : 2 ≤ U.card :=
        card_ge_two_of_uncovered_feasible eval region U huncov ⟨t_opt, htU⟩
      have hW2 : 2 ≤ W₀.card := le_trans hU2 (Finset.card_le_card hUW)
      have hmin_sum :
          3 * (∑ r ∈ (Finset.univ : Finset R).erase (b e),
              treeExpectedCost eval price weight
                (if hr : r = b e then t_maj else sub r hr) (side eval U e r)) ≤
            16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
              ∑ r ∈ (Finset.univ : Finset R).erase (b e),
                treeExpectedCost eval price weight t_opt (side eval U e r) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro r hr_mem
        have hr : r ≠ b e := (Finset.mem_erase.mp hr_mem).1
        rw [dite_eq_right hr]
        have hS_half : (side eval U e r).card ≤ W₀.card / 2 :=
          le_trans (side_half_of_majority eval hmaj e r hr)
            (Nat.div_le_div_right (Finset.card_le_card hUW))
        have hlog_le : Nat.log 2 (side eval U e r).card ≤ Nat.log 2 W₀.card - 1 := by
          have hm1 : Nat.log 2 (side eval U e r).card ≤ Nat.log 2 (W₀.card / 2) :=
            Nat.log_mono_right hS_half
          have hm2 : Nat.log 2 W₀.card = Nat.log 2 (W₀.card / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2
          omega
        have hlog_q :
            (Nat.log 2 (side eval U e r).card : ℚ) ≤ ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) := by
          exact_mod_cast hlog_le
        have hS_m : (side eval U e r).card ≤ m := by omega
        have htS : ValidTree eval region t_opt (side eval U e r) :=
          fun h hh => htU h (Finset.mem_filter.mp hh).1
        have hih := (ih_sub r hr).2 hS_m t_opt htS
        have hopt_nn :=
          treeExpectedCost_nonneg eval price weight hprice hweight t_opt (side eval U e r)
        have hmul :
            16 * Cm * (Nat.log 2 (side eval U e r).card : ℚ) *
                treeExpectedCost eval price weight t_opt (side eval U e r) ≤
              16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                treeExpectedCost eval price weight t_opt (side eval U e r) := by
          apply mul_le_mul_of_nonneg_right _ hopt_nn
          exact mul_le_mul_of_nonneg_left hlog_q (mul_nonneg (by norm_num) hCm_nn)
        exact le_trans hih hmul
      refine ⟨w, price e + q_rem, S_rest, D_rest, hw_nn, hw_le_U, add_nonneg hpe_nn hq_nn,
        hep, hprog_U, ?_⟩
      rw [treeExpectedCost_node_split eval price weight U b e t_maj sub,
        treeExpectedCost_opt_split eval price weight U b e t_opt]
      have hcoef_nn : 0 ≤ (5 * B - (τ + price e)) + harmonic m * B :=
        add_nonneg (by linarith) (mul_nonneg (harmonic_nonneg_local m) hB_pos.le)
      have hmass_step :
          ((5 * B - (τ + price e)) + harmonic m * B) * mass weight (keep eval b U e) ≤
            ((5 * B - (τ + price e)) + harmonic m * B) * mass weight U :=
        mul_le_mul_of_nonneg_left hkeep_le_U hcoef_nn
      linarith [hbd_maj, hmin_sum, hmass_step]
  | stitch_nil W₀ U V b j hcov =>
      refine ⟨hcov, fun _ _ _ _ _ t_opt _ => ?_⟩
      have h0 : treeExpectedCost eval price weight (.leaf j) V = 0 := by
        unfold treeExpectedCost; simp [treePath_leaf_eq]
      rw [h0, show pay price ([] : List E) = 0 from rfl, zero_mul, mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (by positivity))
        (treeExpectedCost_nonneg eval price weight hprice hweight t_opt V)
  | stitch_cons W₀ U V b j e es t_maj sub _ _ ih_maj ih_sub =>
      have hval_node : ValidTree eval region
          (.node e (fun r => if hr : r = b e then t_maj else sub r hr)) V := by
        intro h hh
        rw [treeAnswer_node_eq]
        by_cases hr : eval e h = b e
        · rw [dite_eq_left hr]
          exact ih_maj.1 h (Finset.mem_filter.mpr ⟨hh, hr⟩)
        · rw [dite_eq_right hr]
          exact (ih_sub (eval e h) hr).1 h (Finset.mem_filter.mpr ⟨hh, rfl⟩)
      refine ⟨hval_node, fun hUW hVU hWm hW2 hmaj t_opt ht_opt => ?_⟩
      have hkeep_VU : keep eval b V e ⊆ U :=
        Finset.Subset.trans (Finset.filter_subset _ _) hVU
      have ht_keep : ValidTree eval region t_opt (keep eval b V e) :=
        fun h hh => ht_opt h (Finset.mem_filter.mp hh).1
      have hbd_maj := ih_maj.2 hUW hkeep_VU hWm hW2 hmaj t_opt ht_keep
      have hmin_sum :
          3 * (∑ r ∈ (Finset.univ : Finset R).erase (b e),
              treeExpectedCost eval price weight
                (if hr : r = b e then t_maj else sub r hr) (side eval V e r)) ≤
            16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
              ∑ r ∈ (Finset.univ : Finset R).erase (b e),
                treeExpectedCost eval price weight t_opt (side eval V e r) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro r hr_mem
        have hr : r ≠ b e := (Finset.mem_erase.mp hr_mem).1
        rw [dite_eq_right hr]
        have hsub_side : side eval V e r ⊆ side eval U e r := by
          intro x hx
          obtain ⟨hxV, hxr⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hVU hxV, hxr⟩
        have hS_half : (side eval V e r).card ≤ W₀.card / 2 :=
          le_trans (Finset.card_le_card hsub_side)
            (le_trans (side_half_of_majority eval hmaj e r hr)
              (Nat.div_le_div_right (Finset.card_le_card hUW)))
        have hlog_le : Nat.log 2 (side eval V e r).card ≤ Nat.log 2 W₀.card - 1 := by
          have hm1 : Nat.log 2 (side eval V e r).card ≤ Nat.log 2 (W₀.card / 2) :=
            Nat.log_mono_right hS_half
          have hm2 : Nat.log 2 W₀.card = Nat.log 2 (W₀.card / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide : 1 < 2) hW2
          omega
        have hlog_q :
            (Nat.log 2 (side eval V e r).card : ℚ) ≤ ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) := by
          exact_mod_cast hlog_le
        have hS_m : (side eval V e r).card ≤ m := by omega
        have htS : ValidTree eval region t_opt (side eval V e r) :=
          fun h hh => ht_opt h (Finset.mem_filter.mp hh).1
        have hih := (ih_sub r hr).2 hS_m t_opt htS
        have hopt_nn :=
          treeExpectedCost_nonneg eval price weight hprice hweight t_opt (side eval V e r)
        have hmul :
            16 * Cm * (Nat.log 2 (side eval V e r).card : ℚ) *
                treeExpectedCost eval price weight t_opt (side eval V e r) ≤
              16 * Cm * ((Nat.log 2 W₀.card - 1 : ℕ) : ℚ) *
                treeExpectedCost eval price weight t_opt (side eval V e r) := by
          apply mul_le_mul_of_nonneg_right _ hopt_nn
          exact mul_le_mul_of_nonneg_left hlog_q (mul_nonneg (by norm_num) hCm_nn)
        exact le_trans hih hmul
      rw [treeExpectedCost_node_split eval price weight V b e t_maj sub,
        treeExpectedCost_opt_split eval price weight V b e t_opt,
        show pay price (e :: es) = price e + pay price es from rfl]
      have hkeep_le_V : mass weight (keep eval b V e) ≤ mass weight V :=
        mass_keep_le eval weight hweight b V e
      have hpay_es_nn : 0 ≤ pay price es := pay_nonneg_local price hprice es
      have hmass_pay : pay price es * mass weight (keep eval b V e) ≤
          pay price es * mass weight V :=
        mul_le_mul_of_nonneg_left hkeep_le_V hpay_es_nn
      linarith [hbd_maj, hmin_sum, hmass_pay]

/-! ### Existence of an operational `SgsdExpectedTree` execution on every feasible instance -/

private def listsUpTo {E : Type} [Fintype E] [DecidableEq E] : ℕ → Finset (List E)
  | 0 => {[]}
  | k + 1 =>
      insert [] ((Finset.univ : Finset E).biUnion (fun e => (listsUpTo k).image (e :: ·)))

private lemma mem_listsUpTo_of_length_le {E : Type} [Fintype E] [DecidableEq E] :
    ∀ {k : ℕ} {L : List E}, L.length ≤ k → L ∈ listsUpTo k
  | 0, [], _ => by simp [listsUpTo]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by simp [listsUpTo]
  | k + 1, e :: es, h => by
      have hes : es.length ≤ k := by simpa using h
      simp only [listsUpTo]
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨e, es, mem_listsUpTo_of_length_le hes, rfl⟩

private lemma greedyCover_length_le {H E R : Type} [DecidableEq R]
    {eval : E → H → R} {price : E → ℚ} {b : E → R} {B : ℚ}
    {s : Finset H} {G : List E}
    (hg : GreedyCover eval price b B s G) :
    G.length ≤ s.card := by
  induction hg with
  | done => simp
  | step s e L _ _ hpos _ _ _ _ ih =>
      have hdisj : Disjoint (keep eval b s e) (hit eval b s e) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hxk hxh
        exact (Finset.mem_filter.mp hxh).2 (Finset.mem_filter.mp hxk).2
      have hunion : keep eval b s e ∪ hit eval b s e ⊆ s := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).1
      have hcard := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      simp only [List.length_cons]
      omega

private lemma greedyCover_band_invariant {H E R : Type} [DecidableEq R]
    {eval : E → H → R} {price : E → ℚ} {b : E → R}
    {B₁ B₂ : ℚ} (hsame : ∀ e : E, price e ≤ B₁ ↔ price e ≤ B₂) :
    ∀ {s : Finset H} {G : List E},
      GreedyCover eval price b B₁ s G ↔ GreedyCover eval price b B₂ s G := by
  intro s G
  constructor
  · intro hg
    induction hg with
    | done => exact .done
    | step s e L rate ha hp hr hex hb _ ih =>
        exact .step s e L rate ((hsame e).mp ha) hp hr hex
          (fun f hf => hb f ((hsame f).mpr hf)) ih
  · intro hg
    induction hg with
    | done => exact .done
    | step s e L rate ha hp hr hex hb _ ih =>
        exact .step s e L rate ((hsame e).mpr ha) hp hr hex
          (fun f hf => hb f ((hsame f).mp hf)) ih

private lemma exists_splitter_of_uncovered_feasible {H E R J : Type} [Fintype E] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (W : Finset H)
    (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t W) :
    ∃ e : E, Splits eval W e := by
  obtain ⟨t₀, ht₀⟩ := hfeas
  have hW2 : 2 ≤ W.card := card_ge_two_of_uncovered_feasible eval region W huncov ⟨t₀, ht₀⟩
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h₁, hh₁⟩ := hW_ne
  by_contra hno
  push Not at hno
  refine huncov ⟨treeAnswer eval t₀ h₁, fun h₂ hh₂ => ?_⟩
  have hagree : ∀ e : E, eval e h₁ = eval e h₂ := by
    intro e
    by_contra hne
    exact hno e ⟨h₁, hh₁, h₂, hh₂, hne⟩
  let M := mkModel eval region (fun _ => 0) (fun _ => le_rfl)
  have hcongr := M.answer_congr (toCoreTree t₀) hagree
  rw [toCore_answer M, toCore_answer M] at hcongr
  change treeAnswer eval t₀ h₁ = treeAnswer eval t₀ h₂ at hcongr
  rw [hcongr]
  exact ht₀ h₂ hh₂

private lemma side_card_lt_of_splits {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (W : Finset H) (e : E)
    (hsplit : Splits eval W e) (r : R) :
    (side eval W e r).card < W.card := by
  obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := hsplit
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hm₁ : h₁ ∈ side eval W e r := heq.symm ▸ hh₁
  have hm₂ : h₂ ∈ side eval W e r := heq.symm ▸ hh₂
  exact hne ((Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm)

private lemma step1Available_at_large_budget {H E R J : Type}
    [Fintype E] [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e)
    (m : ℕ) (b : E → R) (U : Finset H) (B : ℚ)
    (hUm : U.card ≤ m)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t U)
    (hB_big : (∑ e : E, price e) ≤ B) :
    Step1Available eval region price m b U B := by
  classical
  obtain ⟨t₀, ht₀⟩ := hfeas
  -- Follow `b` down `t₀` to a leaf `j₀`
  have hleaf_all : ∀ t : DecisionTree E R J,
      ∃ j₀ : J, ∀ h : H, (∀ e : E, eval e h = b e) → treeAnswer eval t h = j₀ := by
    intro t
    induction t with
    | leaf j₀ => exact ⟨j₀, fun _ _ => rfl⟩
    | node e k ih =>
        obtain ⟨j₀, hj₀⟩ := ih (b e)
        refine ⟨j₀, fun h hall => ?_⟩
        rw [treeAnswer_node_eq, hall e]
        exact hj₀ h hall
  obtain ⟨j₀, hj₀⟩ := hleaf_all t₀
  let P_all : List E := (Finset.univ : Finset E).toList
  have hpay_all : pay price P_all = ∑ e : E, price e := by
    have haux : ∀ L : List E, pay price L = (L.map price).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih => simp [pay, ih]
    rw [haux]
    exact Finset.sum_map_toList (Finset.univ : Finset E) price
  have haff_all : Affordable price B P_all := by
    intro e _
    have hle : price e ≤ ∑ f : E, price f :=
      Finset.single_le_sum (fun f _ => hprice f) (Finset.mem_univ e)
    exact le_trans hle hB_big
  have hcov_all : Covered eval b (obstacles region U j₀) P_all := by
    intro h hh
    obtain ⟨hhU, hnot⟩ := Finset.mem_filter.mp hh
    by_contra hnone
    have hall : ∀ e : E, eval e h = b e := by
      intro e
      by_contra hne
      exact hnone ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hne⟩
    have hj := hj₀ h hall
    exact hnot (hj ▸ ht₀ h hhU)
  have hgreedy := chvatal_greedy_harmonic_and_obstacle_certificate eval region price hprice b B
  obtain ⟨G, hG⟩ := hgreedy.1 (obstacles region U j₀) ⟨P_all, haff_all, hcov_all⟩
  have hobs_le : (obstacles region U j₀).card ≤ m :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hUm
  have hG_pay : pay price G ≤ harmonic m * pay price P_all :=
    (hgreedy.2.1 _ G hG).2 P_all haff_all hcov_all m hobs_le
  have hB_le : harmonic m * pay price P_all ≤ harmonic m * B :=
    mul_le_mul_of_nonneg_left (hpay_all ▸ hB_big) (harmonic_nonneg_local m)
  exact ⟨j₀, G, hG, le_trans hG_pay hB_le⟩

private lemma parkedAt_of_lt_min_split {H E R J : Type}
    [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) (weight : H → ℚ)
    (m : ℕ) (W₀ U : Finset H) (b : E → R) (z : ℚ)
    (hUW : U ⊆ W₀)
    (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
    (hmaj : MajorityOutcome eval U b)
    (hno_split_le : ∀ e : E, price e ≤ z → ¬ Splits eval W₀ e) :
    ParkedAt eval region price weight m b U z := by
  have hhit_empty : ∀ e : E, price e ≤ z → hit eval b U e = ∅ := by
    intro e he
    ext x
    simp only [hit, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hxU hne
    have h1 : 1 ≤ (side eval U e (eval e x)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxU, rfl⟩⟩
    have h2 : 1 ≤ (side eval U e (b e)).card := le_trans h1 (hmaj e (eval e x))
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h2)
    obtain ⟨hyU, hye⟩ := Finset.mem_filter.mp hy
    exact hno_split_le e he ⟨x, hUW hxU, y, hUW hyU, fun hxy => hne (hxy.trans hye)⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨j, G, hG, _⟩
    generalize hobs : obstacles region U j = s at hG
    cases hG with
    | done =>
        apply huncov
        refine ⟨j, fun h hhU => ?_⟩
        by_contra hnot
        have hmem : h ∈ obstacles region U j := Finset.mem_filter.mpr ⟨hhU, hnot⟩
        rw [hobs] at hmem
        exact Finset.notMem_empty h hmem
    | step s e L rate ha hpos _ _ _ _ =>
        have hsub : hit eval b s e ⊆ hit eval b U e := by
          rw [← hobs]
          intro x hx
          obtain ⟨hxobs, hne⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxobs).1, hne⟩
        have h0 : (hit eval b s e).card ≤ (hit eval b U e).card := Finset.card_le_card hsub
        have hemp : (hit eval b U e).card = 0 := by rw [hhit_empty e ha]; rfl
        omega
  · intro e he
    rw [hhit_empty e he]
    simp [mass]

private lemma exists_least_active_budget {H E R J : Type}
    [Fintype E] [Fintype J] [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (m : ℕ) (hm_pos : 0 < m)
    (W₀ U : Finset H) (b : E → R) (a : ℚ)
    (ha : 0 ≤ a) (hUW : U ⊆ W₀) (hUm : U.card ≤ m)
    (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
    (hmaj : MajorityOutcome eval U b)
    (hno_zero : ∀ e : E, price e = 0 → ¬ Splits eval W₀ e)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t U) :
    ∃ B : ℚ, 0 < B ∧ 2 * a ≤ B ∧
      ¬ ParkedAt eval region price weight m b U B ∧
      (∀ z : ℚ, 2 * a ≤ z → z < B → ParkedAt eval region price weight m b U z) := by
  classical
  have hharm_pos : 0 < harmonic m := harmonic_pos_local hm_pos
  have hpark_nonpos : ∀ z : ℚ, z ≤ 0 → ParkedAt eval region price weight m b U z := by
    intro z hz
    apply parkedAt_of_lt_min_split eval region price weight m W₀ U b z hUW huncov hmaj
    intro e he
    exact hno_zero e (le_antisymm (le_trans he hz) (hprice e))
  let P_set : Finset ℚ := insert (0 : ℚ) (Finset.univ.image price)
  let nextPrice : ℚ → Option ℚ := fun lo =>
    let gt := P_set.filter (fun p => lo < p)
    if h : gt.Nonempty then some (gt.min' h) else none
  have hband_price_iff : ∀ (lo z : ℚ), lo ≤ z →
      (match nextPrice lo with | none => True | some r => z < r) →
      ∀ e : E, price e ≤ z ↔ price e ≤ lo := by
    intro lo z hlo hbef e
    constructor
    · intro hez
      by_contra hgt
      have hlt : lo < price e := lt_of_not_ge hgt
      have hmemP : price e ∈ P_set :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem price (Finset.mem_univ e))
      have hmemGt : price e ∈ P_set.filter (fun p => lo < p) :=
        Finset.mem_filter.mpr ⟨hmemP, hlt⟩
      have hneGt : (P_set.filter (fun p => lo < p)).Nonempty := ⟨price e, hmemGt⟩
      dsimp [nextPrice] at hbef
      rw [dite_eq_left hneGt] at hbef
      have hmin_le : (P_set.filter (fun p => lo < p)).min' hneGt ≤ price e :=
        Finset.min'_le _ _ hmemGt
      linarith
    · intro helo
      exact le_trans helo hlo
  have hfind_lo : ∀ z : ℚ, 0 ≤ z →
      ∃ lo ∈ P_set, lo ≤ z ∧
        (match nextPrice lo with | none => True | some r => z < r) := by
    intro z hz
    let leSet := P_set.filter (fun p => p ≤ z)
    have hne : leSet.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hz⟩⟩
    let lo := leSet.max' hne
    have hlo_mem_f : lo ∈ leSet := Finset.max'_mem leSet hne
    obtain ⟨hlo_P, hlo_z⟩ := Finset.mem_filter.mp hlo_mem_f
    refine ⟨lo, hlo_P, hlo_z, ?_⟩
    dsimp [nextPrice]
    by_cases hgt : (P_set.filter (fun p => lo < p)).Nonempty
    · rw [dite_eq_left hgt]
      let r := (P_set.filter (fun p => lo < p)).min' hgt
      have hr_mem : r ∈ P_set.filter (fun p => lo < p) := Finset.min'_mem _ hgt
      obtain ⟨hr_P, hlo_lt_r⟩ := Finset.mem_filter.mp hr_mem
      by_contra hnot_lt
      have hr_le_z : r ≤ z := le_of_not_gt hnot_lt
      have hr_in_le : r ∈ leSet := Finset.mem_filter.mpr ⟨hr_P, hr_le_z⟩
      have hr_le_lo : r ≤ lo := Finset.le_max' leSet r hr_in_le
      linarith
    · rw [dite_eq_right hgt]
      trivial
  let step2Bands : Finset Core.Band :=
    (P_set.filter (fun lo => ∃ e : E, price e ≤ lo ∧ 0 < mass weight (hit eval b U e))).image
      (fun lo => { lo := max (2 * a) lo, hi := nextPrice lo, trigger := max (2 * a) lo })
  let step1Bands : Finset Core.Band :=
    P_set.biUnion (fun lo =>
      (Finset.univ : Finset J).biUnion (fun j =>
        ((listsUpTo (obstacles region U j).card).filter
          (fun G => GreedyCover eval price b lo (obstacles region U j) G)).image
          (fun G =>
            { lo := max (2 * a) lo
              hi := nextPrice lo
              trigger := pay price G / harmonic m })))
  let Bands : Finset Core.Band := step2Bands ∪ step1Bands
  have hactive_iff : ∀ z : ℚ,
      (∃ d ∈ Bands, d.active z) ↔
        (2 * a ≤ z ∧ ¬ ParkedAt eval region price weight m b U z) := by
    intro z
    constructor
    · rintro ⟨d, hd_mem, hd_act⟩
      rcases Finset.mem_union.mp hd_mem with hd2 | hd1
      · obtain ⟨lo, hlo_f, rfl⟩ := Finset.mem_image.mp hd2
        obtain ⟨_, e, helo, hpos⟩ := Finset.mem_filter.mp hlo_f
        obtain ⟨hmax_le, hbef, _⟩ := hd_act
        have h2a_z : 2 * a ≤ z := le_trans (le_max_left _ _) hmax_le
        have hlo_z : lo ≤ z := le_trans (le_max_right _ _) hmax_le
        have hez : price e ≤ z := le_trans helo hlo_z
        refine ⟨h2a_z, ?_⟩
        intro hpark
        linarith [hpark.2 e hez]
      · simp only [step1Bands, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_filter] at hd1
        obtain ⟨lo, _, j, G, ⟨_, hG_lo⟩, rfl⟩ := hd1
        obtain ⟨hmax_le, hbef, htrig_le⟩ := hd_act
        have h2a_z : 2 * a ≤ z := le_trans (le_max_left _ _) hmax_le
        have hlo_z : lo ≤ z := le_trans (le_max_right _ _) hmax_le
        have hsame := hband_price_iff lo z hlo_z hbef
        have hG_z : GreedyCover eval price b z (obstacles region U j) G :=
          (greedyCover_band_invariant (fun e => (hsame e).symm)).mp hG_lo
        have hpay_z : pay price G ≤ harmonic m * z := by
          have hp := (div_le_iff₀ hharm_pos).mp htrig_le
          linarith
        refine ⟨h2a_z, ?_⟩
        intro hpark
        exact hpark.1 ⟨j, G, hG_z, hpay_z⟩
    · rintro ⟨h2a_z, hnot_park⟩
      have hz_nn : 0 ≤ z := by linarith
      obtain ⟨lo, hlo_P, hlo_z, hbef⟩ := hfind_lo z hz_nn
      have hsame := hband_price_iff lo z hlo_z hbef
      by_cases h1 : Step1Available eval region price m b U z
      · obtain ⟨j, G, hG_z, hpay_z⟩ := h1
        have hG_lo : GreedyCover eval price b lo (obstacles region U j) G :=
          (greedyCover_band_invariant hsame).mp hG_z
        have hG_len : G.length ≤ (obstacles region U j).card := greedyCover_length_le hG_lo
        let d : Core.Band :=
          { lo := max (2 * a) lo
            hi := nextPrice lo
            trigger := pay price G / harmonic m }
        have hd_in : d ∈ step1Bands := by
          simp only [step1Bands, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_filter]
          exact ⟨lo, hlo_P, j, G, ⟨mem_listsUpTo_of_length_le hG_len, hG_lo⟩, rfl⟩
        refine ⟨d, Finset.mem_union_right _ hd_in, ?_⟩
        refine ⟨max_le h2a_z hlo_z, hbef, ?_⟩
        exact (div_le_iff₀ hharm_pos).mpr (by linarith)
      · have hnot_zero : ¬ ∀ e : E, price e ≤ z → mass weight (hit eval b U e) = 0 :=
          fun hz0 => hnot_park ⟨h1, hz0⟩
        push Not at hnot_zero
        obtain ⟨e, hez, hne0⟩ := hnot_zero
        have hnn : 0 ≤ mass weight (hit eval b U e) :=
          Finset.sum_nonneg (fun h _ => hweight h)
        have hpos : 0 < mass weight (hit eval b U e) :=
          lt_of_le_of_ne hnn (Ne.symm hne0)
        have helo : price e ≤ lo := (hsame e).mp hez
        let d : Core.Band :=
          { lo := max (2 * a) lo, hi := nextPrice lo, trigger := max (2 * a) lo }
        have hd_in : d ∈ step2Bands := by
          refine Finset.mem_image.mpr ⟨lo, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨hlo_P, e, helo, hpos⟩
        exact ⟨d, Finset.mem_union_left _ hd_in, max_le h2a_z hlo_z, hbef, max_le h2a_z hlo_z⟩
  let z_big : ℚ := max (2 * a) (∑ e : E, price e)
  have h1_big : Step1Available eval region price m b U z_big :=
    step1Available_at_large_budget eval region price hprice m b U z_big hUm hfeas
      (le_max_right _ _)
  have hex_band : ∃ d ∈ Bands, d.active z_big :=
    (hactive_iff z_big).mpr ⟨le_max_left _ _, fun hp => hp.1 h1_big⟩
  obtain ⟨d₀, hd₀_mem, hd₀_act⟩ := hex_band
  obtain ⟨B, hB_act, _, hB_before⟩ := Core.restart_exact Bands ⟨d₀, hd₀_mem, z_big, hd₀_act⟩
  obtain ⟨h2a_B, hnot_park_B⟩ := (hactive_iff B).mp hB_act
  have hB_pos : 0 < B := by
    by_contra hle0
    exact hnot_park_B (hpark_nonpos B (le_of_not_gt hle0))
  refine ⟨B, hB_pos, h2a_B, hnot_park_B, ?_⟩
  intro z hz_lo hz_hi
  by_contra hnp
  exact hB_before z hz_hi ((hactive_iff z).mpr ⟨hz_lo, hnp⟩)

private lemma sgsd_exec_exists
    {H E R J : Type} [Fintype E] [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype J] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (m : ℕ) :
    ∀ (n : ℕ) (W : Finset H), W.card = n → W.card ≤ m →
      (∃ t : DecisionTree E R J, ValidTree eval region t W) →
      ∃ t_alg : DecisionTree E R J, SgsdExec eval region price weight m (.tree W) t_alg := by
  classical
  let majOf : Finset H → (E → R) :=
    fun V => Classical.choose (exists_majority_map eval V)
  have hmajOf : ∀ V : Finset H, MajorityOutcome eval V (majOf V) :=
    fun V => Classical.choose_spec (exists_majority_map eval V)
  have hgreedy := chvatal_greedy_harmonic_and_obstacle_certificate eval region price hprice
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro W hWcard hWm hWfeas
      by_cases hcov : ∃ j : J, ∀ h ∈ W, region j h
      · obtain ⟨j₀, hj₀⟩ := hcov
        exact ⟨.leaf j₀, .tree_covered W j₀ hj₀⟩
      · obtain ⟨t₀, ht₀⟩ := hWfeas
        have hW2 : 2 ≤ W.card :=
          card_ge_two_of_uncovered_feasible eval region W hcov ⟨t₀, ht₀⟩
        have hm_pos : 0 < m := by omega
        by_cases hzero_split : ∃ e : E, price e = 0 ∧ Splits eval W e
        · obtain ⟨e, he0, hsp⟩ := hzero_split
          have hsub : ∀ r : R,
              ∃ t_r, SgsdExec eval region price weight m (.tree (side eval W e r)) t_r := by
            intro r
            have hlt : (side eval W e r).card < n := by
              rw [← hWcard]; exact side_card_lt_of_splits eval W e hsp r
            exact ih (side eval W e r).card hlt (side eval W e r) rfl (by omega)
              ⟨t₀, fun h hh => ht₀ h (Finset.mem_filter.mp hh).1⟩
          exact ⟨.node e (fun r => Classical.choose (hsub r)),
            .tree_zero_price W e _ hcov he0 hsp (fun r => Classical.choose_spec (hsub r))⟩
        · have hno_zero : ∀ e : E, price e = 0 → ¬ Splits eval W e :=
            fun e he0 hsp => hzero_split ⟨e, he0, hsp⟩
          by_cases hmass0 : mass weight W = 0
          · obtain ⟨e, hsp⟩ := exists_splitter_of_uncovered_feasible eval region W hcov ⟨t₀, ht₀⟩
            have hsub : ∀ r : R,
                ∃ t_r, SgsdExec eval region price weight m (.tree (side eval W e r)) t_r := by
              intro r
              have hlt : (side eval W e r).card < n := by
                rw [← hWcard]; exact side_card_lt_of_splits eval W e hsp r
              exact ih (side eval W e r).card hlt (side eval W e r) rfl (by omega)
                ⟨t₀, fun h hh => ht₀ h (Finset.mem_filter.mp hh).1⟩
            exact ⟨.node e (fun r => Classical.choose (hsub r)),
              .tree_zero_mass W e _ hcov hmass0 hsp (fun r => Classical.choose_spec (hsub r))⟩
          · have hmass_pos : 0 < mass weight W :=
              lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h)) (Ne.symm hmass0)
            -- Helper 1: stitch existence on any U ⊆ W and V ⊆ U along G
            have hstitch_ex : ∀ (U : Finset H) (b : E → R) (j : J) (G : List E) (V : Finset H),
                U ⊆ W → V ⊆ U → MajorityOutcome eval U b →
                (∀ x ∈ V, (∀ f ∈ G, eval f x = b f) → region j x) →
                ∃ t_st, SgsdExec eval region price weight m (.stitch W U b j G V) t_st := by
              intro U b j G
              induction G with
              | nil =>
                  intro V _ _ _ hcovV
                  exact ⟨.leaf j, .stitch_nil W U V b j
                    (fun x hx => hcovV x hx (fun _ hf => False.elim (List.not_mem_nil hf)))⟩
              | cons e es ihG =>
                  intro V hUW hVU hmaj hcovV
                  obtain ⟨t_maj, htmaj⟩ := ihG (keep eval b V e) hUW
                    (Finset.Subset.trans (Finset.filter_subset _ _) hVU) hmaj
                    (fun x hx hall => by
                      obtain ⟨hxV, hxe⟩ := Finset.mem_filter.mp hx
                      apply hcovV x hxV
                      intro f hf
                      rcases List.mem_cons.mp hf with rfl | hfes
                      · exact hxe
                      · exact hall f hfes)
                  have hsub : ∀ (r : R) (_ : r ≠ b e),
                      ∃ t_r, SgsdExec eval region price weight m (.tree (side eval V e r)) t_r := by
                    intro r hr
                    have hsub_side : side eval V e r ⊆ side eval U e r := by
                      intro x hx
                      obtain ⟨hxV, hxr⟩ := Finset.mem_filter.mp hx
                      exact Finset.mem_filter.mpr ⟨hVU hxV, hxr⟩
                    have hhalf := le_trans (Finset.card_le_card hsub_side)
                      (le_trans (side_half_of_majority eval hmaj e r hr)
                        (Nat.div_le_div_right (Finset.card_le_card hUW)))
                    have hlt : (side eval V e r).card < n := by omega
                    exact ih (side eval V e r).card hlt (side eval V e r) rfl (by omega)
                      ⟨t₀, fun h hh => ht₀ h (hUW (hVU (Finset.mem_filter.mp hh).1))⟩
                  exact ⟨.node e (fun r => if hr : r = b e then t_maj else Classical.choose (hsub r hr)),
                    .stitch_cons W U V b j e es t_maj _ htmaj
                      (fun r hr => Classical.choose_spec (hsub r hr))⟩
            -- Helper 2: exit existence when U ⊆ W and (U.card ≤ W.card / 2 ∨ mass weight U = 0)
            have hexit_tree : ∀ U : Finset H, U ⊆ W →
                (U.card ≤ W.card / 2 ∨ mass weight U = 0) →
                ∃ t_u, SgsdExec eval region price weight m (.tree U) t_u := by
              intro U hUW hex
              have hlt : U.card < n := by
                rcases hex with hhalf | hm0
                · omega
                · have hne : U ≠ W := by
                    intro heq; subst heq; linarith
                  have hss : U ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hUW, hne⟩
                  rw [← hWcard]
                  exact Finset.card_lt_card hss
              exact ih U.card hlt U rfl (by omega) ⟨t₀, fun h hh => ht₀ h (hUW hh)⟩
            -- Helper 3: round existence given continuation for `.phase W B U'`
            have hround_ex : ∀ (B : ℚ), 0 < B →
                (∀ U' : Finset H, U' ⊆ W → (¬ ∃ j : J, ∀ h ∈ U', region j h) →
                  W.card / 2 < U'.card → 0 < mass weight U' →
                  ∃ t_p, SgsdExec eval region price weight m (.phase W B U') t_p) →
                ∀ (k : ℕ) (U : Finset H) (τ : ℚ), U.card = k → U ⊆ W →
                  ∃ t_r, SgsdExec eval region price weight m (.round W B τ U) t_r := by
              intro B hB_pos hcont k
              induction k using Nat.strong_induction_on with
              | ind k ihk =>
                  intro U τ hUk hUW
                  by_cases hcovU : ∃ j : J, ∀ h ∈ U, region j h
                  · obtain ⟨j₀, hj₀⟩ := hcovU
                    exact ⟨.leaf j₀, .round_covered W U B τ j₀ hj₀⟩
                  · by_cases hexU : U.card ≤ W.card / 2 ∨ mass weight U = 0
                    · obtain ⟨t_u, htu⟩ := hexit_tree U hUW hexU
                      exact ⟨t_u, .round_exit W U B τ t_u hcovU hexU htu⟩
                    · push Not at hexU
                      have hbigU : W.card / 2 < U.card := hexU.1
                      have hmassU : 0 < mass weight U :=
                        lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h)) (Ne.symm hexU.2)
                      by_cases hcap : 4 * B ≤ τ
                      · obtain ⟨t_p, htp⟩ := hcont U hUW hcovU hbigU hmassU
                        exact ⟨t_p, .round_cap W U B τ t_p hcovU hbigU hmassU hcap htp⟩
                      · have hτ_lt : τ < 4 * B := lt_of_not_ge hcap
                        let b := majOf U
                        have hmaj : MajorityOutcome eval U b := hmajOf U
                        by_cases h1 : Step1Available eval region price m b U B
                        · obtain ⟨j₁, G₁, hG₁, hpay₁⟩ := h1
                          have hG₁_cov : Covered eval b (obstacles region U j₁) G₁ :=
                            ((hgreedy b B).2.1 _ G₁ hG₁).1
                          obtain ⟨t_st, htst⟩ := hstitch_ex U b j₁ G₁ U hUW
                            (Finset.Subset.refl U) hmaj (fun x hxU hall => by
                              by_contra hnot
                              obtain ⟨f, hfG, hne⟩ :=
                                hG₁_cov x (Finset.mem_filter.mpr ⟨hxU, hnot⟩)
                              exact hne (hall f hfG))
                          exact ⟨t_st, .round_step1 W U B τ b j₁ G₁ t_st hcovU hbigU hmassU
                            hτ_lt hmaj hG₁ hpay₁ htst⟩
                        · by_cases hz0 : ∀ e : E, price e ≤ B →
                              mass weight (hit eval b U e) = 0
                          · obtain ⟨t_p, htp⟩ := hcont U hUW hcovU hbigU hmassU
                            exact ⟨t_p, .round_park W U B τ b t_p hcovU hbigU hmassU
                              hτ_lt hmaj ⟨h1, hz0⟩ htp⟩
                          · push Not at hz0
                            let A_pos : Finset E := Finset.univ.filter
                              (fun f => price f ≤ B ∧ 0 < mass weight (hit eval b U f))
                            have hA_ne : A_pos.Nonempty := by
                              obtain ⟨f₀, hf₀_le, hf₀_ne⟩ := hz0
                              have hf₀_pos : 0 < mass weight (hit eval b U f₀) :=
                                lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h))
                                  (Ne.symm hf₀_ne)
                              exact ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀_le, hf₀_pos⟩⟩
                            have hpos_price_of_mem : ∀ f ∈ A_pos, 0 < price f := by
                              intro f hf
                              have hgain_f : 0 < mass weight (hit eval b U f) :=
                                (Finset.mem_filter.mp hf).2.2
                              have hhit_ne : (hit eval b U f).Nonempty := by
                                by_contra hem
                                rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hgain_f
                                simp [mass] at hgain_f
                              obtain ⟨x, hx⟩ := hhit_ne
                              obtain ⟨hxU, hne_x⟩ := Finset.mem_filter.mp hx
                              have h1c : 1 ≤ (side eval U f (eval f x)).card :=
                                Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxU, rfl⟩⟩
                              have h2c : 1 ≤ (side eval U f (b f)).card :=
                                le_trans h1c (hmaj f (eval f x))
                              obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h2c)
                              obtain ⟨hyU, hye⟩ := Finset.mem_filter.mp hy
                              have hsp_f : Splits eval W f :=
                                ⟨x, hUW hxU, y, hUW hyU, fun hxy => hne_x (hxy.trans hye)⟩
                              exact lt_of_le_of_ne (hprice f)
                                (fun h0 => hno_zero f h0.symm hsp_f)
                            obtain ⟨e, he_mem, he_max⟩ := Finset.exists_max_image A_pos
                              (fun f => mass weight (hit eval b U f) / price f) hA_ne
                            obtain ⟨_, he_le, he_gain⟩ := Finset.mem_filter.mp he_mem
                            have he_ppos : 0 < price e := hpos_price_of_mem e he_mem
                            have hbest : ∀ f : E, price f ≤ B →
                                price e * mass weight (hit eval b U f) ≤
                                  mass weight (hit eval b U e) * price f := by
                              intro f hf_le
                              by_cases hfg0 : mass weight (hit eval b U f) = 0
                              · rw [hfg0, mul_zero]
                                exact mul_nonneg he_gain.le (hprice f)
                              · have hfg_pos : 0 < mass weight (hit eval b U f) :=
                                  lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h))
                                    (Ne.symm hfg0)
                                have hf_mem : f ∈ A_pos :=
                                  Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_le, hfg_pos⟩
                                have hf_ppos : 0 < price f := hpos_price_of_mem f hf_mem
                                have hrat := he_max f hf_mem
                                rw [div_le_div_iff₀ hf_ppos he_ppos] at hrat
                                linarith
                            have hhit_ne : (hit eval b U e).Nonempty := by
                              by_contra hem
                              rw [Finset.not_nonempty_iff_eq_empty.mp hem] at he_gain
                              simp [mass] at he_gain
                            obtain ⟨xh, hxh⟩ := hhit_ne
                            have hkeep_lt : (keep eval b U e).card < k := by
                              rw [← hUk]
                              apply Finset.card_lt_card
                              rw [Finset.ssubset_iff_subset_ne]
                              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
                              have hxk : xh ∈ keep eval b U e :=
                                heq.symm ▸ (Finset.mem_filter.mp hxh).1
                              exact (Finset.mem_filter.mp hxh).2 (Finset.mem_filter.mp hxk).2
                            obtain ⟨t_maj, htmaj⟩ := ihk (keep eval b U e).card hkeep_lt
                              (keep eval b U e) (τ + price e) rfl
                              (Finset.Subset.trans (Finset.filter_subset _ _) hUW)
                            have hsub : ∀ (r : R) (_ : r ≠ b e),
                                ∃ t_r, SgsdExec eval region price weight m
                                  (.tree (side eval U e r)) t_r := by
                              intro r hr
                              have hhalf := le_trans (side_half_of_majority eval hmaj e r hr)
                                (Nat.div_le_div_right (Finset.card_le_card hUW))
                              have hlt : (side eval U e r).card < n := by omega
                              exact ih (side eval U e r).card hlt (side eval U e r) rfl (by omega)
                                ⟨t₀, fun h hh => ht₀ h (hUW (Finset.mem_filter.mp hh).1)⟩
                            exact ⟨.node e (fun r => if hr : r = b e then t_maj else Classical.choose (hsub r hr)),
                              .round_step2 W U B τ b e t_maj _ hcovU hbigU hmassU hτ_lt hmaj h1
                                he_le he_gain hbest htmaj
                                (fun r hr => Classical.choose_spec (hsub r hr))⟩
            -- Helper 4: minimum positive splitting test price `c₀ > 0` and finite-round termination
            let SplitTests : Finset E := Finset.univ.filter (fun e => Splits eval W e)
            obtain ⟨e_sp₀, he_sp₀⟩ :=
              exists_splitter_of_uncovered_feasible eval region W hcov ⟨t₀, ht₀⟩
            have hSplit_ne : SplitTests.Nonempty :=
              ⟨e_sp₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e_sp₀, he_sp₀⟩⟩
            let c₀ : ℚ := (SplitTests.image price).min' (hSplit_ne.image price)
            have hc₀_pos : 0 < c₀ := by
              obtain ⟨e_m, he_m_mem, he_m_eq⟩ :=
                Finset.mem_image.mp
                  (Finset.min'_mem (SplitTests.image price) (hSplit_ne.image price))
              have hsp_m : Splits eval W e_m := (Finset.mem_filter.mp he_m_mem).2
              change price e_m = c₀ at he_m_eq
              rw [← he_m_eq]
              exact lt_of_le_of_ne (hprice e_m) (fun h0 => hno_zero e_m h0.symm hsp_m)
            have hc₀_le : ∀ e : E, Splits eval W e → c₀ ≤ price e := by
              intro e hsp
              exact Finset.min'_le (SplitTests.image price) (price e)
                (Finset.mem_image_of_mem price (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hsp⟩))
            let B_sum : ℚ := ∑ e : E, price e
            -- Any round with B ≥ B_sum finishes immediately via Step 1 without continuation!
            have hround_large : ∀ (B : ℚ) (U : Finset H),
                0 < B → B_sum ≤ B → U ⊆ W →
                (¬ ∃ j : J, ∀ h ∈ U, region j h) →
                W.card / 2 < U.card → 0 < mass weight U →
                ∃ t_r, SgsdExec eval region price weight m (.round W B 0 U) t_r := by
              intro B U hB_pos hB_big hUW hcovU hbigU hmassU
              let b := majOf U
              have hmaj : MajorityOutcome eval U b := hmajOf U
              have hUm : U.card ≤ m := le_trans (Finset.card_le_card hUW) hWm
              have hUfeas : ∃ t, ValidTree eval region t U :=
                ⟨t₀, fun h hh => ht₀ h (hUW hh)⟩
              obtain ⟨j₁, G₁, hG₁, hpay₁⟩ :=
                step1Available_at_large_budget eval region price hprice m b U B hUm hUfeas hB_big
              have hG₁_cov : Covered eval b (obstacles region U j₁) G₁ :=
                ((hgreedy b B).2.1 _ G₁ hG₁).1
              obtain ⟨t_st, htst⟩ := hstitch_ex U b j₁ G₁ U hUW (Finset.Subset.refl U) hmaj
                (fun x hxU hall => by
                  by_contra hnot
                  obtain ⟨f, hfG, hne⟩ := hG₁_cov x (Finset.mem_filter.mpr ⟨hxU, hnot⟩)
                  exact hne (hall f hfG))
              exact ⟨t_st, .round_step1 W U B 0 b j₁ G₁ t_st hcovU hbigU hmassU
                (by linarith) hmaj hG₁ hpay₁ htst⟩
            -- Fuel-indexed phase existence for positive budgets `a ≥ c₀ * 2^k`
            obtain ⟨K_max, hK_max⟩ : ∃ K : ℕ, B_sum ≤ c₀ * (2 : ℚ) ^ K := by
              obtain ⟨N, hN⟩ := exists_nat_gt (B_sum / c₀)
              refine ⟨N, ?_⟩
              have hpow : (N : ℚ) ≤ (2 : ℚ) ^ N := by
                have hn_nat : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
                exact_mod_cast hn_nat
              have hlt : B_sum / c₀ < (2 : ℚ) ^ N := lt_of_lt_of_le hN hpow
              have hlt' := (div_lt_iff₀ hc₀_pos).mp hlt
              linarith
            have hphase_pos_fuel : ∀ (fuel : ℕ) (a : ℚ) (U : Finset H),
                U ⊆ W → 0 < a → c₀ * (2 : ℚ) ^ (K_max - fuel) ≤ a →
                ∃ t_p, SgsdExec eval region price weight m (.phase W a U) t_p := by
              intro fuel
              induction fuel with
              | zero =>
                  intro a U hUW ha_pos ha_lb
                  by_cases hcovU : ∃ j : J, ∀ h ∈ U, region j h
                  · obtain ⟨j₀, hj₀⟩ := hcovU
                    exact ⟨.leaf j₀, .phase_done_covered W U a j₀ hj₀⟩
                  · by_cases hexU : U.card ≤ W.card / 2 ∨ mass weight U = 0
                    · obtain ⟨t_u, htu⟩ := hexit_tree U hUW hexU
                      exact ⟨t_u, .phase_done_exit W U a t_u hcovU hexU htu⟩
                    · push Not at hexU
                      let b := majOf U
                      have hmaj : MajorityOutcome eval U b := hmajOf U
                      have hUm : U.card ≤ m := le_trans (Finset.card_le_card hUW) hWm
                      have hUfeas : ∃ t, ValidTree eval region t U :=
                        ⟨t₀, fun h hh => ht₀ h (hUW hh)⟩
                      obtain ⟨B, hB_pos, h2a_B, hact_B, hpark_B⟩ :=
                        exists_least_active_budget eval region price weight hprice hweight
                          m hm_pos W U b a ha_pos.le hUW hUm hcovU hmaj hno_zero hUfeas
                      have ha_big : B_sum ≤ B := by
                        simp only [Nat.sub_zero] at ha_lb
                        linarith
                      obtain ⟨t_r, htr⟩ :=
                        hround_large B U hB_pos ha_big hUW hcovU hexU.1
                          (lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h)) (Ne.symm hexU.2))
                      exact ⟨t_r, .phase_next_budget W U a B b t_r hcovU hexU.1
                        (lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h)) (Ne.symm hexU.2))
                        hmaj ha_pos.le hB_pos h2a_B hact_B hpark_B htr⟩
              | succ fuel ih_fuel =>
                  intro a U hUW ha_pos ha_lb
                  by_cases hcovU : ∃ j : J, ∀ h ∈ U, region j h
                  · obtain ⟨j₀, hj₀⟩ := hcovU
                    exact ⟨.leaf j₀, .phase_done_covered W U a j₀ hj₀⟩
                  · by_cases hexU : U.card ≤ W.card / 2 ∨ mass weight U = 0
                    · obtain ⟨t_u, htu⟩ := hexit_tree U hUW hexU
                      exact ⟨t_u, .phase_done_exit W U a t_u hcovU hexU htu⟩
                    · push Not at hexU
                      have hmassU : 0 < mass weight U :=
                        lt_of_le_of_ne (Finset.sum_nonneg (fun h _ => hweight h)) (Ne.symm hexU.2)
                      let b := majOf U
                      have hmaj : MajorityOutcome eval U b := hmajOf U
                      have hUm : U.card ≤ m := le_trans (Finset.card_le_card hUW) hWm
                      have hUfeas : ∃ t, ValidTree eval region t U :=
                        ⟨t₀, fun h hh => ht₀ h (hUW hh)⟩
                      obtain ⟨B, hB_pos, h2a_B, hact_B, hpark_B⟩ :=
                        exists_least_active_budget eval region price weight hprice hweight
                          m hm_pos W U b a ha_pos.le hUW hUm hcovU hmaj hno_zero hUfeas
                      have hcont_B : ∀ U' : Finset H, U' ⊆ W →
                          (¬ ∃ j : J, ∀ h ∈ U', region j h) →
                          W.card / 2 < U'.card → 0 < mass weight U' →
                          ∃ t_p, SgsdExec eval region price weight m (.phase W B U') t_p := by
                        intro U' hU'W _ _ _
                        by_cases hleK : K_max ≤ fuel
                        · have hsub0 : K_max - fuel = 0 := Nat.sub_eq_zero_of_le hleK
                          have hsub1 : K_max - (fuel + 1) = 0 := by omega
                          have ha_lb' : c₀ * (2 : ℚ) ^ 0 ≤ a := by simpa [hsub1] using ha_lb
                          have hB_lb : c₀ * (2 : ℚ) ^ (K_max - fuel) ≤ B := by
                            rw [hsub0]
                            linarith
                          exact ih_fuel B U' hU'W hB_pos hB_lb
                        · have hltK : fuel < K_max := lt_of_not_ge hleK
                          have hexp_eq : K_max - fuel = (K_max - (fuel + 1)) + 1 := by omega
                          have hB_lb : c₀ * (2 : ℚ) ^ (K_max - fuel) ≤ B := by
                            rw [hexp_eq, pow_succ]
                            linarith
                          exact ih_fuel B U' hU'W hB_pos hB_lb
                      obtain ⟨t_r, htr⟩ := hround_ex B hB_pos hcont_B U.card U 0 rfl hUW
                      exact ⟨t_r, .phase_next_budget W U a B b t_r hcovU hexU.1 hmassU
                        hmaj ha_pos.le hB_pos h2a_B hact_B hpark_B htr⟩
            -- Initial round from a = 0 on U = W
            let b₀ := majOf W
            have hmaj₀ : MajorityOutcome eval W b₀ := hmajOf W
            obtain ⟨B₁, hB₁_pos, h20_B₁, hact_B₁, hpark_B₁⟩ :=
              exists_least_active_budget eval region price weight hprice hweight
                m hm_pos W W b₀ 0 le_rfl (Finset.Subset.refl W) hWm hcov hmaj₀ hno_zero ⟨t₀, ht₀⟩
            have hc₀_le_B₁ : c₀ ≤ B₁ := by
              by_contra hlt_c₀
              have hp_lt : ParkedAt eval region price weight m b₀ W B₁ := by
                apply parkedAt_of_lt_min_split eval region price weight m W W b₀ B₁
                  (Finset.Subset.refl W) hcov hmaj₀
                intro e he hsp
                linarith [hc₀_le e hsp]
              exact hact_B₁ hp_lt
            have hcont_B₁ : ∀ U' : Finset H, U' ⊆ W →
                (¬ ∃ j : J, ∀ h ∈ U', region j h) →
                W.card / 2 < U'.card → 0 < mass weight U' →
                ∃ t_p, SgsdExec eval region price weight m (.phase W B₁ U') t_p := by
              intro U' hU'W _ _ _
              refine hphase_pos_fuel K_max B₁ U' hU'W hB₁_pos ?_
              simpa using hc₀_le_B₁
            have hWbig : W.card / 2 < W.card := by omega
            obtain ⟨t_r₁, htr₁⟩ := hround_ex B₁ hB₁_pos hcont_B₁ W.card W 0 rfl (Finset.Subset.refl W)
            exact ⟨t_r₁, .tree_phase_start W t_r₁ hcov hno_zero hmass_pos hWm
              (.phase_next_budget W W 0 B₁ b₀ t_r₁ hcov hWbig hmass_pos hmaj₀
                le_rfl hB₁_pos h20_B₁ hact_B₁ hpark_B₁ htr₁)⟩

theorem sgsd_expected_cost_policy_polylog_approximation
    {H E R J : Type} [Fintype E] [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype J] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (U : Finset H)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t U) :
    (∃ t_alg : DecisionTree E R J,
      SgsdExpectedTree eval region price weight U.card U t_alg) ∧
    ∀ t_alg : DecisionTree E R J,
      SgsdExpectedTree eval region price weight U.card U t_alg →
      ValidTree eval region t_alg U ∧
      ∀ t_opt : DecisionTree E R J,
        ValidTree eval region t_opt U →
        3 * treeExpectedCost eval price weight t_alg U ≤
          16 * ((5 : ℚ) + harmonic U.card) * (Nat.log 2 U.card : ℚ) *
            treeExpectedCost eval price weight t_opt U ∧
        treeExpectedCost eval price weight t_alg U ≤
          7 * ((5 : ℚ) + harmonic U.card) * (Nat.log 2 U.card : ℚ) *
            treeExpectedCost eval price weight t_opt U := by
  refine ⟨sgsd_exec_exists eval region price weight hprice hweight U.card U.card U rfl le_rfl hfeas,
    ?_⟩
  intro t_alg h_alg
  have hsound := sgsd_exec_sound eval region price weight hprice hweight U.card (.tree U) t_alg h_alg
  refine ⟨hsound.1, fun t_opt ht_opt => ?_⟩
  have h16 := hsound.2 le_rfl t_opt ht_opt
  refine ⟨h16, ?_⟩
  have hCm_nn : 0 ≤ (5 : ℚ) + harmonic U.card := by
    linarith [harmonic_nonneg_local U.card]
  have hlog_nn : 0 ≤ (Nat.log 2 U.card : ℚ) := by positivity
  have hopt_nn := treeExpectedCost_nonneg eval price weight hprice hweight t_opt U
  have hprod_nn : 0 ≤ ((5 : ℚ) + harmonic U.card) * (Nat.log 2 U.card : ℚ) *
      treeExpectedCost eval price weight t_opt U :=
    mul_nonneg (mul_nonneg hCm_nn hlog_nn) hopt_nn
  linarith

theorem single_blocker_linear_separation (I : Type) [Fintype I] [DecidableEq I]
    (hn : 2 ≤ Fintype.card I) :
    ∃ (H E J : Type) (eval : E → H → Bool) (region : J → H → Prop)
      (price : E → ℚ) (weight : H → ℚ) (U : Finset H)
      (t_opt t_res : DecisionTree E Bool J),
      U.card = Fintype.card I ∧
      (∀ e, 0 ≤ price e) ∧
      (∀ h, 0 ≤ weight h) ∧
      (∀ h, region (treeAnswer eval t_opt h) h) ∧
      treeExpectedCost eval price weight t_opt U = 2 * (Fintype.card I : ℚ) ∧
      (∀ q : DecisionTree E Bool J, (∀ h, region (treeAnswer eval q h) h) →
        2 * (Fintype.card I : ℚ) ≤ treeExpectedCost eval price weight q U) ∧
      SingleBlockerTree eval region U t_res ∧
      (∀ h, region (treeAnswer eval t_res h) h) ∧
      treeExpectedCost eval price weight t_res U =
        (3 / 4 : ℚ) * (Fintype.card I : ℚ) * ((Fintype.card I : ℚ) + 1) ∧
      (∀ t : DecisionTree E Bool J,
        SingleBlockerTree eval region U t →
        (∀ h, region (treeAnswer eval t h) h) →
        (3 / 4 : ℚ) * (Fintype.card I : ℚ) * ((Fintype.card I : ℚ) + 1) ≤
          treeExpectedCost eval price weight t U) := by
  classical
  have hne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice hne
  let M := Core.TwoBlocker.instanceM (I := I)
  obtain ⟨tr, htr_res, htr_val, htr_cost⟩ := Core.TwoBlocker.restricted_exact (I := I) hn
  have hsep := Core.TwoBlocker.two_blocker_separation
    (Finset.univ : Finset I) (by simpa using hn) i₀ tr htr_res htr_val
  let U : Finset (Core.TwoBlocker.World I) :=
    (Finset.univ : Finset I).image Core.TwoBlocker.World.ordinary
  have hinj : Function.Injective (Core.TwoBlocker.World.ordinary (I := I)) := by
    intro a b hab; cases hab; rfl
  have hUcard : U.card = Fintype.card I := by
    dsimp [U]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcert_iff : ∀ e : Core.TwoBlocker.Test I,
      CertifiesTarget M.eval M.region U e ↔ ∃ i : I, e = .privateTest i := by
    intro e
    constructor
    · rintro ⟨h, hhU, j, hj⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hhU
      obtain ⟨k, _, hki⟩ := Core.TwoBlocker.find_other
        (Finset.univ : Finset I) (by simpa using hn) i
      exact ⟨i, Core.TwoBlocker.unique_single_certificate hki.symm e ⟨j, hj⟩⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := Core.TwoBlocker.private_certificate i
      exact ⟨.ordinary i, Finset.mem_image_of_mem _ (Finset.mem_univ i), j, hj⟩
  have hres_to_sb : ∀ tc : Core.TwoBlocker.Tree I,
      Core.TwoBlocker.Restricted tc →
      SingleBlockerTree M.eval M.region U (ofCoreTree tc) := by
    intro tc htc
    induction htc with
    | leaf j => exact .leaf j
    | node i k _ ih =>
        exact .node (.privateTest i) (fun r => ofCoreTree (k r))
          ((hcert_iff (.privateTest i)).mpr ⟨i, rfl⟩) ih
  have hsb_to_res : ∀ t : DecisionTree (Core.TwoBlocker.Test I) Bool (Core.TwoBlocker.Region I),
      SingleBlockerTree M.eval M.region U t →
      Core.TwoBlocker.Restricted (toCoreTree t) := by
    intro t ht
    induction ht with
    | leaf j => exact .leaf j
    | node e k hcert _ ih =>
        obtain ⟨i, rfl⟩ := (hcert_iff e).mp hcert
        exact .node i (fun r => toCoreTree (k r)) ih
  let w_fn : Core.TwoBlocker.World I → ℚ :=
    fun w => if ∃ i, w = Core.TwoBlocker.World.ordinary i then (1 : ℚ) else 0
  have hcost_eq : ∀ tc : Core.TwoBlocker.Tree I,
      treeExpectedCost M.eval M.price w_fn (ofCoreTree tc) U =
      Core.TwoBlocker.ordinaryCost tc (Finset.univ : Finset I) := by
    intro tc
    dsimp [treeExpectedCost, U, Core.TwoBlocker.ordinaryCost, Core.TwoBlocker.expense, w_fn]
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    apply Finset.sum_congr rfl
    intro i _
    have hex : ∃ j : I, Core.TwoBlocker.World.ordinary i = Core.TwoBlocker.World.ordinary j := ⟨i, rfl⟩
    simp only [hex, ↓reduceIte, one_mul, ofCore_path]
    rfl
  refine ⟨Core.TwoBlocker.World I, Core.TwoBlocker.Test I, Core.TwoBlocker.Region I,
    M.eval, M.region, M.price, w_fn, U,
    ofCoreTree (Core.TwoBlocker.coordinated i₀), ofCoreTree tr,
    hUcard, M.price_nonneg, (fun _ => by dsimp only [w_fn]; split_ifs <;> norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [ofCore_answer]; exact hsep.1 h
  · rw [hcost_eq, hsep.2.1, Finset.card_univ]
  · intro q hq
    have hqv : Core.TwoBlocker.StrictValid (toCoreTree q) := by
      intro h; show M.region (M.answer (toCoreTree q) h) h; rw [toCore_answer M]; exact hq h
    have hle := hsep.2.2.1 (toCoreTree q) hqv
    rw [hsep.2.1, Finset.card_univ] at hle
    have hce := hcost_eq (toCoreTree q); rw [toCore_ofCore] at hce; rw [hce]; exact hle
  · exact hres_to_sb tr htr_res
  · intro h; rw [ofCore_answer]; exact htr_val h
  · rw [hcost_eq, htr_cost]
  · intro t ht_sb ht_val
    have ht_res : Core.TwoBlocker.Restricted (toCoreTree t) := hsb_to_res t ht_sb
    have htv : Core.TwoBlocker.StrictValid (toCoreTree t) := by
      intro h; show M.region (M.answer (toCoreTree t) h) h; rw [toCore_answer M]; exact ht_val h
    have hsep_t := Core.TwoBlocker.two_blocker_separation
      (Finset.univ : Finset I) (by simpa using hn) i₀ (toCoreTree t) ht_res htv
    have hle := hsep_t.2.2.2
    rw [hsep_t.2.1, Finset.card_univ] at hle
    have hce := hcost_eq (toCoreTree t); rw [toCore_ofCore] at hce; rw [hce]; linarith

end DrdSgsd
