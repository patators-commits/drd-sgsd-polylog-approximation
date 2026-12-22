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

private lemma toCore_stem {H E R J : Type} (M : Core.Model H E R J)
    (b : E → R) (t : DecisionTree E R J) (B : ℚ) :
    M.stem b (toCoreTree t) B = stem M.price b t B := by
  induction t generalizing B with
  | leaf j => rfl
  | node e k ih =>
      by_cases h : M.price e ≤ B
      · simp [stem, toCoreTree, Core.Model.stem_node, h, ih]
      · simp [stem, toCoreTree, Core.Model.stem_node, h]

private lemma core_hit_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (s : Finset H) (e : E) : M.hit b s e = hit M.eval b s e := by
  ext x; simp [Core.Model.hit, hit]

private lemma core_keep_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (s : Finset H) (e : E) : M.keep b s e = keep M.eval b s e := by
  ext x; simp [Core.Model.keep, keep]

private lemma core_survivors_eq {H E R J : Type} [DecidableEq R] (M : Core.Model H E R J)
    (b : E → R) (U : Finset H) (L : List E) : M.survivors b U L = survivors M.eval b U L := by
  ext x; simp [Core.Model.survivors, Core.Model.Follows, survivors]

private lemma core_obstacles_eq {H E R J : Type} (M : Core.Model H E R J)
    (U : Finset H) (j : J) : M.obstacles U j = obstacles M.region U j := by
  ext x; simp [Core.Model.obstacles, obstacles]

private lemma core_covered_iff {H E R J : Type} (M : Core.Model H E R J)
    (b : E → R) (s : Finset H) (L : List E) : M.Covered b s L ↔ Covered M.eval b s L := Iff.rfl

private lemma core_affordable_iff {H E R J : Type} (M : Core.Model H E R J)
    (B : ℚ) (L : List E) : M.Affordable B L ↔ Affordable M.price B L := Iff.rfl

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

private lemma stem_cert_local {H E R J : Type} [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (hprice : ∀ e, 0 ≤ price e)
    (b : E → R) (t : DecisionTree E R J) (U : Finset H) (B : ℚ)
    (hB : 0 ≤ B) (ht : ValidTree eval region t U)
    (hn : NoCheapCover eval region price b U B) :
    let I := survivors eval b U (stem price b t B)
    I.Nonempty ∧
    (∀ j : J, ¬ (∀ h ∈ I, region j h)) ∧
    (∀ h ∈ I, B < treePath eval price t h) := by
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
  have hsurv_eq : M.survivors b U (M.stem b (toCoreTree t) B) =
      survivors eval b U (stem price b t B) := by
    rw [toCore_stem M, core_survivors_eq, hMeval, hMprice]
  dsimp only at hres ⊢
  rw [hsurv_eq] at hres
  refine ⟨hres.1, hres.2.1, ?_⟩
  intro h hh
  have hp := toCore_path M t h
  rw [hMeval, hMprice] at hp
  rw [← hp]
  exact hres.2.2 h hh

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

private lemma pay_nonneg_local {E : Type} (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (L : List E) : 0 ≤ pay price L := by
  rw [pay_eq_core]
  exact Core.pay_nonneg price hprice L

private lemma harmonic_nonneg_local (n : ℕ) : 0 ≤ harmonic n := by
  rw [harmonic_eq_core]
  exact Core.harmonic_nonneg n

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

private def stitchTree {E R J : Type} [DecidableEq R]
    (b : E → R) (j_best : J)
    (subTree : ∀ (e : E) (r : R), r ≠ b e → DecisionTree E R J) :
    List E → DecisionTree E R J
  | [] => .leaf j_best
  | e :: es =>
      .node e (fun r => if hr : r = b e then stitchTree b j_best subTree es else subTree e r hr)

theorem constructive_minimax_drd_polylog_approximation
    {H E R J : Type} [Fintype E] [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype J] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (U : Finset H)
    (hfeas : ∃ t : DecisionTree E R J, ValidTree eval region t U) :
    ∃ t_alg : DecisionTree E R J,
      ValidTree eval region t_alg U ∧
      ∀ (t_opt : DecisionTree E R J) (B : ℚ),
        0 ≤ B →
        ValidTree eval region t_opt U →
        (∀ h ∈ U, treePath eval price t_opt h ≤ B) →
        ∀ h ∈ U,
          treePath eval price t_alg h ≤
            (Nat.log 2 U.card : ℚ) * harmonic U.card * B := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ W : Finset H, W.card = n →
      (∃ t : DecisionTree E R J, ValidTree eval region t W) →
      ∃ t_alg : DecisionTree E R J,
        ValidTree eval region t_alg W ∧
        ∀ (t_opt : DecisionTree E R J) (B : ℚ),
          0 ≤ B →
          ValidTree eval region t_opt W →
          (∀ h ∈ W, treePath eval price t_opt h ≤ B) →
          ∀ h ∈ W,
            treePath eval price t_alg h ≤
              (Nat.log 2 W.card : ℚ) * harmonic W.card * B by
    exact hmain U.card U rfl hfeas
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro W hWcard hWfeas
      by_cases hsingle : ∃ j : J, ∀ h ∈ W, region j h
      · obtain ⟨j₀, hj₀⟩ := hsingle
        refine ⟨.leaf j₀, ?_, ?_⟩
        · intro h hh
          exact hj₀ h hh
        · intro _ B hB _ _ h _
          have h1 : (0 : ℚ) ≤ (Nat.log 2 W.card : ℚ) := by positivity
          have h2 : 0 ≤ harmonic W.card := harmonic_nonneg_local W.card
          change (0 : ℚ) ≤ (Nat.log 2 W.card : ℚ) * harmonic W.card * B
          exact mul_nonneg (mul_nonneg h1 h2) hB
      · have hW2 : 2 ≤ W.card := by
          by_contra hlt
          have hle1 : W.card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · have hem : W = ∅ := Finset.card_eq_zero.mp h0
            subst hem
            exact hsingle ⟨Classical.arbitrary J, fun _ hh => False.elim (Finset.notMem_empty _ hh)⟩
          · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
            obtain ⟨t₀, ht₀⟩ := hWfeas
            refine hsingle ⟨treeAnswer eval t₀ x₀, fun h hh => ?_⟩
            rw [hx₀] at hh
            have heq : h = x₀ := Finset.mem_singleton.mp hh
            rw [heq]
            apply ht₀ x₀
            rw [hx₀]
            exact Finset.mem_singleton_self x₀
        have hlog_pos : 1 ≤ Nat.log 2 W.card :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hW2)
        -- Construct frozen majority map b on W
        have hb_ex : ∀ e : E, ∃ r₀ : R, ∀ r : R,
            (side eval W e r).card ≤ (side eval W e r₀).card := by
          intro e
          obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image
            (Finset.univ : Finset R) (fun r => (side eval W e r).card) Finset.univ_nonempty
          exact ⟨r₀, fun r => hmax r (Finset.mem_univ r)⟩
        let b : E → R := fun e => Classical.choose (hb_ex e)
        let M := mkModel eval region price hprice
        have hside_eq : ∀ e' r', M.side W e' r' = side eval W e' r' := by
          intro e' r'; ext x; simp [Core.Model.side, side, M, mkModel, mkWeightedModel]
        have hkeep_eq : ∀ e', M.keep b W e' = side eval W e' (b e') := by
          intro e'; ext x; simp [Core.Model.keep, side, M, mkModel, mkWeightedModel]
        have hb_maj : M.Majority W b := by
          intro e r
          rw [hside_eq, hkeep_eq]
          exact Classical.choose_spec (hb_ex e) r
        have hside_half : ∀ e r, r ≠ b e → (side eval W e r).card ≤ W.card / 2 := by
          intro e r hr
          rw [← hside_eq e r]
          exact M.side_half hb_maj e r hr
        -- Finite set of candidate (B_cand, j) admitting a B_cand-affordable obstacle cover
        let budgets : Finset ℚ := insert 0 (Finset.univ.image price)
        let Cands : Finset (ℚ × J) :=
          (budgets ×ˢ (Finset.univ : Finset J)).filter (fun p =>
            ∃ P : List E, Affordable price p.1 P ∧ Covered eval b (obstacles region W p.2) P)
        have hcand_from_tree : ∀ (t_opt : DecisionTree E R J) (B : ℚ),
            0 ≤ B → ValidTree eval region t_opt W →
            (∀ h ∈ W, treePath eval price t_opt h ≤ B) →
            ∃ p ∈ Cands, ∃ P : List E,
              pay price P ≤ B ∧ Affordable price p.1 P ∧
              Covered eval b (obstacles region W p.2) P := by
          intro t_opt B hB ht_opt hB_bound
          have hnot_nc : ¬ NoCheapCover eval region price b W B := by
            intro hnc
            have hcert := stem_cert_local eval region price hprice b t_opt W B hB ht_opt hnc
            obtain ⟨h, hh⟩ := hcert.1
            have hhW : h ∈ W := ((mem_survivors_iff_local eval b W _ h).mp hh).1
            exact not_lt_of_ge (hB_bound h hhW) (hcert.2.2 h hh)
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
          let Bp := maxListPrice price P
          have hBp_mem : Bp ∈ budgets := maxListPrice_mem_budgets price P
          have hBp_aff : Affordable price Bp P := maxListPrice_affordable price P
          have hp_mem : (Bp, j) ∈ Cands :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBp_mem, Finset.mem_univ j⟩,
              ⟨P, hBp_aff, hcov⟩⟩
          exact ⟨(Bp, j), hp_mem, P, hP_pay, hBp_aff, hcov⟩
        -- Cands is nonempty using hWfeas
        obtain ⟨t₀, ht₀⟩ := hWfeas
        let B₀ : ℚ := ∑ h ∈ W, treePath eval price t₀ h
        have hB₀_nonneg : 0 ≤ B₀ :=
          Finset.sum_nonneg (fun h _ => treePath_nonneg eval price hprice t₀ h)
        have hB₀_bound : ∀ h ∈ W, treePath eval price t₀ h ≤ B₀ := by
          intro h hh
          exact Finset.single_le_sum (fun x _ => treePath_nonneg eval price hprice t₀ x) hh
        obtain ⟨p₀, hp₀_mem, _⟩ := hcand_from_tree t₀ B₀ hB₀_nonneg ht₀ hB₀_bound
        have hCands_ne : Cands.Nonempty := ⟨p₀, hp₀_mem⟩
        have hgreedy_all := (chvatal_greedy_harmonic_and_obstacle_certificate
          eval region price hprice b)
        let chosenG : (ℚ × J) → List E := fun p =>
          if hp : p ∈ Cands then
            Classical.choose ((hgreedy_all p.1).1 (obstacles region W p.2)
              (Finset.mem_filter.mp hp).2)
          else []
        obtain ⟨p_best, hp_best_mem, hp_best_min⟩ :=
          Finset.exists_min_image Cands (fun p => pay price (chosenG p)) hCands_ne
        let G_best := chosenG p_best
        let j_best := p_best.2
        have hG_best_spec : GreedyCover eval price b p_best.1 (obstacles region W j_best) G_best := by
          dsimp [G_best, chosenG, j_best]
          rw [dite_eq_left_of_eq_true (eq_true hp_best_mem)]
          exact Classical.choose_spec ((hgreedy_all p_best.1).1
            (obstacles region W p_best.2) (Finset.mem_filter.mp hp_best_mem).2)
        have hG_best_cov : Covered eval b (obstacles region W j_best) G_best :=
          ((hgreedy_all p_best.1).2.1 _ G_best hG_best_spec).1
        -- Recursive subtrees on all non-majority branches side eval W e r (r ≠ b e)
        have hsub_ex : ∀ (e : E) (r : R), r ≠ b e →
            ∃ t_sub : DecisionTree E R J,
              ValidTree eval region t_sub (side eval W e r) ∧
              ∀ (t_opt : DecisionTree E R J) (B : ℚ),
                0 ≤ B →
                ValidTree eval region t_opt (side eval W e r) →
                (∀ h ∈ side eval W e r, treePath eval price t_opt h ≤ B) →
                ∀ h ∈ side eval W e r,
                  treePath eval price t_sub h ≤
                    (Nat.log 2 (side eval W e r).card : ℚ) *
                      harmonic (side eval W e r).card * B := by
          intro e r hr
          have hhalf := hside_half e r hr
          have hlt : (side eval W e r).card < n := by omega
          have hsub_feas : ∃ t, ValidTree eval region t (side eval W e r) :=
            ⟨t₀, fun h hh => ht₀ h (Finset.mem_filter.mp hh).1⟩
          exact ih (side eval W e r).card hlt (side eval W e r) rfl hsub_feas
        let subTree : ∀ (e : E) (r : R), r ≠ b e → DecisionTree E R J :=
          fun e r hr => Classical.choose (hsub_ex e r hr)
        let stitch : List E → DecisionTree E R J := stitchTree b j_best subTree
        -- Prove validity of stitch L on any V ⊆ W
        have hstitch_valid : ∀ (L : List E) (V : Finset H),
            V ⊆ W →
            (∀ x ∈ V, (∀ f ∈ L, eval f x = b f) → region j_best x) →
            ValidTree eval region (stitch L) V := by
          intro L
          induction L with
          | nil =>
              intro V _ hcov h hh
              rw [show stitch [] = .leaf j_best from rfl, treeAnswer_leaf_eq]
              exact hcov h hh (fun _ hf => False.elim (List.not_mem_nil hf))
          | cons e es ihL =>
              intro V hVW hcov h hh
              rw [show stitch (e :: es) = .node e (fun r =>
                if hr : r = b e then stitch es else subTree e r hr) from rfl,
                treeAnswer_node_eq]
              by_cases hr : eval e h = b e
              · rw [dite_eq_left_of_eq_true (eq_true hr)]
                apply ihL (keep eval b V e)
                  (Finset.Subset.trans (Finset.filter_subset _ _) hVW)
                · intro x hx hall
                  obtain ⟨hxV, hxe⟩ := Finset.mem_filter.mp hx
                  apply hcov x hxV
                  intro f hf
                  rcases List.mem_cons.mp hf with rfl | hfes
                  · exact hxe
                  · exact hall f hfes
                · exact Finset.mem_filter.mpr ⟨hh, hr⟩
              · rw [dite_eq_right_of_eq_false (eq_false hr)]
                have hhSide : h ∈ side eval W e (eval e h) :=
                  Finset.mem_filter.mpr ⟨hVW hh, rfl⟩
                exact (Classical.choose_spec (hsub_ex e (eval e h) hr)).1 h hhSide
        -- Prove path cost bound of stitch L on any h ∈ W
        have hstitch_cost : ∀ (L : List E) (t_opt : DecisionTree E R J) (B : ℚ),
            0 ≤ B →
            ValidTree eval region t_opt W →
            (∀ x ∈ W, treePath eval price t_opt x ≤ B) →
            ∀ h ∈ W,
              treePath eval price (stitch L) h ≤
                pay price L + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := by
          intro L t_opt B hB ht_opt hB_bound
          induction L with
          | nil =>
              intro h _
              rw [show stitch [] = .leaf j_best from rfl, treePath_leaf_eq,
                show pay price ([] : List E) = 0 from rfl]
              have h1 : (0 : ℚ) ≤ ((Nat.log 2 W.card - 1 : ℕ) : ℚ) := by positivity
              have h2 : 0 ≤ harmonic W.card := harmonic_nonneg_local W.card
              linarith [mul_nonneg (mul_nonneg h1 h2) hB]
          | cons e es ihL =>
              intro h hhW
              rw [show stitch (e :: es) = .node e (fun r =>
                if hr : r = b e then stitch es else subTree e r hr) from rfl,
                treePath_node_eq, show pay price (e :: es) = price e + pay price es from rfl]
              by_cases hr : eval e h = b e
              · rw [dite_eq_left_of_eq_true (eq_true hr)]
                linarith [ihL h hhW]
              · rw [dite_eq_right_of_eq_false (eq_false hr)]
                let S := side eval W e (eval e h)
                have hhS : h ∈ S := Finset.mem_filter.mpr ⟨hhW, rfl⟩
                have hS_valid : ValidTree eval region t_opt S :=
                  fun x hx => ht_opt x (Finset.mem_filter.mp hx).1
                have hS_bound : ∀ x ∈ S, treePath eval price t_opt x ≤ B :=
                  fun x hx => hB_bound x (Finset.mem_filter.mp hx).1
                have hsub_path :=
                  (Classical.choose_spec (hsub_ex e (eval e h) hr)).2
                    t_opt B hB hS_valid hS_bound h hhS
                have hS_half : S.card ≤ W.card / 2 := hside_half e (eval e h) hr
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
                  exact mul_le_mul hlog_q hharm_le (harmonic_nonneg_local S.card)
                    (by positivity)
                have hpay_es : 0 ≤ pay price es := pay_nonneg_local price hprice es
                linarith [hsub_path, hprod_le, hpay_es]
        refine ⟨stitch G_best, ?_, ?_⟩
        · apply hstitch_valid G_best W (Finset.Subset.refl W)
          intro x hxW hall
          by_contra hnot_reg
          have hx_obs : x ∈ obstacles region W j_best :=
            Finset.mem_filter.mpr ⟨hxW, hnot_reg⟩
          obtain ⟨f, hfG, hne⟩ := hG_best_cov x hx_obs
          exact hne (hall f hfG)
        · intro t_opt B hB ht_opt hB_bound h hhW
          obtain ⟨p, hp_mem, P, hP_pay, hP_aff, hP_cov⟩ :=
            hcand_from_tree t_opt B hB ht_opt hB_bound
          have hmin_le : pay price G_best ≤ pay price (chosenG p) :=
            hp_best_min p hp_mem
          have hGp_spec : GreedyCover eval price b p.1 (obstacles region W p.2) (chosenG p) := by
            dsimp [chosenG]
            rw [dite_eq_left_of_eq_true (eq_true hp_mem)]
            exact Classical.choose_spec ((hgreedy_all p.1).1
              (obstacles region W p.2) (Finset.mem_filter.mp hp_mem).2)
          have hobs_le : (obstacles region W p.2).card ≤ W.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hGp_harm : pay price (chosenG p) ≤ harmonic W.card * pay price P :=
            ((hgreedy_all p.1).2.1 _ (chosenG p) hGp_spec).2 P hP_aff hP_cov W.card hobs_le
          have hG_best_bound : pay price G_best ≤ harmonic W.card * B := by
            have hmul : harmonic W.card * pay price P ≤ harmonic W.card * B :=
              mul_le_mul_of_nonneg_left hP_pay (harmonic_nonneg_local W.card)
            linarith [hmin_le, hGp_harm, hmul]
          have hsc := hstitch_cost G_best t_opt B hB ht_opt hB_bound h hhW
          have hlog_id : (1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) = (Nat.log 2 W.card : ℚ) := by
            have hnat : 1 + (Nat.log 2 W.card - 1) = Nat.log 2 W.card := by omega
            exact_mod_cast hnat
          calc
            treePath eval price (stitch G_best) h ≤
                pay price G_best + ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := hsc
            _ ≤ harmonic W.card * B +
                  ((Nat.log 2 W.card - 1 : ℕ) : ℚ) * harmonic W.card * B := by linarith
            _ = ((1 : ℚ) + ((Nat.log 2 W.card - 1 : ℕ) : ℚ)) * harmonic W.card * B := by ring
            _ = (Nat.log 2 W.card : ℚ) * harmonic W.card * B := by rw [hlog_id]

private lemma density_trace_to_core {B x a u q : ℚ}
    (h : DensityTrace B x a u q) : Core.DensityTrace B x a u q := by
  induction h with
  | nil a => exact .nil a
  | step a y z c q hc hm hd _ ih => exact .step a y z c q hc hm hd ih

private lemma epochs_to_core {H E R J : Type}
    (M : Core.Model H E R J) (t : DecisionTree E R J) (U : Finset H)
    {a u S D : ℚ}
    (h : DoublingEpochs M.eval M.price M.weight t U a u S D) :
    Core.Profile.Epochs (M.profile (toCoreTree t) U) a u S D := by
  have htail_eq : ∀ z : ℚ,
      strictPathTail M.eval M.price M.weight t U z =
        (M.profile (toCoreTree t) U).strictTail z := by
    intro z
    unfold strictPathTail Core.Profile.strictTail Core.Model.profile
    apply Finset.sum_congr rfl
    intro x _
    have hp := toCore_path M t x
    dsimp only
    by_cases hz : z < treePath M.eval M.price t x
    · have hz' : z < M.path (toCoreTree t) x := by rwa [hp]
      simp [hz, hz']
    · have hz' : ¬ z < M.path (toCoreTree t) x := by rwa [hp]
      simp [hz, hz']
  induction h with
  | stop a u => exact .stop a u
  | next a B u w S D hd hw hm hp hpark _ ih =>
      apply Core.Profile.Epochs.next a B u w S D hd hw hm
      · rwa [← htail_eq B]
      · intro z hz1 hz2
        rw [← htail_eq z]
        exact hpark z hz1 hz2
      · exact ih

theorem expected_cost_stem_density_and_epoch_charging
    {H E R J : Type} [DecidableEq R] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (weight : H → ℚ)
    (hprice : ∀ e, 0 ≤ price e) (hweight : ∀ h, 0 ≤ weight h)
    (t : DecisionTree E R J) (U : Finset H) (ht : ValidTree eval region t U) :
    (∀ (b : E → R) (s : Finset H) (B : ℚ) (e : E),
      s ⊆ U → 0 ≤ B → NoCheapCover eval region price b U B →
      (∀ f, price f ≤ B →
        price e * mass weight (hit eval b s f) ≤ mass weight (hit eval b s e) * price f) →
      (survivors eval b U (stem price b t B)).Nonempty ∧
      (∀ h ∈ survivors eval b U (stem price b t B), B < treePath eval price t h) ∧
      price e * (mass weight s - strictPathTail eval price weight t U B) ≤
        B * mass weight (hit eval b s e)) ∧
    (∀ (B x a u q : ℚ), 0 < B → DensityTrace B x a u q → (4 * B ≤ q ∨ u ≤ x) →
      5 * u ≤ a + 4 * x) ∧
    (∀ (u S D : ℚ), 0 ≤ u → DoublingEpochs eval price weight t U 0 u S D →
      0 ≤ D ∧ 3 * S + 3 * D ≤ 16 * treeExpectedCost eval price weight t U) := by
  let M := mkWeightedModel eval region price weight hprice hweight
  have hMeval : M.eval = eval := rfl
  have hMprice : M.price = price := rfl
  have hMreg : M.region = region := rfl
  have hMw : M.weight = weight := rfl
  have hvalid : M.Valid (toCoreTree t) U := by
    intro h hh
    rw [toCore_answer M]
    exact ht h hh
  refine ⟨?_, ?_, ?_⟩
  · intro b s B e hs hB hnc hbest
    have hcert := stem_cert_local eval region price hprice b t U B hB ht hnc
    have hMnc : M.NoCheapCover b U B := by
      intro L hL j
      rw [← pay_eq_core] at hL
      rw [core_survivors_eq, hMeval, hMreg]
      exact hnc L hL j
    have hgain_eq : ∀ f, M.gain b s f = mass weight (hit eval b s f) := by
      intro f
      unfold Core.Model.gain Core.amount mass
      rw [core_hit_eq, hMeval, hMw]
    have hbestM : ∀ f, M.price f ≤ B →
        M.price e * M.gain b s f ≤ M.gain b s e * M.price f := by
      intro f hf
      rw [hgain_eq f, hgain_eq e, hMprice]
      exact hbest f hf
    have hwd := M.weighted_density b (toCoreTree t) U s B e hs hB hvalid hMnc hbestM
    have htail_eq : M.tail (toCoreTree t) U B = strictPathTail eval price weight t U B := by
      rw [← M.profile_tail (toCoreTree t) U B]
      unfold strictPathTail Core.Profile.strictTail Core.Model.profile
      apply Finset.sum_congr rfl
      intro x _
      have hp := toCore_path M t x
      rw [hMeval, hMprice] at hp
      dsimp only
      by_cases hz : B < treePath eval price t x
      · have hz' : B < M.path (toCoreTree t) x := by rwa [hp]
        simp [hz, hz']
        rfl
      · have hz' : ¬ B < M.path (toCoreTree t) x := by rwa [hp]
        simp [hz, hz']
    have hmass_eq : Core.amount M.weight s = mass weight s := rfl
    refine ⟨hcert.1, hcert.2.2, ?_⟩
    rw [hMprice, hmass_eq, htail_eq, hgain_eq e] at hwd
    exact hwd
  · intro B x a u q hB htr hstop
    exact Core.active_progress hB (density_trace_to_core htr) hstop
  · intro u S D hu hep
    have hcep := epochs_to_core M t U hep
    have hnn := (M.profile (toCoreTree t) U).epochs_nonneg hcep le_rfl hu
    have hbs := (M.profile (toCoreTree t) U).budget_sum hcep hu
    have htot : (M.profile (toCoreTree t) U).total =
        treeExpectedCost eval price weight t U := by
      unfold Core.Profile.total Core.Model.profile treeExpectedCost
      apply Finset.sum_congr rfl
      intro x _
      have hp := toCore_path M t x
      rw [hMeval, hMprice] at hp
      dsimp only
      rw [hMw, hp]
    rw [htot] at hbs
    exact ⟨hnn.2, hbs⟩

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
    intro a b hab
    cases hab
    rfl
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
  · intro h
    rw [ofCore_answer]
    exact hsep.1 h
  · rw [hcost_eq, hsep.2.1, Finset.card_univ]
  · intro q hq
    have hqv : Core.TwoBlocker.StrictValid (toCoreTree q) := by
      intro h
      show M.region (M.answer (toCoreTree q) h) h
      rw [toCore_answer M]
      exact hq h
    have hle := hsep.2.2.1 (toCoreTree q) hqv
    rw [hsep.2.1, Finset.card_univ] at hle
    have hce := hcost_eq (toCoreTree q)
    rw [toCore_ofCore] at hce
    rw [hce]
    exact hle
  · exact hres_to_sb tr htr_res
  · intro h
    rw [ofCore_answer]
    exact htr_val h
  · rw [hcost_eq, htr_cost]
  · intro t ht_sb ht_val
    have ht_res : Core.TwoBlocker.Restricted (toCoreTree t) := hsb_to_res t ht_sb
    have htv : Core.TwoBlocker.StrictValid (toCoreTree t) := by
      intro h
      show M.region (M.answer (toCoreTree t) h) h
      rw [toCore_answer M]
      exact ht_val h
    have hsep_t := Core.TwoBlocker.two_blocker_separation
      (Finset.univ : Finset I) (by simpa using hn) i₀ (toCoreTree t) ht_res htv
    have hle := hsep_t.2.2.2
    rw [hsep_t.2.1, Finset.card_univ] at hle
    have hce := hcost_eq (toCoreTree t)
    rw [toCore_ofCore] at hce
    rw [hce]
    linarith

end DrdSgsd
