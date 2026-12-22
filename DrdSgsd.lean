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

private def mkModel {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e) : Core.Model H E R J where
  eval := eval
  region := region
  price := price
  weight := fun _ => 0
  price_nonneg := hprice
  weight_nonneg := fun _ => le_rfl

private lemma pay_eq_core {E : Type} (c : E → ℚ) (L : List E) :
    pay c L = Core.pay c L := by
  induction L with
  | nil => rfl
  | cons e es ih => simp [pay, Core.pay, ih]

private lemma harmonic_eq_core (n : ℕ) : harmonic n = Core.harmonic n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [harmonic, Core.harmonic, ih]

private lemma toCore_answer {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hp : ∀ e, 0 ≤ price e) (t : DecisionTree E R J) (h : H) :
    (mkModel eval region price hp).answer (toCoreTree t) h = treeAnswer eval t h := by
  induction t with
  | leaf j => rfl
  | node e k ih => exact ih (eval e h)

private lemma ofCore_answer {H E R J : Type} (M : Core.Model H E R J)
    (t : Core.DecisionTree E R J) (h : H) :
    treeAnswer M.eval (ofCoreTree t) h = M.answer t h := by
  induction t with
  | leaf j => rfl
  | node e k ih => exact ih (M.eval e h)

private lemma toCore_path {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hp : ∀ e, 0 ≤ price e) (t : DecisionTree E R J) (h : H) :
    (mkModel eval region price hp).path (toCoreTree t) h = treePath eval price t h := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      show price e + (mkModel eval region price hp).path (toCoreTree (k (eval e h))) h =
        price e + treePath eval price (k (eval e h)) h
      rw [ih (eval e h)]

private lemma ofCore_path {H E R J : Type} (M : Core.Model H E R J)
    (t : Core.DecisionTree E R J) (h : H) :
    treePath M.eval M.price (ofCoreTree t) h = M.path t h := by
  induction t with
  | leaf j => rfl
  | node e k ih =>
      show M.price e + treePath M.eval M.price (ofCoreTree (k (M.eval e h))) h =
        M.price e + M.path (k (M.eval e h)) h
      rw [ih (M.eval e h)]

private lemma toCore_stem {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (hp : ∀ e, 0 ≤ price e) (b : E → R) (t : DecisionTree E R J) (B : ℚ) :
    (mkModel eval region price hp).stem b (toCoreTree t) B = stem price b t B := by
  induction t generalizing B with
  | leaf j => rfl
  | node e k ih =>
      have hp_eq : (mkModel eval region price hp).price = price := rfl
      by_cases h : price e ≤ B
      · simp [stem, toCoreTree, Core.Model.stem_node, hp_eq, h, ih]
      · simp [stem, toCoreTree, Core.Model.stem_node, hp_eq, h]

theorem feasible_iff_classes {H E R J : Type} [Fintype E] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (U : Finset H) :
    (∃ t : DecisionTree E R J, ValidTree eval region t U) ↔
      FeasibleClasses eval region U (Finset.univ : Finset E).toList := by
  let M := mkModel eval region (fun _ => 0) (fun _ => le_rfl)
  have hcore := M.feasible_iff_classes U
  constructor
  · rintro ⟨t, ht⟩
    apply hcore.mp
    refine ⟨toCoreTree t, ?_⟩
    intro h hh
    rw [toCore_answer]
    exact ht h hh
  · intro hcl
    obtain ⟨tc, htc⟩ := hcore.mpr hcl
    refine ⟨ofCoreTree tc, ?_⟩
    intro h hh
    rw [show eval = M.eval from rfl, ofCore_answer M tc h]
    exact htc h hh

theorem side_half_of_majority {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (U : Finset H) (b : E → R)
    (hb : IsMajority eval U b) (e : E) (r : R) (hr : r ≠ b e) :
    (side eval U e r).card ≤ U.card / 2 := by
  let M := mkModel eval (fun (_ : Unit) (_ : H) => True) (fun _ => 0) (fun _ => le_rfl)
  have hside : ∀ e' r', M.side U e' r' = side eval U e' r' := by
    intro e' r'; ext h; simp [Core.Model.side, side, M, mkModel]
  have hkeep : ∀ e', M.keep b U e' = keep eval b U e' := by
    intro e'; ext h; simp [Core.Model.keep, keep, M, mkModel]
  have hb' : M.Majority U b := by
    intro e' r'; rw [hside, hkeep]; exact hb e' r'
  rw [← hside e r]
  exact M.side_half hb' e r hr

theorem stem_certificate {H E R J : Type} [DecidableEq R] [Nonempty J]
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
  have hvalid : M.Valid (toCoreTree t) U := by
    intro h hh
    rw [toCore_answer]
    exact ht h hh
  have hnc : M.NoCheapCover b U B := by
    intro L hL j
    rw [← pay_eq_core] at hL
    have hsurv : M.survivors b U L = survivors eval b U L := by
      ext h
      simp [Core.Model.survivors, survivors, Core.Model.Follows, M, mkModel]
    rw [hsurv]
    exact hn L hL j
  have hres := M.stem_certificate b (toCoreTree t) U B hB hvalid hnc
  have hsurv_eq : M.survivors b U (M.stem b (toCoreTree t) B) =
      survivors eval b U (stem price b t B) := by
    rw [toCore_stem]
    ext h
    simp [Core.Model.survivors, survivors, Core.Model.Follows, M, mkModel]
  dsimp only at hres ⊢
  rw [hsurv_eq] at hres
  refine ⟨hres.1, hres.2.1, ?_⟩
  intro h hh
  rw [← toCore_path eval region price hprice t h]
  exact hres.2.2 h hh

theorem chvatal_greedy_harmonic_cover {H E R : Type} [Fintype E] [DecidableEq R]
    (eval : E → H → R) (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (b : E → R) (B : ℚ) (s : Finset H)
    (hex : ∃ P : List E, Affordable price B P ∧ Covered eval b s P) :
    ∃ G : List E,
      Covered eval b s G ∧
      ∀ (P : List E), Affordable price B P → Covered eval b s P →
        ∀ m : ℕ, s.card ≤ m → pay price G ≤ harmonic m * pay price P := by
  let M := mkModel eval (fun (_ : Unit) (_ : H) => True) price hprice
  obtain ⟨P₀, ha₀, hc₀⟩ := hex
  obtain ⟨G, hG⟩ := M.greedy_exists (b := b) (P := P₀) ha₀ s hc₀
  refine ⟨G, M.greedy_covers hG, ?_⟩
  intro P ha hc m hm
  rw [pay_eq_core, pay_eq_core, harmonic_eq_core]
  exact M.greedy_harmonic hG P ha hc m hm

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

theorem two_blocker_linear_separation (I : Type) [Fintype I] [DecidableEq I]
    (hn : 2 ≤ Fintype.card I) :
    ∃ (H E J : Type) (eval : E → H → Bool) (region : J → H → Prop)
      (price : E → ℚ) (weight : H → ℚ) (U : Finset H)
      (Restricted : DecisionTree E Bool J → Prop)
      (t_opt t_res : DecisionTree E Bool J),
      (∀ e, 0 ≤ price e) ∧
      (∀ h, 0 ≤ weight h) ∧
      (∀ h, region (treeAnswer eval t_opt h) h) ∧
      (∑ h ∈ U, weight h * treePath eval price t_opt h) = 2 * (Fintype.card I : ℚ) ∧
      (∀ q : DecisionTree E Bool J, (∀ h, region (treeAnswer eval q h) h) →
        2 * (Fintype.card I : ℚ) ≤ ∑ h ∈ U, weight h * treePath eval price q h) ∧
      Restricted t_res ∧
      (∀ h, region (treeAnswer eval t_res h) h) ∧
      (∑ h ∈ U, weight h * treePath eval price t_res h) =
        (3 / 4 : ℚ) * (Fintype.card I : ℚ) * ((Fintype.card I : ℚ) + 1) ∧
      (∀ t : DecisionTree E Bool J, Restricted t → (∀ h, region (treeAnswer eval t h) h) →
        (3 / 4 : ℚ) * (Fintype.card I : ℚ) * ((Fintype.card I : ℚ) + 1) ≤
          ∑ h ∈ U, weight h * treePath eval price t h) := by
  classical
  have hne : Nonempty I := by
    apply Fintype.card_pos_iff.mp
    omega
  let i₀ : I := Classical.choice hne
  let M := Core.TwoBlocker.instanceM (I := I)
  obtain ⟨tr, htr_res, htr_val, htr_cost⟩ := Core.TwoBlocker.restricted_exact (I := I) hn
  have hsep := Core.TwoBlocker.two_blocker_separation
    (Finset.univ : Finset I) (by simpa using hn) i₀ tr htr_res htr_val
  let U : Finset (Core.TwoBlocker.World I) :=
    (Finset.univ : Finset I).image Core.TwoBlocker.World.ordinary
  have hcost_eq : ∀ tc : Core.TwoBlocker.Tree I,
      (∑ h ∈ U, (fun w => if ∃ i, w = Core.TwoBlocker.World.ordinary i then (1 : ℚ) else 0) h *
        treePath M.eval M.price (ofCoreTree tc) h) =
      Core.TwoBlocker.ordinaryCost tc (Finset.univ : Finset I) := by
    intro tc
    have hinj : Function.Injective (Core.TwoBlocker.World.ordinary (I := I)) := by
      intro a b hab
      cases hab
      rfl
    dsimp [U, Core.TwoBlocker.ordinaryCost, Core.TwoBlocker.expense]
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    apply Finset.sum_congr rfl
    intro i _
    have hex : ∃ j : I, Core.TwoBlocker.World.ordinary i = Core.TwoBlocker.World.ordinary j := ⟨i, rfl⟩
    simp only [hex, ↓reduceIte, one_mul, ofCore_path]
    rfl
  refine ⟨Core.TwoBlocker.World I, Core.TwoBlocker.Test I, Core.TwoBlocker.Region I,
    M.eval, M.region, M.price,
    (fun w => if ∃ i, w = Core.TwoBlocker.World.ordinary i then (1 : ℚ) else 0),
    U, (fun t => Core.TwoBlocker.Restricted (toCoreTree t)),
    ofCoreTree (Core.TwoBlocker.coordinated i₀), ofCoreTree tr,
    M.price_nonneg, (fun _ => by dsimp only; split_ifs <;> norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [ofCore_answer]
    exact hsep.1 h
  · rw [hcost_eq, hsep.2.1, Finset.card_univ]
  · intro q hq
    have hqv : Core.TwoBlocker.StrictValid (toCoreTree q) := by
      intro h
      show M.region (M.answer (toCoreTree q) h) h
      have ha : M.answer (toCoreTree q) h = treeAnswer M.eval q h := by
        rw [← ofCore_answer M (toCoreTree q) h, toCore_ofCore]
      rw [ha]
      exact hq h
    have hle := hsep.2.2.1 (toCoreTree q) hqv
    rw [hsep.2.1, Finset.card_univ] at hle
    have hpath : ofCoreTree (toCoreTree q) = q := toCore_ofCore q
    have hce := hcost_eq (toCoreTree q)
    rw [hpath] at hce
    rw [hce]
    exact hle
  · simpa [ofCore_toCore] using htr_res
  · intro h
    rw [ofCore_answer]
    exact htr_val h
  · rw [hcost_eq, htr_cost]
  · intro t ht_res ht_val
    have htv : Core.TwoBlocker.StrictValid (toCoreTree t) := by
      intro h
      show M.region (M.answer (toCoreTree t) h) h
      have ha : M.answer (toCoreTree t) h = treeAnswer M.eval t h := by
        rw [← ofCore_answer M (toCoreTree t) h, toCore_ofCore]
      rw [ha]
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
