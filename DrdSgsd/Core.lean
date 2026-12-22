module

public import Mathlib

@[expose] public section

/-!
Challenge.lean

Finite DRD and the rational accounting kernel for SAFE.

All weights are unnormalised.
The comparison tree need not be optimal.
The majority map is fixed throughout a phase.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace DrdSgsd.Core
/- ================================================================
   1. Decision trees and finite instances
   ================================================================ -/

inductive DecisionTree (E R J : Type) where
  | leaf : J → DecisionTree E R J
  | node : E → (R → DecisionTree E R J) → DecisionTree E R J

structure Model (H E R J : Type) where
  eval : E → H → R
  region : J → H → Prop
  price : E → ℚ
  weight : H → ℚ
  price_nonneg : ∀ e, 0 ≤ price e
  weight_nonneg : ∀ h, 0 ≤ weight h

variable {H E R J : Type}

def amount (w : H → ℚ) (s : Finset H) : ℚ :=
  ∑ h ∈ s, w h

theorem amount_nonneg
    (w : H → ℚ) (hw : ∀ h, 0 ≤ w h) (s : Finset H) :
    0 ≤ amount w s := by
  exact Finset.sum_nonneg (fun h _ => hw h)

theorem amount_mono
    (w : H → ℚ) (hw : ∀ h, 0 ≤ w h)
    {s t : Finset H} (hst : s ⊆ t) :
    amount w s ≤ amount w t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hst
    (fun h _ _ => hw h)

theorem amount_split
    (w : H → ℚ) (s : Finset H) (P : H → Prop) :
    amount w (s.filter P) +
      amount w (s.filter (fun h => ¬ P h)) =
    amount w s := by
  simp only [amount, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : P h <;> simp [hp]

def pay (c : E → ℚ) : List E → ℚ
  | [] => 0
  | e :: es => c e + pay c es

@[simp] theorem pay_nil (c : E → ℚ) :
    pay c [] = 0 := rfl

@[simp] theorem pay_cons (c : E → ℚ) (e : E) (es : List E) :
    pay c (e :: es) = c e + pay c es := rfl

theorem pay_nonneg
    (c : E → ℚ) (hc : ∀ e, 0 ≤ c e) (L : List E) :
    0 ≤ pay c L := by
  induction L with
  | nil => simp
  | cons e es ih =>
      exact add_nonneg (hc e) ih

theorem pay_mem
    (c : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    {L : List E} {e : E} (he : e ∈ L) :
    c e ≤ pay c L := by
  induction L with
  | nil => simp at he
  | cons f fs ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact le_add_of_nonneg_right (pay_nonneg c hc fs)
      · exact le_trans (ih he) (le_add_of_nonneg_left (hc f))

theorem pay_append (c : E → ℚ) (L K : List E) :
    pay c (L ++ K) = pay c L + pay c K := by
  induction L with
  | nil => simp
  | cons e es ih => simp [ih, add_assoc]

theorem pay_linear
    (f g : E → ℚ) (L : List E) (a b : ℚ)
    (h : ∀ e ∈ L, a * f e ≤ b * g e) :
    a * pay f L ≤ b * pay g L := by
  induction L with
  | nil => simp
  | cons e es ih =>
      have h₁ := h e (by simp)
      have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
      simp only [pay_cons, mul_add]
      exact add_le_add h₁ h₂

namespace Model

variable (M : Model H E R J)

def answer (t : DecisionTree E R J) : H → J :=
  DecisionTree.rec
    (motive := fun _ => H → J)
    (fun j _ => j)
    (fun e _ ih h => ih (M.eval e h) h)
    t

def path (t : DecisionTree E R J) : H → ℚ :=
  DecisionTree.rec
    (motive := fun _ => H → ℚ)
    (fun _ _ => 0)
    (fun e _ ih h => M.price e + ih (M.eval e h) h)
    t

@[simp] theorem answer_leaf (j : J) (h : H) :
    M.answer (.leaf j) h = j := rfl

theorem answer_node
    (e : E) (k : R → DecisionTree E R J) (h : H) :
    M.answer (.node e k) h =
      M.answer (k (M.eval e h)) h := rfl

@[simp] theorem path_leaf (j : J) (h : H) :
    M.path (.leaf j) h = 0 := rfl

theorem path_node
    (e : E) (k : R → DecisionTree E R J) (h : H) :
    M.path (.node e k) h =
      M.price e + M.path (k (M.eval e h)) h := rfl

def Valid (t : DecisionTree E R J) (U : Finset H) : Prop :=
  ∀ h ∈ U, M.region (M.answer t h) h

def cost (t : DecisionTree E R J) (U : Finset H) : ℚ :=
  ∑ h ∈ U, M.weight h * M.path t h

theorem path_nonneg (t : DecisionTree E R J) (h : H) :
    0 ≤ M.path t h := by
  induction t with
  | leaf j => simp
  | node e k ih =>
      rw [path_node]
      exact add_nonneg (M.price_nonneg e) (ih (M.eval e h))

theorem cost_nonneg (t : DecisionTree E R J) (U : Finset H) :
    0 ≤ M.cost t U := by
  unfold cost
  exact Finset.sum_nonneg
    (fun h _ => mul_nonneg (M.weight_nonneg h) (M.path_nonneg t h))

theorem valid_restrict
    {t : DecisionTree E R J} {U V : Finset H}
    (ht : M.Valid t U) (hv : V ⊆ U) :
    M.Valid t V := by
  intro h hh
  exact ht h (hv hh)

def Agree (L : List E) (h k : H) : Prop :=
  ∀ e ∈ L, M.eval e h = M.eval e k

def Classes (U : Finset H) (L : List E) : Prop :=
  ∀ h ∈ U, ∃ j, ∀ k ∈ U, M.Agree L h k → M.region j k

theorem answer_congr
    (t : DecisionTree E R J) {h k : H}
    (ha : ∀ e, M.eval e h = M.eval e k) :
    M.answer t h = M.answer t k := by
  induction t with
  | leaf j => simp
  | node e branch ih =>
      rw [answer_node, answer_node, ha e]
      exact ih (M.eval e k)

theorem classes_build [Nonempty J]
    (L : List E) (U : Finset H) (hc : M.Classes U L) :
    ∃ t, M.Valid t U := by
  induction L generalizing U with
  | nil =>
      by_cases hu : U.Nonempty
      · obtain ⟨h, hh⟩ := hu
        obtain ⟨j, hj⟩ := hc h hh
        refine ⟨.leaf j, ?_⟩
        intro k hk
        rw [answer_leaf]
        exact hj k hk (by simp [Agree])
      · refine ⟨.leaf (Classical.choice (inferInstance : Nonempty J)), ?_⟩
        intro h hh
        exact (hu ⟨h, hh⟩).elim
  | cons e es ih =>
      have branches :
          ∀ r : R,
            ∃ t, M.Valid t (U.filter (fun h => M.eval e h = r)) := by
        intro r
        apply ih
        intro h hh
        obtain ⟨hu, he⟩ := Finset.mem_filter.mp hh
        obtain ⟨j, hj⟩ := hc h hu
        refine ⟨j, ?_⟩
        intro k hk ha
        obtain ⟨ku, ke⟩ := Finset.mem_filter.mp hk
        apply hj k ku
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he.trans ke.symm
        · exact ha f hf
      choose branch hn using branches
      refine ⟨.node e branch, ?_⟩
      intro h hh
      rw [answer_node]
      exact hn (M.eval e h) h (Finset.mem_filter.mpr ⟨hh, rfl⟩)

theorem feasible_iff_classes [Fintype E] [Nonempty J]
    (U : Finset H) :
    (∃ t, M.Valid t U) ↔
      M.Classes U (Finset.univ : Finset E).toList := by
  constructor
  · rintro ⟨t, ht⟩ h hh
    refine ⟨M.answer t h, ?_⟩
    intro k hk ha
    have he : ∀ e, M.eval e h = M.eval e k :=
      fun e => ha e (by simp)
    rw [M.answer_congr t he]
    exact ht k hk
  · exact M.classes_build _ U

/- ================================================================
   2. Frozen majority and the maximal budget prefix
   ================================================================ -/

def keep (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => M.eval e h = b e)

def hit (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => M.eval e h ≠ b e)

def side (U : Finset H) (e : E) (r : R) : Finset H :=
  U.filter (fun h => M.eval e h = r)

def Majority (U : Finset H) (b : E → R) : Prop :=
  ∀ e r, (M.side U e r).card ≤ (M.keep b U e).card

theorem side_half
    {U : Finset H} {b : E → R}
    (hb : M.Majority U b)
    (e : E) (r : R) (hr : r ≠ b e) :
    (M.side U e r).card ≤ U.card / 2 := by
  have hd : Disjoint (M.side U e r) (M.keep b U e) := by
    apply Finset.disjoint_left.mpr
    intro h hs hk
    have h₁ := (Finset.mem_filter.mp hs).2
    have h₂ := (Finset.mem_filter.mp hk).2
    exact hr (h₁.symm.trans h₂)
  have hs : M.side U e r ∪ M.keep b U e ⊆ U := by
    intro h hh
    rcases Finset.mem_union.mp hh with hh | hh
    · exact (Finset.mem_filter.mp hh).1
    · exact (Finset.mem_filter.mp hh).1
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  have hm := hb e r
  omega

def Follows (b : E → R) (L : List E) (h : H) : Prop :=
  ∀ e ∈ L, M.eval e h = b e

def survivors (b : E → R) (U : Finset H) (L : List E) :
    Finset H :=
  U.filter (M.Follows b L)

@[simp] theorem survivors_nil (b : E → R) (U : Finset H) :
    M.survivors b U [] = U := by
  ext h
  simp [survivors, Follows]

theorem survivors_cons
    (b : E → R) (U : Finset H) (e : E) (L : List E) :
    M.survivors b U (e :: L) =
      M.survivors b (M.keep b U e) L := by
  ext h
  simp [survivors, Follows, keep, and_assoc]

def stem (b : E → R) (t : DecisionTree E R J) : ℚ → List E :=
  DecisionTree.rec
    (motive := fun _ => ℚ → List E)
    (fun _ _ => [])
    (fun e _ ih B =>
      if M.price e ≤ B then
        e :: ih (b e) (B - M.price e)
      else [])
    t

@[simp] theorem stem_leaf (b : E → R) (j : J) (B : ℚ) :
    M.stem b (.leaf j) B = [] := rfl

theorem stem_node
    (b : E → R) (e : E) (k : R → DecisionTree E R J) (B : ℚ) :
    M.stem b (.node e k) B =
      if M.price e ≤ B then
        e :: M.stem b (k (b e)) (B - M.price e)
      else [] := rfl

theorem stem_budget
    (b : E → R) (t : DecisionTree E R J)
    (B : ℚ) (hB : 0 ≤ B) :
    pay M.price (M.stem b t B) ≤ B := by
  induction t generalizing B with
  | leaf j =>
      simpa using hB
  | node e k ih =>
      by_cases he : M.price e ≤ B
      · rw [stem_node, ite_eq_left he, pay_cons]
        have hh := ih (b e) (B - M.price e) (sub_nonneg.mpr he)
        linarith
      · rw [stem_node, ite_eq_right he, pay_nil]
        exact hB

theorem weighted_stem_lemma
    (b : E → R) (t : DecisionTree E R J)
    (U : Finset H) (B : ℚ) (hB : 0 ≤ B)
    (ht : M.Valid t U) :
    (∃ j, ∀ h ∈ M.survivors b U (M.stem b t B),
      M.region j h) ∨
    (∀ h ∈ M.survivors b U (M.stem b t B),
      B < M.path t h) := by
  induction t generalizing U B with
  | leaf j =>
      left
      refine ⟨j, ?_⟩
      intro h hh
      have hu : h ∈ U := by simpa using hh
      simpa using ht h hu
  | node e k ih =>
      by_cases he : M.price e ≤ B
      · have hv : M.Valid (k (b e)) (M.keep b U e) := by
          intro h hh
          obtain ⟨hu, heq⟩ := Finset.mem_filter.mp hh
          have hvalid := ht h hu
          rw [answer_node, heq] at hvalid
          exact hvalid
        have hi := ih (b e) (M.keep b U e) (B - M.price e)
          (sub_nonneg.mpr he) hv
        rw [stem_node, ite_eq_left he, survivors_cons]
        rcases hi with hi | hi
        · exact Or.inl hi
        · right
          intro h hh
          have hx := hi h hh
          have hk := (Finset.mem_filter.mp hh).1
          have heq := (Finset.mem_filter.mp hk).2
          rw [path_node, heq]
          linarith
      · right
        intro h _
        have hn := M.path_nonneg (k (M.eval e h)) h
        rw [path_node]
        linarith

def NoCheapCover (b : E → R) (U : Finset H) (B : ℚ) : Prop :=
  ∀ L : List E, pay M.price L ≤ B →
    ∀ j, ¬ (∀ h ∈ M.survivors b U L, M.region j h)

theorem stem_certificate [Nonempty J]
    (b : E → R) (t : DecisionTree E R J)
    (U : Finset H) (B : ℚ)
    (hB : 0 ≤ B) (ht : M.Valid t U)
    (hn : M.NoCheapCover b U B) :
    let I := M.survivors b U (M.stem b t B)
    I.Nonempty ∧
    (∀ j, ¬ (∀ h ∈ I, M.region j h)) ∧
    (∀ h ∈ I, B < M.path t h) := by
  dsimp only
  have hnc := hn _ (M.stem_budget b t B hB)
  have htail := M.weighted_stem_lemma b t U B hB ht
  refine ⟨?_, hnc, ?_⟩
  · by_contra hempty
    apply hnc (Classical.choice (inferInstance : Nonempty J))
    intro h hh
    exact (hempty ⟨h, hh⟩).elim
  · rcases htail with ⟨j, hj⟩ | hh
    · exact (hnc j hj).elim
    · exact hh

/- ================================================================
   3. Finite union bound for the frozen minority sets
   ================================================================ -/

theorem keep_subset (b : E → R) (s : Finset H) (e : E) :
    M.keep b s e ⊆ s :=
  Finset.filter_subset _ _

theorem hit_subset (b : E → R) (s : Finset H) (e : E) :
    M.hit b s e ⊆ s :=
  Finset.filter_subset _ _

theorem hit_mono (b : E → R) {s t : Finset H}
    (hst : s ⊆ t) (e : E) :
    M.hit b s e ⊆ M.hit b t e := by
  intro h hh
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_filter.mpr ⟨hst hs, he⟩

theorem split_mass
    (b : E → R) (w : H → ℚ) (s : Finset H) (e : E) :
    amount w (M.keep b s e) + amount w (M.hit b s e) =
      amount w s := by
  exact amount_split w s (fun h => M.eval e h = b e)

theorem union_bound
    (b : E → R) (w : H → ℚ) (hw : ∀ h, 0 ≤ w h)
    (L : List E) (s T : Finset H)
    (hs : M.survivors b s L ⊆ T) :
    amount w s ≤
      pay (fun e => amount w (M.hit b s e)) L + amount w T := by
  induction L generalizing s with
  | nil =>
      rw [M.survivors_nil] at hs
      simpa using amount_mono w hw hs
  | cons e es ih =>
      rw [M.survivors_cons] at hs
      have ha := ih (M.keep b s e) hs
      have hb :
          pay (fun f => amount w (M.hit b (M.keep b s e) f)) es ≤
          pay (fun f => amount w (M.hit b s f)) es := by
        have hx := pay_linear
          (fun f => amount w (M.hit b (M.keep b s e) f))
          (fun f => amount w (M.hit b s f)) es 1 1
          (fun f _ => by
            simpa using amount_mono w hw
              (M.hit_mono b (M.keep_subset b s e) f))
        simpa using hx
      have hc := M.split_mass b w s e
      simp only [pay_cons]
      linarith only [ha, hb, hc]

end Model

/- ================================================================
   4. Exact rational harmonic numbers
   ================================================================ -/

def harmonic : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmonic n + 1 / ((n : ℚ) + 1)

@[simp] theorem harmonic_zero : harmonic 0 = 0 := rfl

theorem harmonic_succ (n : ℕ) :
    harmonic (n + 1) = harmonic n + 1 / ((n : ℚ) + 1) := rfl

theorem harmonic_nonneg (n : ℕ) :
    0 ≤ harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [harmonic_succ]
      exact add_nonneg ih (by positivity)

theorem harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem harmonic_pos {n : ℕ} (hn : 0 < n) :
    0 < harmonic n := by
  have hh := harmonic_mono (show 1 ≤ n by omega)
  have h1 : harmonic 1 = 1 := by
    norm_num [harmonic]
  linarith

theorem harmonic_charge {k n : ℕ} (hkn : k ≤ n) :
    (n : ℚ) - (k : ℚ) ≤
      (harmonic n - harmonic k) * (n : ℚ) := by
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      norm_num
  | succ n ih =>
      by_cases hk : k = n + 1
      · subst k
        simp
      · have hle : k ≤ n := by omega
        have hi :
            (n : ℚ) - (k : ℚ) ≤
              (harmonic n - harmonic k) * (n : ℚ) := by
          apply ih
          exact hle
        have hmono := harmonic_mono hle
        have hp : 0 < (n : ℚ) + 1 := by positivity
        have he :
            (1 / ((n : ℚ) + 1)) * ((n : ℚ) + 1) = 1 :=
          div_mul_cancel₀ 1 hp.ne'
        rw [harmonic_succ, Nat.cast_succ]
        linarith only [hi, hmono, he]

/- ================================================================
   5. Chvatal's potential argument
   ================================================================ -/

namespace Model

variable (M : Model H E R J)

def Covered (b : E → R) (s : Finset H) (L : List E) : Prop :=
  ∀ h ∈ s, ∃ e ∈ L, M.eval e h ≠ b e

def Affordable (B : ℚ) (L : List E) : Prop :=
  ∀ e ∈ L, M.price e ≤ B

def potential (b : E → R) (s : Finset H) (L : List E) : ℚ :=
  pay (fun e => M.price e * harmonic (M.hit b s e).card) L

@[simp] theorem potential_nil (b : E → R) (s : Finset H) :
    M.potential b s [] = 0 := rfl

theorem potential_cons
    (b : E → R) (s : Finset H) (e : E) (L : List E) :
    M.potential b s (e :: L) =
      M.price e * harmonic (M.hit b s e).card +
        M.potential b s L := rfl

inductive Greedy (M : Model H E R J) (b : E → R) (B : ℚ) :
    Finset H → List E → Prop where
  | done : Greedy M b B ∅ []
  | step (s : Finset H) (e : E) (L : List E) (rate : ℚ)
      (allowed : M.price e ≤ B)
      (positive : 0 < (M.hit b s e).card)
      (rate_nonneg : 0 ≤ rate)
      (rate_exact : rate * ((M.hit b s e).card : ℚ) = M.price e)
      (best : ∀ f, M.price f ≤ B →
        rate * ((M.hit b s f).card : ℚ) ≤ M.price f)
      (rest : Greedy M b B (M.keep b s e) L) :
      Greedy M b B s (e :: L)

theorem covered_restrict
    {b : E → R} {s t : Finset H} {L : List E}
    (hc : M.Covered b s L) (ht : t ⊆ s) :
    M.Covered b t L := by
  intro h hh
  exact hc h (ht hh)

theorem covered_empty_survivors
    {b : E → R} {s : Finset H} {L : List E}
    (hc : M.Covered b s L) :
    M.survivors b s L ⊆ ∅ := by
  intro h hh
  obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hh
  obtain ⟨e, he, hne⟩ := hc h hs
  exact (hne (hf e he)).elim

theorem greedy_covers
    {b : E → R} {B : ℚ} {s : Finset H} {G : List E}
    (hg : M.Greedy b B s G) :
    M.Covered b s G := by
  induction hg with
  | done =>
      intro h hh
      simp at hh
  | step s e L rate ha hp hn hr hb hnext ih =>
      intro h hh
      by_cases he : M.eval e h = b e
      · obtain ⟨f, hf, hne⟩ :=
          ih h (Finset.mem_filter.mpr ⟨hh, he⟩)
        exact ⟨f, List.mem_cons_of_mem e hf, hne⟩
      · exact ⟨e, by simp, he⟩

theorem greedy_exists [Fintype E]
    {b : E → R} {B : ℚ} {P : List E}
    (ha : M.Affordable B P)
    (s : Finset H) (hc : M.Covered b s P) :
    ∃ G, M.Greedy b B s G := by
  suffices aux : ∀ n : ℕ, ∀ t : Finset H, t.card ≤ n →
      M.Covered b t P → ∃ G, M.Greedy b B t G by
    exact aux s.card s le_rfl hc
  intro n
  induction n with
  | zero =>
      intro t ht _
      have he : t = ∅ := Finset.card_eq_zero.mp (by omega)
      subst t
      exact ⟨[], .done⟩
  | succ n ih =>
      intro t ht hcov
      by_cases hem : t = ∅
      · subst t
        exact ⟨[], .done⟩
      have htne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp hem
      obtain ⟨h, hh⟩ := htne
      obtain ⟨f, hf, hdiff⟩ := hcov h hh
      let A : Finset E :=
        Finset.univ.filter
          (fun e => M.price e ≤ B ∧ 0 < (M.hit b t e).card)
      have hA : A.Nonempty := by
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha f hf, ?_⟩⟩
        exact Finset.card_pos.mpr
          ⟨h, Finset.mem_filter.mpr ⟨hh, hdiff⟩⟩
      let ratio : E → ℚ :=
        fun e => M.price e / ((M.hit b t e).card : ℚ)
      obtain ⟨e, he, hmin⟩ := Finset.exists_min_image A ratio hA
      obtain ⟨heB, hep⟩ := (Finset.mem_filter.mp he).2
      have heq : 0 < ((M.hit b t e).card : ℚ) := by
        exact_mod_cast hep
      have hr : 0 ≤ ratio e :=
        div_nonneg (M.price_nonneg e) heq.le
      have hex : ratio e * ((M.hit b t e).card : ℚ) = M.price e :=
        div_mul_cancel₀ _ heq.ne'
      have hbest : ∀ g, M.price g ≤ B →
          ratio e * ((M.hit b t g).card : ℚ) ≤ M.price g := by
        intro g hg
        by_cases hp : 0 < (M.hit b t g).card
        · have hgA : g ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hp⟩
          have hgp : 0 < ((M.hit b t g).card : ℚ) := by
            exact_mod_cast hp
          exact (le_div_iff₀ hgp).mp (hmin g hgA)
        · have hz : (M.hit b t g).card = 0 := by omega
          simpa [hz] using M.price_nonneg g
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hep
      obtain ⟨hxt, hxne⟩ := Finset.mem_filter.mp hx
      have hstrict : M.keep b t e ⊂ t := by
        refine ⟨M.keep_subset b t e, ?_⟩
        intro hsub
        exact hxne (Finset.mem_filter.mp (hsub hxt)).2
      have hsmall := Finset.card_lt_card hstrict
      obtain ⟨G, hG⟩ := ih (M.keep b t e) (by omega)
        (M.covered_restrict hcov (M.keep_subset b t e))
      exact ⟨e :: G, .step t e G (ratio e)
        heB hep hr hex hbest hG⟩

theorem hit_count_split
    (b : E → R) (s : Finset H) (e f : E) :
    ((M.hit b (M.keep b s e) f).card : ℚ) +
      ((M.hit b (M.hit b s e) f).card : ℚ) =
    ((M.hit b s f).card : ℚ) := by
  have hk :
      M.keep b (M.hit b s f) e = M.hit b (M.keep b s e) f := by
    ext h
    simp only [keep, hit, Finset.mem_filter]
    tauto
  have hh :
      M.hit b (M.hit b s f) e = M.hit b (M.hit b s e) f := by
    ext h
    simp only [hit, Finset.mem_filter]
    tauto
  have hx := M.split_mass b (fun _ => (1 : ℚ)) (M.hit b s f) e
  rw [hk, hh] at hx
  simpa [amount] using hx

theorem potential_one
    (b : E → R) (s : Finset H) (e f : E) (rate : ℚ)
    (hr : 0 ≤ rate)
    (hb : rate * ((M.hit b s f).card : ℚ) ≤ M.price f) :
    rate * ((M.hit b (M.hit b s e) f).card : ℚ) +
      M.price f * harmonic (M.hit b (M.keep b s e) f).card ≤
    M.price f * harmonic (M.hit b s f).card := by
  let n := (M.hit b s f).card
  let k := (M.hit b (M.keep b s e) f).card
  let q := (M.hit b (M.hit b s e) f).card
  have hsplit : (k : ℚ) + (q : ℚ) = (n : ℚ) :=
    M.hit_count_split b s e f
  have hkn : k ≤ n :=
    Finset.card_le_card (M.hit_mono b (M.keep_subset b s e) f)
  have hcharge := harmonic_charge hkn
  have hdiff : 0 ≤ harmonic n - harmonic k :=
    sub_nonneg.mpr (harmonic_mono hkn)
  change rate * (n : ℚ) ≤ M.price f at hb
  change rate * (q : ℚ) + M.price f * harmonic k ≤
    M.price f * harmonic n
  have h₁ := mul_le_mul_of_nonneg_left hcharge hr
  have h₂ := mul_le_mul_of_nonneg_left hb hdiff
  have hq : (q : ℚ) = (n : ℚ) - (k : ℚ) := by
    linarith only [hsplit]
  rw [hq]
  linarith only [h₁, h₂]

theorem potential_step
    (b : E → R) (B : ℚ) (s : Finset H)
    (e : E) (P : List E) (rate : ℚ)
    (hr : 0 ≤ rate)
    (hex : rate * ((M.hit b s e).card : ℚ) = M.price e)
    (hb : ∀ f, M.price f ≤ B →
      rate * ((M.hit b s f).card : ℚ) ≤ M.price f)
    (ha : M.Affordable B P)
    (hc : M.Covered b s P) :
    M.price e + M.potential b (M.keep b s e) P ≤
      M.potential b s P := by
  have hcov := M.covered_restrict hc (M.hit_subset b s e)
  have hu := M.union_bound b (fun _ => (1 : ℚ))
    (fun _ => by norm_num) P (M.hit b s e) ∅
    (M.covered_empty_survivors hcov)
  have hcount :
      ((M.hit b s e).card : ℚ) ≤
        pay (fun f =>
          ((M.hit b (M.hit b s e) f).card : ℚ)) P := by
    simpa [amount] using hu
  have htotal :
      ∀ L : List E, M.Affordable B L →
      rate * pay (fun f =>
        ((M.hit b (M.hit b s e) f).card : ℚ)) L +
        M.potential b (M.keep b s e) L ≤ M.potential b s L := by
    intro L
    induction L with
    | nil =>
        intro _
        simp
    | cons f fs ih =>
        intro haL
        have hone := M.potential_one b s e f rate hr
          (hb f (haL f (by simp)))
        have hrest := ih
          (fun g hg => haL g (List.mem_cons_of_mem f hg))
        rw [pay_cons, potential_cons, potential_cons]
        linarith only [hone, hrest]
  have hm := mul_le_mul_of_nonneg_left hcount hr
  have ht := htotal P ha
  linarith only [hex, hm, ht]

theorem potential_empty (b : E → R) (L : List E) :
    M.potential b ∅ L = 0 := by
  induction L with
  | nil => rfl
  | cons e es ih =>
      rw [potential_cons, ih]
      simp [hit]

theorem greedy_potential
    {b : E → R} {B : ℚ} {s : Finset H} {G : List E}
    (hg : M.Greedy b B s G)
    (P : List E) (ha : M.Affordable B P)
    (hc : M.Covered b s P) :
    pay M.price G ≤ M.potential b s P := by
  induction hg with
  | done =>
      simp [potential_empty]
  | step s e L rate he hp hr hex hb hnext ih =>
      have hs := M.potential_step b B s e P rate hr hex hb ha hc
      have hi := ih (M.covered_restrict hc (M.keep_subset b s e))
      rw [pay_cons]
      exact le_trans (add_le_add le_rfl hi) hs

theorem potential_upper
    (b : E → R) (s : Finset H) (P : List E)
    (m : ℕ) (hm : s.card ≤ m) :
    M.potential b s P ≤ harmonic m * pay M.price P := by
  induction P with
  | nil => simp
  | cons e es ih =>
      have hc := Finset.card_le_card (M.hit_subset b s e)
      have hh := harmonic_mono (le_trans hc hm)
      have hx := mul_le_mul_of_nonneg_left hh (M.price_nonneg e)
      rw [potential_cons, pay_cons]
      linarith only [hx, ih]

theorem greedy_harmonic
    {b : E → R} {B : ℚ} {s : Finset H} {G : List E}
    (hg : M.Greedy b B s G)
    (P : List E) (ha : M.Affordable B P)
    (hc : M.Covered b s P)
    (m : ℕ) (hm : s.card ≤ m) :
    pay M.price G ≤ harmonic m * pay M.price P :=
  le_trans (M.greedy_potential hg P ha hc)
    (M.potential_upper b s P m hm)

def obstacles (U : Finset H) (j : J) : Finset H :=
  U.filter (fun h => ¬ M.region j h)

def Blocked (b : E → R) (U : Finset H) (B : ℚ) (m : ℕ) : Prop :=
  ∀ j,
    (∃ P, M.Affordable B P ∧ M.Covered b (M.obstacles U j) P) →
    ∃ G, M.Greedy b B (M.obstacles U j) G ∧
      harmonic m * B < pay M.price G

theorem blocked_no_cover
    {b : E → R} {U : Finset H} {B : ℚ} {m : ℕ}
    (hm : U.card ≤ m)
    (hn : M.Blocked b U B m) :
    M.NoCheapCover b U B := by
  intro P hp j hj
  have ha : M.Affordable B P := by
    intro e he
    exact le_trans (pay_mem M.price M.price_nonneg he) hp
  have hc : M.Covered b (M.obstacles U j) P := by
    intro h hh
    obtain ⟨hu, hnot⟩ := Finset.mem_filter.mp hh
    by_contra hbad
    apply hnot
    apply hj h
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    intro e he
    by_contra hne
    exact hbad ⟨e, he, hne⟩
  obtain ⟨G, hg, hlarge⟩ := hn j ⟨P, ha, hc⟩
  have hcard : (M.obstacles U j).card ≤ m := by
    apply le_trans _ hm
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hgreedy := M.greedy_harmonic hg P ha hc m hcard
  have hmul := mul_le_mul_of_nonneg_left hp (harmonic_nonneg m)
  exact (not_lt_of_ge (le_trans hgreedy hmul)) hlarge

/- ================================================================
   6. Weighted stem, parking and density
   ================================================================ -/

def tail (t : DecisionTree E R J) (U : Finset H) (B : ℚ) : ℚ :=
  amount M.weight (U.filter (fun h => B < M.path t h))

def gain (b : E → R) (s : Finset H) (e : E) : ℚ :=
  amount M.weight (M.hit b s e)

theorem gain_nonneg (b : E → R) (s : Finset H) (e : E) :
    0 ≤ M.gain b s e :=
  amount_nonneg M.weight M.weight_nonneg _

theorem weighted_cover_bound [Nonempty J]
    (b : E → R) (t : DecisionTree E R J)
    (U s : Finset H) (B : ℚ)
    (hs : s ⊆ U) (hB : 0 ≤ B)
    (ht : M.Valid t U)
    (hn : M.NoCheapCover b U B) :
    amount M.weight s - M.tail t U B ≤
      pay (M.gain b s) (M.stem b t B) := by
  have hcert := M.stem_certificate b t U B hB ht hn
  have hsub :
      M.survivors b s (M.stem b t B) ⊆
      U.filter (fun h => B < M.path t h) := by
    intro h hh
    obtain ⟨hh₁, hh₂⟩ := Finset.mem_filter.mp hh
    have hu := hs hh₁
    exact Finset.mem_filter.mpr
      ⟨hu, hcert.2.2 h (Finset.mem_filter.mpr ⟨hu, hh₂⟩)⟩
  have hu := M.union_bound b M.weight M.weight_nonneg
    (M.stem b t B) s _ hsub
  change amount M.weight s ≤
    pay (M.gain b s) (M.stem b t B) + M.tail t U B at hu
  linarith only [hu]

theorem park_tail [Nonempty J]
    (b : E → R) (t : DecisionTree E R J)
    (U s : Finset H) (B : ℚ)
    (hs : s ⊆ U) (hB : 0 ≤ B)
    (ht : M.Valid t U)
    (hn : M.NoCheapCover b U B)
    (hz : ∀ e, M.price e ≤ B → M.gain b s e = 0) :
    amount M.weight s ≤ M.tail t U B := by
  have hb := M.stem_budget b t B hB
  have hw := M.weighted_cover_bound b t U s B hs hB ht hn
  have zero_pay :
      ∀ L : List E, pay M.price L ≤ B → pay (M.gain b s) L = 0 := by
    intro L
    induction L with
    | nil =>
        intro _
        rfl
    | cons e es ih =>
        intro hL
        have he := M.price_nonneg e
        have hr := pay_nonneg M.price M.price_nonneg es
        rw [pay_cons] at hL ⊢
        have heB : M.price e ≤ B := by linarith
        have hes : pay M.price es ≤ B := by linarith
        rw [hz e heB, ih hes, add_zero]
  rw [zero_pay _ hb] at hw
  linarith only [hw]

theorem weighted_density [Nonempty J]
    (b : E → R) (t : DecisionTree E R J)
    (U s : Finset H) (B : ℚ) (e : E)
    (hs : s ⊆ U) (hB : 0 ≤ B)
    (ht : M.Valid t U)
    (hn : M.NoCheapCover b U B)
    (hbest : ∀ f, M.price f ≤ B →
      M.price e * M.gain b s f ≤ M.gain b s e * M.price f) :
    M.price e * (amount M.weight s - M.tail t U B) ≤
      B * M.gain b s e := by
  let P := M.stem b t B
  have hp : pay M.price P ≤ B := M.stem_budget b t B hB
  have hw := M.weighted_cover_bound b t U s B hs hB ht hn
  have h₁ := mul_le_mul_of_nonneg_left hw (M.price_nonneg e)
  have h₂ := pay_linear (M.gain b s) M.price P
    (M.price e) (M.gain b s e)
    (fun f hf => hbest f
      (le_trans (pay_mem M.price M.price_nonneg hf) hp))
  have h₃ := mul_le_mul_of_nonneg_left hp (M.gain_nonneg b s e)
  change M.price e * (amount M.weight s - M.tail t U B) ≤
    M.price e * pay (M.gain b s) P at h₁
  rw [mul_comm B]
  exact le_trans h₁ (le_trans h₂ h₃)

end Model

/- ================================================================
   7. Active-round algebra
   ================================================================ -/

theorem progress_iff (a u x : ℚ) :
    a - u ≥ 4 * (u - x) ↔ 5 * u ≤ a + 4 * x := by
  constructor <;> intro h <;> linarith

inductive DensityTrace (B x : ℚ) : ℚ → ℚ → ℚ → Prop where
  | nil (a : ℚ) : DensityTrace B x a a 0
  | step (a y z c q : ℚ)
      (hc : 0 ≤ c)
      (hmono : y ≤ a)
      (hd : c * (a - x) ≤ B * (a - y))
      (rest : DensityTrace B x y z q) :
      DensityTrace B x a z (c + q)

theorem trace_mono
    {B x a u q : ℚ} (h : DensityTrace B x a u q) :
    u ≤ a := by
  induction h with
  | nil => exact le_rfl
  | step a y z c q hc hm hd rest ih =>
      exact le_trans ih hm

theorem trace_density
    {B x a u q : ℚ} (h : DensityTrace B x a u q) :
    q * (u - x) ≤ B * (a - u) := by
  induction h with
  | nil => simp
  | step a y z c q hc hm hd rest ih =>
      have hz := le_trans (trace_mono rest) hm
      have hp := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hz x) hc
      linarith only [hp, hd, ih]

theorem active_progress
    {B x a u q : ℚ}
    (hB : 0 < B)
    (h : DensityTrace B x a u q)
    (stop : 4 * B ≤ q ∨ u ≤ x) :
    5 * u ≤ a + 4 * x := by
  have hm := trace_mono h
  by_cases hx : u ≤ x
  · linarith
  · have hq := stop.resolve_right hx
    have hd := trace_density h
    have hpos : 0 ≤ u - x := by linarith
    have hp := mul_le_mul_of_nonneg_right hq hpos
    have ht : B * (5 * u) ≤ B * (a + 4 * x) := by
      linarith only [hd, hp]
    exact le_of_mul_le_mul_left ht hB

theorem active_cost
    {B q h : ℚ}
    (hB : 0 ≤ B)
    (hc : q ≤ h * B ∨ q ≤ 5 * B) :
    q ≤ max 5 h * B := by
  rcases hc with hc | hc
  · exact le_trans hc
      (mul_le_mul_of_nonneg_right (le_max_right 5 h) hB)
  · exact le_trans hc
      (mul_le_mul_of_nonneg_right (le_max_left 5 h) hB)

theorem threshold_overshoot
    {B before last : ℚ}
    (hbefore : before < 4 * B)
    (hlast : last ≤ B) :
    before + last < 5 * B := by
  linarith

/- ================================================================
   8. Exact restart on half-open constant-price intervals
   ================================================================ -/

structure Band where
  lo : ℚ
  hi : Option ℚ
  trigger : ℚ

def Band.before (d : Band) (z : ℚ) : Prop :=
  match d.hi with
  | none => True
  | some r => z < r

def Band.active (d : Band) (z : ℚ) : Prop :=
  d.lo ≤ z ∧ d.before z ∧ d.trigger ≤ z

def Band.candidate (d : Band) : ℚ :=
  max d.lo d.trigger

def Band.usable (d : Band) : Prop :=
  d.before d.candidate

theorem Band.before_mono
    (d : Band) {x y : ℚ} (hxy : x ≤ y)
    (hy : d.before y) : d.before x := by
  cases h : d.hi with
  | none => simp [Band.before, h]
  | some r =>
      simp [Band.before, h] at hy ⊢
      exact lt_of_le_of_lt hxy hy

theorem Band.candidate_le
    (d : Band) {z : ℚ} (hz : d.active z) :
    d.candidate ≤ z :=
  max_le hz.1 hz.2.2

theorem Band.candidate_active
    (d : Band) (hu : d.usable) :
    d.active d.candidate :=
  ⟨le_max_left _ _, hu, le_max_right _ _⟩

theorem restart_exact
    (A : Finset Band)
    (hex : ∃ d ∈ A, ∃ z, d.active z) :
    ∃ beta : ℚ,
      (∃ d ∈ A, d.active beta) ∧
      (∀ z, (∃ d ∈ A, d.active z) → beta ≤ z) ∧
      (∀ z, z < beta → ¬ ∃ d ∈ A, d.active z) := by
  let K := A.filter Band.usable
  have hk : K.Nonempty := by
    obtain ⟨d, hd, z, hz⟩ := hex
    exact ⟨d, Finset.mem_filter.mpr
      ⟨hd, d.before_mono (d.candidate_le hz) hz.2.1⟩⟩
  obtain ⟨d, hd, hmin⟩ :=
    Finset.exists_min_image K Band.candidate hk
  obtain ⟨hda, hdu⟩ := Finset.mem_filter.mp hd
  have hleast :
      ∀ z, (∃ f ∈ A, f.active z) → d.candidate ≤ z := by
    rintro z ⟨f, hf, hfa⟩
    have hle := f.candidate_le hfa
    have hfK : f ∈ K :=
      Finset.mem_filter.mpr
        ⟨hf, f.before_mono hle hfa.2.1⟩
    exact le_trans (hmin f hfK) hle
  refine ⟨d.candidate, ⟨d, hda, d.candidate_active hdu⟩,
    hleast, ?_⟩
  intro z hz ha
  exact (not_le_of_gt hz) (hleast z ha)

/- ================================================================
   9. Finite strict and non-strict tails
   ================================================================ -/

structure Profile (H : Type) where
  support : Finset H
  w : H → ℚ
  c : H → ℚ
  w_nonneg : ∀ h, 0 ≤ w h
  c_nonneg : ∀ h, 0 ≤ c h

namespace Profile

variable (P : Profile H)

def total : ℚ :=
  ∑ h ∈ P.support, P.w h * P.c h

def strictTail (B : ℚ) : ℚ :=
  ∑ h ∈ P.support, if B < P.c h then P.w h else 0

def closedTail (B : ℚ) : ℚ :=
  ∑ h ∈ P.support, if B ≤ P.c h then P.w h else 0

def cap (B : ℚ) : ℚ :=
  ∑ h ∈ P.support, P.w h * min (P.c h) B

theorem total_nonneg : 0 ≤ P.total := by
  unfold total
  exact Finset.sum_nonneg
    (fun h _ => mul_nonneg (P.w_nonneg h) (P.c_nonneg h))

theorem strict_nonneg (B : ℚ) : 0 ≤ P.strictTail B := by
  unfold strictTail
  apply Finset.sum_nonneg
  intro h _
  split
  · exact P.w_nonneg h
  · exact le_rfl

theorem strict_le_closed (B : ℚ) :
    P.strictTail B ≤ P.closedTail B := by
  unfold strictTail closedTail
  apply Finset.sum_le_sum
  intro h _
  by_cases hx : B < P.c h
  · simp [hx, hx.le]
  · rw [ite_eq_right hx]
    split
    · exact P.w_nonneg h
    · exact le_rfl

theorem cap_zero : P.cap 0 = 0 := by
  unfold cap
  apply Finset.sum_eq_zero
  intro h _
  rw [min_eq_right (P.c_nonneg h), mul_zero]

theorem cap_le_total (B : ℚ) : P.cap B ≤ P.total := by
  unfold cap total
  apply Finset.sum_le_sum
  intro h _
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (P.w_nonneg h)

theorem left_gap (s : Finset H) (a B : ℚ) (ha : a < B) :
    ∃ z : ℚ, a ≤ z ∧ z < B ∧
      ∀ h ∈ s, z < P.c h → B ≤ P.c h := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨a, le_rfl, ha, by simp⟩
  | @insert h s hnot ih =>
      obtain ⟨z, haz, hzb, hgap⟩ := ih
      by_cases hc : P.c h < B
      · refine ⟨max z (P.c h), le_trans haz (le_max_left _ _),
          max_lt_iff.mpr ⟨hzb, hc⟩, ?_⟩
        intro k hk hcost
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (not_lt_of_ge (le_max_right _ _) hcost).elim
        · exact hgap k hk
            (lt_of_le_of_lt (le_max_left _ _) hcost)
      · refine ⟨z, haz, hzb, ?_⟩
        intro k hk hcost
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_of_not_gt hc
        · exact hgap k hk hcost

theorem parking_endpoint
    {a B u : ℚ}
    (hab : a < B)
    (hp : ∀ z, a ≤ z → z < B → u ≤ P.strictTail z) :
    u ≤ P.closedTail B := by
  obtain ⟨z, haz, hzb, hgap⟩ := P.left_gap P.support a B hab
  apply le_trans (hp z haz hzb)
  unfold strictTail closedTail
  apply Finset.sum_le_sum
  intro h hh
  by_cases hc : z < P.c h
  · have hb := hgap h hh hc
    simp [hc, hb]
  · rw [ite_eq_right hc]
    split
    · exact P.w_nonneg h
    · exact le_rfl

/- ================================================================
   10. Discrete capped-cost charging
   ================================================================ -/

theorem point_charge
    (a B c : ℚ) (ha : 0 ≤ a) (hd : 2 * a ≤ B) :
    a * (if B < c then (1 : ℚ) else 0) +
      (B - 2 * a) * (if B ≤ c then (1 : ℚ) else 0) ≤
    min c B - min c a := by
  have hab : a ≤ B := by linarith
  rcases lt_trichotomy c B with hc | hc | hc
  · have hn : ¬ B < c := by linarith
    have hn' : ¬ B ≤ c := by linarith
    rw [ite_eq_right hn, ite_eq_right hn', min_eq_left hc.le]
    have hm := min_le_left c a
    linarith
  · subst c
    rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, min_self,
      min_eq_right hab]
    linarith
  · have hac : a ≤ c := le_trans hab hc.le
    rw [ite_eq_left hc, ite_eq_left hc.le, min_eq_right hc.le,
      min_eq_right hac]
    linarith

theorem cap_charge
    (a B : ℚ) (ha : 0 ≤ a) (hd : 2 * a ≤ B) :
    a * P.strictTail B + (B - 2 * a) * P.closedTail B ≤
      P.cap B - P.cap a := by
  unfold strictTail closedTail cap
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro h _
  have hx := point_charge a B (P.c h) ha hd
  have hw := mul_le_mul_of_nonneg_left hx (P.w_nonneg h)
  by_cases h₁ : B < P.c h
  · simp only [ite_eq_left h₁, ite_eq_left h₁.le] at hw ⊢
    linarith only [hw]
  · by_cases h₂ : B ≤ P.c h
    · simp only [ite_eq_right h₁, ite_eq_left h₂] at hw ⊢
      linarith only [hw]
    · simp only [ite_eq_right h₁, ite_eq_right h₂] at hw ⊢
      linarith only [hw]

theorem epoch_step
    (a B u w : ℚ)
    (ha : 0 ≤ a)
    (hd : 2 * a ≤ B)
    (hm : w ≤ u)
    (hp : 5 * w ≤ u + 4 * P.strictTail B)
    (park : ∀ z, 2 * a ≤ z → z < B → u ≤ P.strictTail z) :
    3 * (B * u) + 3 * ((B - 2 * a) * u) + 10 * B * w ≤
      16 * (P.cap B - P.cap a) + 10 * a * u := by
  let v := min u (P.strictTail B)
  have hvu : v ≤ u := min_le_left _ _
  have hvx : v ≤ P.strictTail B := min_le_right _ _
  have hprog : 5 * w ≤ u + 4 * v := by
    dsimp [v]
    rcases le_total u (P.strictTail B) with hh | hh
    · rw [min_eq_left hh]
      linarith
    · rw [min_eq_right hh]
      exact hp
  have hB : 0 ≤ B := by linarith
  have hdelta : 0 ≤ B - 2 * a := by linarith
  have hpark :
      (B - 2 * a) * u ≤ (B - 2 * a) * P.closedTail B := by
    rcases eq_or_lt_of_le hd with heq | hlt
    · have hz : B - 2 * a = 0 := by linarith
      simp [hz]
    · exact mul_le_mul_of_nonneg_left
        (P.parking_endpoint hlt park) hdelta
  have hcharge := P.cap_charge a B ha hd
  have h₁ := mul_le_mul_of_nonneg_left hvx ha
  have h₂ := mul_le_mul_of_nonneg_left hvu hdelta
  have h₃ := mul_le_mul_of_nonneg_left hprog hB
  linarith only [hpark, hcharge, h₁, h₂, h₃]

/- ================================================================
   11. Whole finite sequences of SAFE epochs
   ================================================================ -/

inductive Epochs (P : Profile H) : ℚ → ℚ → ℚ → ℚ → Prop where
  | stop (a u : ℚ) : Epochs P a u 0 0
  | next (a B u w S D : ℚ)
      (doubling : 2 * a ≤ B)
      (out_nonneg : 0 ≤ w)
      (decrease : w ≤ u)
      (progress : 5 * w ≤ u + 4 * P.strictTail B)
      (parking : ∀ z, 2 * a ≤ z → z < B → u ≤ P.strictTail z)
      (rest : Epochs P B w S D) :
      Epochs P a u (B * u + S) ((B - 2 * a) * u + D)

theorem epochs_nonneg
    {a u S D : ℚ}
    (h : Epochs P a u S D)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    0 ≤ S ∧ 0 ≤ D := by
  induction h with
  | stop =>
      exact ⟨le_rfl, le_rfl⟩
  | next a B u w S D hd hw hm hp hpark rest ih =>
      have hB : 0 ≤ B := by linarith
      obtain ⟨hS, hD⟩ := ih hB hw
      have hdelta : 0 ≤ B - 2 * a := sub_nonneg.mpr hd
      exact ⟨add_nonneg (mul_nonneg hB hu) hS,
        add_nonneg (mul_nonneg hdelta hu) hD⟩

theorem epochs_potential
    {a u S D : ℚ}
    (h : Epochs P a u S D)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    3 * S + 3 * D ≤
      16 * (P.total - P.cap a) + 10 * a * u := by
  induction h with
  | stop a u =>
      have hc := P.cap_le_total a
      have hmul := mul_nonneg ha hu
      linarith
  | next a B u w S D hd hw hm hp hpark rest ih =>
      have hB : 0 ≤ B := by linarith
      have hi := ih hB hw
      have hs := P.epoch_step a B u w ha hd hm hp hpark
      linarith only [hi, hs]

theorem budget_sum
    {u S D : ℚ}
    (h : Epochs P 0 u S D)
    (hu : 0 ≤ u) :
    3 * S + 3 * D ≤ 16 * P.total := by
  have hp := P.epochs_potential h le_rfl hu
  rw [P.cap_zero] at hp
  linarith

theorem budget_sum_16_div_3
    {u S D : ℚ}
    (h : Epochs P 0 u S D)
    (hu : 0 ≤ u) :
    S ≤ (16 / 3 : ℚ) * P.total - D := by
  have hb := P.budget_sum h hu
  linarith

theorem budget_sum_seven
    {u S D : ℚ}
    (h : Epochs P 0 u S D)
    (hu : 0 ≤ u) :
    S ≤ 7 * P.total := by
  have hb := P.budget_sum h hu
  have hd := (P.epochs_nonneg h le_rfl hu).2
  have ht := P.total_nonneg
  linarith

theorem phase_bound
    {u S D q K : ℚ}
    (h : Epochs P 0 u S D)
    (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hq : q ≤ K * S) :
    3 * q ≤ 16 * K * P.total := by
  have hb := P.budget_sum h hu
  have hd := (P.epochs_nonneg h le_rfl hu).2
  have hx : 3 * S ≤ 16 * P.total := by linarith
  have hm := mul_le_mul_of_nonneg_left hx hK
  linarith only [hq, hm]

end Profile

/- ================================================================
   12. Unnormalised comparison costs on disjoint subproblems
   ================================================================ -/

theorem disjoint_accounting
    {I : Type}
    (A : Finset I) (U : Finset H)
    (W : I → Finset H)
    (f : H → ℚ) (hf : ∀ h, 0 ≤ f h)
    (hsub : ∀ i ∈ A, W i ⊆ U)
    (hdis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (W i) (W j)) :
    (∑ i ∈ A, ∑ h ∈ W i, f h) ≤ ∑ h ∈ U, f h := by
  induction A using Finset.induction_on generalizing U with
  | empty =>
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun h _ => hf h)
  | @insert i A hi ih =>
      have hiU : W i ⊆ U := hsub i (by simp)
      have hrest : ∀ j ∈ A, W j ⊆ U \ W i := by
        intro j hj h hh
        have hjU := hsub j (by simp [hj]) hh
        have hne : j ≠ i := by
          intro he
          subst j
          exact hi hj
        have hd := hdis j (by simp [hj]) i (by simp) hne
        exact Finset.mem_sdiff.mpr
          ⟨hjU, fun hx => Finset.disjoint_left.mp hd hh hx⟩
      have hrdis : ∀ j ∈ A, ∀ k ∈ A, j ≠ k →
          Disjoint (W j) (W k) := by
        intro j hj k hk hne
        exact hdis j (by simp [hj]) k (by simp [hk]) hne
      have hr := ih (U \ W i) hrest hrdis
      have hs :
          (∑ h ∈ U \ W i, f h) + (∑ h ∈ W i, f h) =
            ∑ h ∈ U, f h :=
        Finset.sum_sdiff hiU
      rw [Finset.sum_insert hi]
      linarith only [hr, hs]

theorem depth_from_halving
    {s n k : ℕ}
    (hs : 2 * s ≤ n)
    (hn : n < 2 ^ (k + 1)) :
    s < 2 ^ k := by
  rw [pow_succ] at hn
  omega

theorem active_round_count
    {n k : ℕ}
    (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ n)
    (hdrop : ∀ i, i < k → sizes (i + 1) < sizes i) :
    k ≤ n := by
  have aux : ∀ i, i ≤ k → sizes i + i ≤ n := by
    intro i
    induction i with
    | zero =>
        intro _
        simpa using hstart
    | succ i ih =>
        intro hi
        have hp := ih (by omega)
        have hd := hdrop i (by omega)
        omega
  have h := aux k le_rfl
  omega

/- ================================================================
   13. Phase certificates and global composition
   ================================================================ -/

def factor (m : ℕ) : ℚ := max 5 (harmonic m)

theorem factor_nonneg (m : ℕ) : 0 ≤ factor m := by
  exact le_trans (by norm_num : (0 : ℚ) ≤ 5) (le_max_left _ _)

namespace Model

variable (M : Model H E R J)

def profile (t : DecisionTree E R J) (U : Finset H) : Profile H where
  support := U
  w := M.weight
  c := M.path t
  w_nonneg := M.weight_nonneg
  c_nonneg := M.path_nonneg t

theorem profile_total (t : DecisionTree E R J) (U : Finset H) :
    (M.profile t U).total = M.cost t U := rfl

theorem profile_tail (t : DecisionTree E R J)
    (U : Finset H) (B : ℚ) :
    (M.profile t U).strictTail B = M.tail t U B := by
  simp only [profile, Profile.strictTail, tail, amount,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : B < M.path t h
  · simp [hp]
  · simp [hp]

structure PhaseCertificate
    (t : DecisionTree E R J) (U : Finset H)
    (m : ℕ) (q : ℚ) where
  incoming : ℚ
  S : ℚ
  D : ℚ
  incoming_nonneg : 0 ≤ incoming
  epochs : Profile.Epochs (M.profile t U) 0 incoming S D
  price_accounting : q ≤ factor m * S

theorem certified_phase
    {t : DecisionTree E R J} {U : Finset H}
    {m : ℕ} {q : ℚ}
    (z : M.PhaseCertificate t U m q) :
    3 * q ≤ 16 * factor m * M.cost t U := by
  exact (M.profile t U).phase_bound z.epochs
    z.incoming_nonneg (factor_nonneg m) z.price_accounting

structure LevelCertificate
    (t : DecisionTree E R J) (U : Finset H)
    (m : ℕ) where
  n : ℕ
  sets : Fin n → Finset H
  q : Fin n → ℚ
  sub : ∀ i, sets i ⊆ U
  disjoint : ∀ i j, i ≠ j → Disjoint (sets i) (sets j)
  phases : ∀ i, M.PhaseCertificate t (sets i) m (q i)

def levelCost
    {t : DecisionTree E R J} {U : Finset H} {m : ℕ}
    (L : M.LevelCertificate t U m) : ℚ :=
  ∑ i, L.q i

theorem level_bound
    {t : DecisionTree E R J} {U : Finset H} {m : ℕ}
    (L : M.LevelCertificate t U m) :
    3 * M.levelCost L ≤ 16 * factor m * M.cost t U := by
  have hlocal :
      (∑ i, 3 * L.q i) ≤
      ∑ i, 16 * factor m * M.cost t (L.sets i) := by
    apply Finset.sum_le_sum
    intro i _
    exact M.certified_phase (L.phases i)
  have hcomp :
      (∑ i, M.cost t (L.sets i)) ≤ M.cost t U := by
    exact disjoint_accounting Finset.univ U L.sets
      (fun h => M.weight h * M.path t h)
      (fun h => mul_nonneg (M.weight_nonneg h) (M.path_nonneg t h))
      (fun i _ => L.sub i)
      (fun i _ j _ hij => L.disjoint i j hij)
  have hk : 0 ≤ 16 * factor m :=
    mul_nonneg (by norm_num) (factor_nonneg m)
  have hm := mul_le_mul_of_nonneg_left hcomp hk
  unfold levelCost
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hlocal
  exact le_trans hlocal hm

structure SAFEImplementation
    (U : Finset H) (m : ℕ) where
  tree : DecisionTree E R J
  leaf_sound : ∀ h ∈ U, M.region (M.answer tree h) h
  levels :
    ∀ t, M.Valid t U →
      Fin (Nat.log 2 m) → M.LevelCertificate t U m
  decomposition :
    ∀ t (ht : M.Valid t U),
      M.cost tree U ≤
        ∑ i : Fin (Nat.log 2 m), M.levelCost (levels t ht i)

theorem phase_and_global
    {U : Finset H} {m : ℕ}
    (A : M.SAFEImplementation U m)
    (t : DecisionTree E R J)
    (ht : M.Valid t U) :
    M.Valid A.tree U ∧
    3 * M.cost A.tree U ≤
      16 * factor m * (Nat.log 2 m : ℚ) * M.cost t U := by
  refine ⟨A.leaf_sound, ?_⟩
  have hsum :
      (∑ i : Fin (Nat.log 2 m), 3 * M.levelCost (A.levels t ht i)) ≤
      ∑ _i : Fin (Nat.log 2 m), 16 * factor m * M.cost t U := by
    apply Finset.sum_le_sum
    intro i _
    exact M.level_bound (A.levels t ht i)
  rw [← Finset.mul_sum] at hsum
  have hdec := mul_le_mul_of_nonneg_left
    (A.decomposition t ht) (by norm_num : (0 : ℚ) ≤ 3)
  have hconst :
      (∑ _i : Fin (Nat.log 2 m), 16 * factor m * M.cost t U) =
        16 * factor m * (Nat.log 2 m : ℚ) * M.cost t U := by
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hconst] at hsum
  exact le_trans hdec hsum

theorem original_global_bound
    {U : Finset H} {m : ℕ}
    (A : M.SAFEImplementation U m)
    (t : DecisionTree E R J)
    (ht : M.Valid t U) :
    M.cost A.tree U ≤
      7 * (5 + harmonic m) * (Nat.log 2 m : ℚ) * M.cost t U := by
  have h := (M.phase_and_global A t ht).2
  have hh := harmonic_nonneg m
  have hf : factor m ≤ 5 + harmonic m := by
    unfold factor
    exact max_le (by linarith) (by linarith)
  have hc := M.cost_nonneg t U
  have hl : 0 ≤ (Nat.log 2 m : ℚ) := by positivity
  have hk : 16 * factor m ≤ 21 * (5 + harmonic m) := by
    linarith
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk hl) hc
  linarith only [h, hm]

end Model

/- ================================================================
   14. TwoBlocker
   ================================================================ -/

namespace TwoBlocker

inductive World (I : Type) where
  | A
  | B
  | ordinary (i : I)

inductive Test (I : Type) where
  | testA
  | testB
  | privateTest (i : I)

inductive Region (I : Type) where
  | common
  | singletonB
  | pair (i : I)

variable {I : Type}

def outcome [DecidableEq I] : Test I → World I → Bool
  | .testA, .A => true
  | .testA, _ => false
  | .testB, .B => true
  | .testB, _ => false
  | .privateTest _, .A => true
  | .privateTest _, .B => false
  | .privateTest i, .ordinary j => decide (j = i)

def inRegion : Region I → World I → Prop
  | .common, .ordinary _ => True
  | .common, _ => False
  | .singletonB, .B => True
  | .singletonB, _ => False
  | .pair _, .A => True
  | .pair i, .ordinary j => j = i
  | .pair _, .B => False

def price : Test I → ℚ
  | .testA => 1
  | .testB => 1
  | .privateTest _ => 3 / 2

def weight : World I → ℚ
  | .A => 0
  | .B => 0
  | .ordinary _ => 1

def instanceM [DecidableEq I] :
    Model (World I) (Test I) Bool (Region I) where
  eval := outcome
  region := inRegion
  price := price
  weight := weight
  price_nonneg := by
    intro e
    cases e <;> norm_num [price]
  weight_nonneg := by
    intro h
    cases h <;> norm_num [weight]

abbrev Tree (I : Type) :=
  DecisionTree (Test I) Bool (Region I)

inductive Restricted : Tree I → Prop where
  | leaf (j : Region I) : Restricted (.leaf j)
  | node (i : I) (k : Bool → Tree I)
      (children : ∀ r, Restricted (k r)) :
      Restricted (.node (.privateTest i) k)

theorem no_B_ordinary (j : Region I) (i : I) :
    ¬ (inRegion j .B ∧ inRegion j (.ordinary i)) := by
  cases j <;> simp [inRegion]

theorem no_A_two
    (j : Region I) {i k : I} (hne : i ≠ k) :
    ¬ (inRegion j .A ∧ inRegion j (.ordinary i) ∧
      inRegion j (.ordinary k)) := by
  cases j with
  | common => simp [inRegion]
  | singletonB => simp [inRegion]
  | pair l =>
      simp only [inRegion, true_and]
      rintro ⟨hi, hk⟩
      exact hne (hi.trans hk.symm)

theorem price_at_least_one (e : Test I) :
    1 ≤ price e := by
  cases e <;> norm_num [price]

theorem two_tests_too_expensive
    (e f : Test I) (L : List (Test I)) :
    (3 / 2 : ℚ) < pay price (e :: f :: L) := by
  have he := price_at_least_one e
  have hf := price_at_least_one f
  have hl := pay_nonneg price
    (fun g => le_trans (by norm_num : (0 : ℚ) ≤ 1)
      (price_at_least_one g)) L
  simp only [pay_cons]
  linarith

def coordinated (i₀ : I) : Tree I :=
  .node .testA (fun r =>
    if r then .leaf (.pair i₀)
    else .node .testB (fun q =>
      if q then .leaf .singletonB
      else .leaf .common))

variable [DecidableEq I]

def good (t : Tree I) (h : World I) : Prop :=
  inRegion ((instanceM (I := I)).answer t h) h

def expense (t : Tree I) (h : World I) : ℚ :=
  (instanceM (I := I)).path t h

def ordinaryCost (t : Tree I) (s : Finset I) : ℚ :=
  ∑ i ∈ s, expense t (.ordinary i)

def StrictValid (t : Tree I) : Prop :=
  ∀ h, good t h

@[simp] theorem good_leaf (j : Region I) (h : World I) :
    good (.leaf j) h ↔ inRegion j h := by
  unfold good
  rw [Model.answer_leaf]

@[simp] theorem expense_leaf (j : Region I) (h : World I) :
    expense (.leaf j) h = 0 := by
  unfold expense
  rw [Model.path_leaf]

theorem expense_nonneg (t : Tree I) (h : World I) :
    0 ≤ expense t h :=
  (instanceM (I := I)).path_nonneg t h

theorem expense_node
    (e : Test I) (k : Bool → Tree I) (h : World I) :
    expense (.node e k) h = price e + expense (k (outcome e h)) h := by
  unfold expense
  exact (instanceM (I := I)).path_node e k h

theorem good_node
    (e : Test I) (k : Bool → Tree I) (h : World I) :
    good (.node e k) h ↔ good (k (outcome e h)) h := by
  exact Iff.rfl

theorem node_expense_at_least_one
    (e : Test I) (k : Bool → Tree I) (h : World I) :
    1 ≤ expense (.node e k) h := by
  rw [expense_node]
  exact le_trans (price_at_least_one e)
    (le_add_of_nonneg_right (expense_nonneg _ _))

theorem incompatible_forces_test
    (t : Tree I) (h k : World I)
    (hh : good t h) (hk : good t k)
    (hbad : ∀ j, ¬ (inRegion j h ∧ inRegion j k)) :
    ∀ x, 1 ≤ expense t x := by
  cases t with
  | leaf j =>
      have hh' : inRegion j h := (good_leaf j h).mp hh
      have hk' : inRegion j k := (good_leaf j k).mp hk
      exact (hbad j ⟨hh', hk'⟩).elim
  | node e branch =>
      exact node_expense_at_least_one e branch

theorem three_worlds_force_test
    (t : Tree I) {i k : I} (hne : i ≠ k)
    (ha : good t .A)
    (hi : good t (.ordinary i))
    (hk : good t (.ordinary k)) :
    ∀ x, 1 ≤ expense t x := by
  cases t with
  | leaf j =>
      have ha' : inRegion j .A :=
        (good_leaf j .A).mp ha
      have hi' : inRegion j (.ordinary i) :=
        (good_leaf j (.ordinary i)).mp hi
      have hk' : inRegion j (.ordinary k) :=
        (good_leaf j (.ordinary k)).mp hk
      exact (no_A_two j hne ⟨ha', hi', hk'⟩).elim
  | node e branch =>
      exact node_expense_at_least_one e branch

theorem coordinated_valid (i₀ : I) :
    StrictValid (coordinated i₀) := by
  intro h
  cases h <;> simp [coordinated, good_node, outcome, inRegion]

theorem coordinated_cost (i₀ : I) (s : Finset I) :
    ordinaryCost (coordinated i₀) s = 2 * (s.card : ℚ) := by
  have h : ∀ i : I, expense (coordinated i₀) (.ordinary i) = 2 := by
    intro i
    norm_num [coordinated, expense_node, outcome, price]
  unfold ordinaryCost
  simp only [h, Finset.sum_const, nsmul_eq_mul]
  ring

def SingleCertificate (e : Test I) (i : I) : Prop :=
  ∃ j : Region I, ∀ h : World I,
    outcome e h = outcome e (.ordinary i) → inRegion j h

theorem private_certificate (i : I) :
    SingleCertificate (.privateTest i) i := by
  refine ⟨.pair i, ?_⟩
  intro h
  cases h <;> simp [outcome, inRegion]

theorem unique_single_certificate
    {i k : I} (hik : i ≠ k)
    (e : Test I) (hc : SingleCertificate e i) :
    e = .privateTest i := by
  obtain ⟨j, hj⟩ := hc
  cases e with
  | testA =>
      have hb := hj .B (by simp [outcome])
      have hi := hj (.ordinary i) rfl
      exact (no_B_ordinary j i ⟨hb, hi⟩).elim
  | testB =>
      have ha := hj .A (by simp [outcome])
      have hi := hj (.ordinary i) rfl
      have hk := hj (.ordinary k) (by simp [outcome])
      exact (no_A_two j hik ⟨ha, hi, hk⟩).elim
  | privateTest l =>
      by_cases hil : i = l
      · subst l
        rfl
      · have hb := hj .B (by simp [outcome, hil])
        have hi := hj (.ordinary i) rfl
        exact (no_B_ordinary j i ⟨hb, hi⟩).elim

def IndividualCertificate (L : List (Test I)) (i : I) : Prop :=
  ∃ j : Region I, ∀ h : World I,
    (∀ e ∈ L, outcome e h = outcome e (.ordinary i)) →
    inRegion j h

theorem unique_minimum_certificate
    {i k : I} (hik : i ≠ k)
    (L : List (Test I))
    (hc : IndividualCertificate L i)
    (hp : pay price L ≤ 3 / 2) :
    L = [.privateTest i] := by
  cases L with
  | nil =>
      obtain ⟨j, hj⟩ := hc
      have hb := hj .B (by simp)
      have hi := hj (.ordinary i) (by simp)
      exact (no_B_ordinary j i ⟨hb, hi⟩).elim
  | cons e es =>
      cases es with
      | nil =>
          have hs : SingleCertificate e i := by
            obtain ⟨j, hj⟩ := hc
            refine ⟨j, ?_⟩
            intro h he
            apply hj h
            intro f hf
            have hfe : f = e := by simpa using hf
            subst f
            exact he
          rw [unique_single_certificate hik e hs]
      | cons f fs =>
          exact (not_lt_of_ge hp (two_tests_too_expensive e f fs)).elim

theorem private_lower_bound
    {t : Tree I}
    (hr : Restricted t)
    (s : Finset I)
    (hb : good t .B)
    (hs : ∀ i ∈ s, good t (.ordinary i)) :
    (3 / 4 : ℚ) * (s.card : ℚ) * ((s.card : ℚ) + 1) ≤
      ordinaryCost t s := by
  induction hr generalizing s with
  | leaf j =>
      have hem : s = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
        have hb' : inRegion j .B :=
          (good_leaf j .B).mp hb
        have hi' : inRegion j (.ordinary i) :=
          (good_leaf j (.ordinary i)).mp (hs i hi)
        exact no_B_ordinary j i ⟨hb', hi'⟩
      subst s
      simp [ordinaryCost]
  | node i k children ih =>
      have hb' : good (k false) .B := by
        simpa [good_node, outcome] using hb
      let r := s.erase i
      have hs' : ∀ j ∈ r, good (k false) (.ordinary j) := by
        intro j hj
        obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
        have hx := hs j hjs
        simpa [good_node, outcome, hne] using hx
      have hrec := ih false r hb' hs'
      have hprice :
          ordinaryCost (.node (.privateTest i) k) s ≥
            (3 / 2 : ℚ) * (s.card : ℚ) +
              ordinaryCost (k false) r := by
        have hsum :
            (∑ j ∈ s,
              expense (.node (.privateTest i) k) (.ordinary j)) =
            (∑ _j ∈ s, (3 / 2 : ℚ)) +
              ∑ j ∈ s,
                expense (k (outcome (.privateTest i) (.ordinary j)))
                  (.ordinary j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          exact expense_node (.privateTest i) k (.ordinary j)
        have hsub :
            (∑ j ∈ r, expense (k false) (.ordinary j)) ≤
            ∑ j ∈ s,
              expense (k (outcome (.privateTest i) (.ordinary j)))
                (.ordinary j) := by
          have heq :
              (∑ j ∈ r, expense (k false) (.ordinary j)) =
              ∑ j ∈ r,
                expense (k (outcome (.privateTest i) (.ordinary j)))
                  (.ordinary j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            simp [outcome, hne]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset i s)
            (fun j _ _ => expense_nonneg _ _)
        unfold ordinaryCost
        rw [hsum]
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith only [hsub]
      have hcard : s.card ≤ r.card + 1 := by
        dsimp [r]
        by_cases hi : i ∈ s
        · rw [Finset.card_erase_of_mem hi]
          omega
        · rw [Finset.erase_eq_of_notMem hi]
          omega
      have hcast : (s.card : ℚ) ≤ (r.card : ℚ) + 1 := by
        exact_mod_cast hcard
      have hnon : 0 ≤ (s.card : ℚ) := by positivity
      have hrnon : 0 ≤ (r.card : ℚ) := by positivity
      have hx : (s.card : ℚ) * ((s.card : ℚ) - 1) ≤
          (r.card : ℚ) * ((r.card : ℚ) + 1) := by
        have hprod := mul_nonneg
          (show 0 ≤ (r.card : ℚ) + 1 - (s.card : ℚ) by linarith)
          (show 0 ≤ (r.card : ℚ) + (s.card : ℚ) by linarith)
        linarith only [hprod]
      linarith only [hprice, hrec, hx]

theorem private_chain (s : Finset I) :
    ∃ t : Tree I,
      Restricted t ∧ good t .B ∧
      (∀ i ∈ s, good t (.ordinary i)) ∧
      (s.Nonempty → good t .A) ∧
      ordinaryCost t s =
        (3 / 4 : ℚ) * (s.card : ℚ) * ((s.card : ℚ) + 1) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.leaf .singletonB, .leaf _, ?_, ?_, ?_, ?_⟩
      · simp [inRegion]
      · simp
      · simp
      · simp [ordinaryCost]
  | @insert i s hi ih =>
      obtain ⟨t, hr, hb, hs, ha, hc⟩ := ih
      let k : Bool → Tree I :=
        fun b => if b then .leaf (.pair i) else t
      let q : Tree I := .node (.privateTest i) k
      have hri : Restricted q := by
        apply Restricted.node
        intro b
        cases b
        · exact hr
        · exact .leaf _
      have hbi : good q .B := by
        simpa [q, good_node, outcome, k] using hb
      have hsi : ∀ j ∈ insert i s, good q (.ordinary j) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [q, good_node, k, outcome, inRegion]
        · have hne : j ≠ i := by
            intro he
            subst j
            exact hi hj
          simpa [q, good_node, k, outcome, hne] using hs j hj
      have hai : good q .A := by
        simp [q, good_node, k, outcome, inRegion]
      refine ⟨q, hri, hbi, hsi, fun _ => hai, ?_⟩
      have hself : expense q (.ordinary i) = 3 / 2 := by
        simp [q, expense_node, outcome, price, k]
      have hrest :
          (∑ j ∈ s, expense q (.ordinary j)) =
            (s.card : ℚ) * (3 / 2) + ordinaryCost t s := by
        calc
          _ = ∑ j ∈ s, ((3 / 2 : ℚ) + expense t (.ordinary j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hne : j ≠ i := by
              intro he
              subst j
              exact hi hj
            simp [q, expense_node, outcome, price, k, hne]
          _ = _ := by
            simp only [ordinaryCost, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]
      unfold ordinaryCost
      rw [Finset.sum_insert hi, hself, hrest, hc,
        Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring

/- ================================================================
   15. The unrestricted optimum is two
   ================================================================ -/

theorem find_other
    (s : Finset I) (hn : 2 ≤ s.card) (i : I) :
    ∃ j ∈ s, j ≠ i := by
  by_contra h
  have hsub : s ⊆ {i} := by
    intro j hj
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact h ⟨j, hj, hne⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  omega

theorem unrestricted_lower
    (t : Tree I) (ht : StrictValid t)
    (s : Finset I) (hn : 2 ≤ s.card) :
    2 * (s.card : ℚ) ≤ ordinaryCost t s := by
  obtain ⟨i₀, hi₀⟩ :=
    Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j₀, hj₀, hne⟩ := find_other s hn i₀
  cases t with
  | leaf j =>
      have hb : inRegion j .B :=
        (good_leaf j .B).mp (ht .B)
      have hi : inRegion j (.ordinary i₀) :=
        (good_leaf j (.ordinary i₀)).mp (ht (.ordinary i₀))
      exact (no_B_ordinary j i₀ ⟨hb, hi⟩).elim
  | node e k =>
      cases e with
      | testA =>
          have hb : good (k false) .B := by
            simpa [good_node, outcome] using ht .B
          have hi : good (k false) (.ordinary i₀) := by
            simpa [good_node, outcome] using ht (.ordinary i₀)
          have htest := incompatible_forces_test
            (k false) .B (.ordinary i₀) hb hi
            (fun j => no_B_ordinary j i₀)
          have hsum :
              (∑ _i ∈ s, (2 : ℚ)) ≤
              ordinaryCost (.node .testA k) s := by
            unfold ordinaryCost
            apply Finset.sum_le_sum
            intro i _
            rw [expense_node]
            have hx := htest (.ordinary i)
            simp only [outcome, price]
            linarith only [hx]
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          rw [mul_comm 2]
          exact hsum
      | testB =>
          have ha : good (k false) .A := by
            simpa [good_node, outcome] using ht .A
          have hi : good (k false) (.ordinary i₀) := by
            simpa [good_node, outcome] using ht (.ordinary i₀)
          have hj : good (k false) (.ordinary j₀) := by
            simpa [good_node, outcome] using ht (.ordinary j₀)
          have htest : ∀ x, 1 ≤ expense (k false) x :=
            three_worlds_force_test (k false) hne.symm ha hi hj
          have hsum :
              (∑ _i ∈ s, (2 : ℚ)) ≤
              ordinaryCost (.node .testB k) s := by
            unfold ordinaryCost
            apply Finset.sum_le_sum
            intro i _
            rw [expense_node]
            have hx := htest (.ordinary i)
            simp only [outcome, price]
            linarith only [hx]
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          rw [mul_comm 2]
          exact hsum
      | privateTest i =>
          obtain ⟨j, hj, hji⟩ := find_other s hn i
          have hb : good (k false) .B := by
            simpa [good_node, outcome] using ht .B
          have ho : good (k false) (.ordinary j) := by
            simpa [good_node, outcome, hji] using ht (.ordinary j)
          have htest := incompatible_forces_test
            (k false) .B (.ordinary j) hb ho
            (fun l => no_B_ordinary l j)
          let f : I → ℚ := fun x =>
            expense (k (outcome (.privateTest i) (.ordinary x)))
              (.ordinary x)
          have hrem :
              ((s.erase i).card : ℚ) ≤ ∑ x ∈ s, f x := by
            have h₁ :
                (∑ _x ∈ s.erase i, (1 : ℚ)) ≤
                ∑ x ∈ s.erase i, f x := by
              apply Finset.sum_le_sum
              intro x hx
              have hxi := (Finset.mem_erase.mp hx).1
              simpa [f, outcome, hxi] using htest (.ordinary x)
            have h₂ :
                (∑ x ∈ s.erase i, f x) ≤ ∑ x ∈ s, f x :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset i s)
                (fun x _ _ => expense_nonneg _ _)
            simpa using le_trans h₁ h₂
          have hc : s.card ≤ (s.erase i).card + 1 := by
            by_cases hi : i ∈ s
            · rw [Finset.card_erase_of_mem hi]
              omega
            · rw [Finset.erase_eq_of_notMem hi]
              omega
          have hcc : (s.card : ℚ) ≤ ((s.erase i).card : ℚ) + 1 := by
            exact_mod_cast hc
          have hnn : (2 : ℚ) ≤ (s.card : ℚ) := by
            exact_mod_cast hn
          have heq :
              ordinaryCost (.node (.privateTest i) k) s =
              (s.card : ℚ) * (3 / 2) + ∑ x ∈ s, f x := by
            unfold ordinaryCost
            calc
              _ = ∑ x ∈ s, ((3 / 2 : ℚ) + f x) := by
                apply Finset.sum_congr rfl
                intro x _
                exact expense_node (.privateTest i) k (.ordinary x)
              _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_const,
                  nsmul_eq_mul]
          rw [heq]
          linarith only [hrem, hcc, hnn]

theorem two_blocker_separation
    (s : Finset I) (hn : 2 ≤ s.card)
    (i₀ : I)
    (t : Tree I) (hr : Restricted t) (ht : StrictValid t) :
    StrictValid (coordinated i₀) ∧
    ordinaryCost (coordinated i₀) s = 2 * (s.card : ℚ) ∧
    (∀ q : Tree I, StrictValid q →
      ordinaryCost (coordinated i₀) s ≤ ordinaryCost q s) ∧
    (3 / 8 : ℚ) * ((s.card : ℚ) + 1) *
        ordinaryCost (coordinated i₀) s ≤ ordinaryCost t s := by
  have hc := coordinated_cost i₀ s
  have hl := private_lower_bound hr s (ht .B)
    (fun i _ => ht (.ordinary i))
  refine ⟨coordinated_valid i₀, hc, ?_, ?_⟩
  · intro q hq
    rw [hc]
    exact unrestricted_lower q hq s hn
  · rw [hc]
    linarith only [hl]

theorem restricted_exact [Fintype I]
    (hn : 2 ≤ Fintype.card I) :
    ∃ t : Tree I,
      Restricted t ∧ StrictValid t ∧
      ordinaryCost t Finset.univ =
        (3 / 4 : ℚ) * (Fintype.card I : ℚ) *
          ((Fintype.card I : ℚ) + 1) := by
  obtain ⟨t, hr, hb, hs, ha, hc⟩ :=
    private_chain (Finset.univ : Finset I)
  have hne : (Finset.univ : Finset I).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ]
    omega
  refine ⟨t, hr, ?_, ?_⟩
  · intro h
    cases h with
    | A => exact ha hne
    | B => exact hb
    | ordinary i => exact hs i (Finset.mem_univ i)
  · simpa using hc

end TwoBlocker

/- ================================================================
   16. Small rational counterexample kernels
   ================================================================ -/

namespace Counterexamples

theorem recurrence_without_anchor :
    (5 : ℚ) * 0 ≤ 1 + 4 * 0 ∧
    (100 : ℚ) * 1 > 7 * 1 := by
  norm_num

theorem greedy_nonmonotone :
    (1 : ℚ) < 11 / 10 ∧
    (3 : ℚ) < 41 / 10 := by
  norm_num

theorem activity_nonmonotone :
    (3 : ℚ) ≤ (86021 / 27720) * 1 ∧
    (86021 / 27720 : ℚ) * (11 / 10) < 41 / 10 := by
  norm_num

theorem interval_filter_is_necessary :
    (7560 / 7129 : ℚ) > 103 / 100 ∧
    (7560 / 7129 : ℚ) < 50778 / 35645 := by
  norm_num

theorem union_of_minorities :
    11 > (13 : ℕ) / 2 := by
  norm_num

theorem weighted_action_is_necessary :
    ¬ ((5 : ℚ) * 1 ≤ 1 + 4 * (3 / 250000000)) := by
  norm_num

theorem short_restart_breaks_seven :
    (7 : ℚ) < 58299999703 / 6000000000 := by
  norm_num

theorem conditional_normalisation_fails :
    (1 : ℚ) + 1 > (1 / 2) * 1 + (1 / 2) * 1 := by
  norm_num

theorem grid_continuous_parking_fails :
    (9 : ℚ) ≤ 10 ∧ (10 : ℚ) < 16 ∧
    ¬ ((7 / 8 : ℚ) ≤ 0) := by
  norm_num

theorem stronger_constant :
    (16 / 3 : ℚ) < 7 := by
  norm_num

end Counterexamples

end DrdSgsd.Core
