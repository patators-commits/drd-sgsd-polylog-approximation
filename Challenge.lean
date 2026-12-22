module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Polylogarithmic Decision Region Determination (SGSD) and the Two-Blocker Lower Bound

Standalone statement surface formalizing key structural and approximation guarantees for
Decision Region Determination (DRD) without bounded region-overlap, test-arity, or minimum-prior
assumptions (companion preprint `doi:10.5281/zenodo.25430043`).
-/

namespace DrdSgsd

open scoped BigOperators Classical

inductive DecisionTree (E R J : Type) where
  | leaf : J → DecisionTree E R J
  | node : E → (R → DecisionTree E R J) → DecisionTree E R J

def pay {E : Type} (c : E → ℚ) : List E → ℚ
  | [] => 0
  | e :: es => c e + pay c es

def harmonic : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmonic n + 1 / ((n : ℚ) + 1)

noncomputable def treeAnswer {H E R J : Type} (eval : E → H → R) (t : DecisionTree E R J) : H → J :=
  DecisionTree.rec (motive := fun _ => H → J)
    (fun j _ => j)
    (fun e _ ih h => ih (eval e h) h)
    t

noncomputable def treePath {H E R J : Type} (eval : E → H → R) (price : E → ℚ) (t : DecisionTree E R J) : H → ℚ :=
  DecisionTree.rec (motive := fun _ => H → ℚ)
    (fun _ _ => 0)
    (fun e _ ih h => price e + ih (eval e h) h)
    t

def ValidTree {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (t : DecisionTree E R J) (U : Finset H) : Prop :=
  ∀ h ∈ U, region (treeAnswer eval t h) h

def AgreeOn {H E R : Type} (eval : E → H → R) (L : List E) (h k : H) : Prop :=
  ∀ e ∈ L, eval e h = eval e k

def FeasibleClasses {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (U : Finset H) (L : List E) : Prop :=
  ∀ h ∈ U, ∃ j : J, ∀ k ∈ U, AgreeOn eval L h k → region j k

def side {H E R : Type} [DecidableEq R] (eval : E → H → R) (U : Finset H) (e : E) (r : R) : Finset H :=
  U.filter (fun h => eval e h = r)

def keep {H E R : Type} [DecidableEq R] (eval : E → H → R) (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => eval e h = b e)

def hit {H E R : Type} [DecidableEq R] (eval : E → H → R) (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => eval e h ≠ b e)

def IsMajority {H E R : Type} [DecidableEq R] (eval : E → H → R) (U : Finset H) (b : E → R) : Prop :=
  ∀ e r, (side eval U e r).card ≤ (keep eval b U e).card

def survivors {H E R : Type} [DecidableEq R] (eval : E → H → R) (b : E → R)
    (U : Finset H) (L : List E) : Finset H :=
  U.filter (fun h => ∀ e ∈ L, eval e h = b e)

noncomputable def stem {E R J : Type} (price : E → ℚ) (b : E → R) : DecisionTree E R J → ℚ → List E
  | .leaf _, _ => []
  | .node e k, B =>
      if price e ≤ B then e :: stem price b (k (b e)) (B - price e) else []

def NoCheapCover {H E R J : Type} [DecidableEq R] (eval : E → H → R) (region : J → H → Prop)
    (price : E → ℚ) (b : E → R) (U : Finset H) (B : ℚ) : Prop :=
  ∀ L : List E, pay price L ≤ B →
    ∀ j : J, ¬ (∀ h ∈ survivors eval b U L, region j h)

def Covered {H E R : Type} (eval : E → H → R) (b : E → R) (s : Finset H) (L : List E) : Prop :=
  ∀ h ∈ s, ∃ e ∈ L, eval e h ≠ b e

def Affordable {E : Type} (price : E → ℚ) (B : ℚ) (L : List E) : Prop :=
  ∀ e ∈ L, price e ≤ B


/-- Exact equivalence between decision-tree feasibility on `U` and region compatibility
across all full-test equivalence classes. -/
theorem feasible_iff_classes {H E R J : Type} [Fintype E] [Nonempty J]
    (eval : E → H → R) (region : J → H → Prop) (U : Finset H) :
    (∃ t : DecisionTree E R J, ValidTree eval region t U) ↔
      FeasibleClasses eval region U (Finset.univ : Finset E).toList := by
  sorry

/-- Frozen-majority halving guarantee: every non-majority test outcome `r ≠ b e` retains at most
`⌊|U| / 2⌋` surviving hypotheses. -/
theorem side_half_of_majority {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (U : Finset H) (b : E → R)
    (hb : IsMajority eval U b) (e : E) (r : R) (hr : r ≠ b e) :
    (side eval U e r).card ≤ U.card / 2 := by
  sorry

/-- **Stem-Certificate Lemma**: if no test prefix of cost `≤ B` certifies a safe decision region
along `b`, then for every valid decision tree `t`, the survivors of its `B`-budget stem along `b`
form a nonempty uncertified witness set on which `t` spends strictly more than `B`. -/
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
  sorry

/-- **Weighted Chvátal Set-Cover Existence & Harmonic Approximation**: whenever an affordable
minority cover of `s` exists over a finite test set `E`, there exists an affordable cover `G`
whose cost is at most `H_m = ∑_{k=1}^m 1/k` times every `B`-affordable cover `P` (`|s| ≤ m`). -/
theorem chvatal_greedy_harmonic_cover {H E R : Type} [Fintype E] [DecidableEq R]
    (eval : E → H → R) (price : E → ℚ) (hprice : ∀ e, 0 ≤ price e)
    (b : E → R) (B : ℚ) (s : Finset H)
    (hex : ∃ P : List E, Affordable price B P ∧ Covered eval b s P) :
    ∃ G : List E,
      Covered eval b s G ∧
      ∀ (P : List E), Affordable price B P → Covered eval b s P →
        ∀ m : ℕ, s.card ≤ m → pay price G ≤ harmonic m * pay price P := by
  sorry

/-- **Two-Blocker Linear Separation (`Θ(m) · OPT`)**: for every finite index type `I` with
`2 ≤ |I|`, there exists a finite DRD instance `(H, E, Bool, J)` and a restricted single-blocker
decision-tree class `Restricted` such that the unrestricted optimal expected cost is `2 * |I|`,
every restricted valid tree costs at least `(3 / 4) * |I| * (|I| + 1)`, and a restricted valid
tree attains `(3 / 4) * |I| * (|I| + 1)` exactly. -/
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
  sorry

end DrdSgsd
