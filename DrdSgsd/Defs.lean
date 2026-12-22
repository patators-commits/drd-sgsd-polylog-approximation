module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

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

end DrdSgsd
