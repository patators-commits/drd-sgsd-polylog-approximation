module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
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

noncomputable def treeExpectedCost {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (weight : H → ℚ) (t : DecisionTree E R J) (U : Finset H) : ℚ :=
  ∑ h ∈ U, weight h * treePath eval price t h

def ValidTree {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (t : DecisionTree E R J) (U : Finset H) : Prop :=
  ∀ h ∈ U, region (treeAnswer eval t h) h

def side {H E R : Type} [DecidableEq R] (eval : E → H → R) (U : Finset H) (e : E) (r : R) : Finset H :=
  U.filter (fun h => eval e h = r)

def keep {H E R : Type} [DecidableEq R] (eval : E → H → R) (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => eval e h = b e)

def hit {H E R : Type} [DecidableEq R] (eval : E → H → R) (b : E → R) (U : Finset H) (e : E) : Finset H :=
  U.filter (fun h => eval e h ≠ b e)

noncomputable def obstacles {H J : Type} (region : J → H → Prop) (U : Finset H) (j : J) : Finset H :=
  U.filter (fun h => ¬ region j h)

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

/-- Explicit Chvátal weighted greedy minority-cover execution: at every step on nonempty `s`,
selects a `B`-affordable test `e` with `0 < |hit eval b s e|` minimizing `price f / |hit eval b s f|`
among all `B`-affordable tests `f`, and recurses on the surviving subset `keep eval b s e`. -/
inductive GreedyCover {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (price : E → ℚ) (b : E → R) (B : ℚ) : Finset H → List E → Prop where
  | done : GreedyCover eval price b B ∅ []
  | step (s : Finset H) (e : E) (L : List E) (rate : ℚ)
      (allowed : price e ≤ B)
      (positive : 0 < (hit eval b s e).card)
      (rate_nonneg : 0 ≤ rate)
      (rate_exact : rate * ((hit eval b s e).card : ℚ) = price e)
      (best : ∀ f, price f ≤ B → rate * ((hit eval b s f).card : ℚ) ≤ price f)
      (rest : GreedyCover eval price b B (keep eval b s e) L) :
      GreedyCover eval price b B s (e :: L)

def mass {H : Type} (weight : H → ℚ) (s : Finset H) : ℚ :=
  ∑ h ∈ s, weight h

noncomputable def strictPathTail {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (weight : H → ℚ) (t : DecisionTree E R J) (U : Finset H) (B : ℚ) : ℚ :=
  ∑ h ∈ U, if B < treePath eval price t h then weight h else 0

/-- Active-round density trace at budget `B` against tail mass `x`: records nonnegative step costs
whose marginal survivor-mass drop satisfies the maximum-density stem inequality. -/
inductive DensityTrace (B x : ℚ) : ℚ → ℚ → ℚ → Prop where
  | nil (a : ℚ) : DensityTrace B x a a 0
  | step (a y z c q : ℚ)
      (hc : 0 ≤ c)
      (hmono : y ≤ a)
      (hd : c * (a - x) ≤ B * (a - y))
      (rest : DensityTrace B x y z q) :
      DensityTrace B x a z (c + q)

/-- Budget-doubling epoch schedule (`2 * a ≤ B`) with `4/5` active-mass contraction and
pre-restart tail parking against a decision tree's path-cost profile. -/
inductive DoublingEpochs {H E R J : Type} (eval : E → H → R) (price : E → ℚ)
    (weight : H → ℚ) (t : DecisionTree E R J) (U : Finset H) : ℚ → ℚ → ℚ → ℚ → Prop where
  | stop (a u : ℚ) : DoublingEpochs eval price weight t U a u 0 0
  | next (a B u w S D : ℚ)
      (doubling : 2 * a ≤ B)
      (out_nonneg : 0 ≤ w)
      (decrease : w ≤ u)
      (progress : 5 * w ≤ u + 4 * strictPathTail eval price weight t U B)
      (parking : ∀ z, 2 * a ≤ z → z < B → u ≤ strictPathTail eval price weight t U z)
      (rest : DoublingEpochs eval price weight t U B w S D) :
      DoublingEpochs eval price weight t U a u (B * u + S) ((B - 2 * a) * u + D)

/-- Instance-independent single-blocker test criterion: test `e` individually certifies a valid
decision region `j` on the equivalence class of at least one target hypothesis `h ∈ U`. -/
def CertifiesTarget {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (U : Finset H) (e : E) : Prop :=
  ∃ h ∈ U, ∃ j : J, ∀ w : H, eval e w = eval e h → region j w

/-- Instance-independent single-blocker strategy class: decision trees permitted to query only
tests that individually certify some target hypothesis `h ∈ U` in one step. -/
inductive SingleBlockerTree {H E R J : Type} (eval : E → H → R) (region : J → H → Prop)
    (U : Finset H) : DecisionTree E R J → Prop where
  | leaf (j : J) : SingleBlockerTree eval region U (.leaf j)
  | node (e : E) (k : R → DecisionTree E R J)
      (cert : CertifiesTarget eval region U e)
      (children : ∀ r, SingleBlockerTree eval region U (k r)) :
      SingleBlockerTree eval region U (.node e k)

end DrdSgsd
