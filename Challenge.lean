module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Polylogarithmic Decision Region Determination (SGSD), Greedy Obstacle Certificates, and Single-Blocker Lower Bounds

Standalone statement surface formalizing constructive polylogarithmic minimax approximation,
expected-cost budget-doubling epoch tail charging, universal Chvátal greedy minority-cover
guarantees, and linear single-blocker separation for Decision Region Determination (DRD) with
overlapping regions, arbitrary finite test outcomes, and nonuniform test costs
(companion preprint `doi:10.5281/zenodo.25430043`).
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


/-- **Universal Chvátal Greedy Minority-Cover Approximation & Obstacle Lower-Bound Certificate**:
(1) whenever a `B`-affordable cover of `s` exists, an explicit `GreedyCover` execution exists;
(2) **every** `GreedyCover` execution `G` covers `s` with cost at most `H_m = ∑_{k=1}^m 1/k`
times every `B`-affordable cover `P` (`|s| ≤ m`); and (3) if for every region `j` whose obstacle
set `obstacles region U j` (`|U| ≤ m`) admits a `B`-affordable cover some `GreedyCover` run costs
strictly more than `H_m * B`, then no test prefix of total cost `≤ B` certifies any region along `b`. -/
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
  sorry

/-- **Constructive Polylogarithmic Minimax DRD Approximation (`⌊log₂ |U|⌋ · H_{|U|}`)**:
for every feasible finite Decision Region Determination instance with arbitrary overlapping
decision regions `J`, arbitrary finite outcome alphabet `R`, and arbitrary nonnegative rational
test costs `price`, there exists a single constructively synthesized valid decision tree `t_alg`
(oblivious to `OPT`) whose path cost on every `h ∈ U` is at most `⌊log₂ |U|⌋ * H_{|U|} * B`
against **every** valid decision tree `t_opt` of worst-case path cost `≤ B` on `U`. -/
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
  sorry

/-- **Expected-Cost Stem-Density Progress & `16/3` Budget-Doubling Epoch Tail-Charging Bound**:
for every valid decision tree `t` under nonnegative prices and prior weights:
(1) when `NoCheapCover` holds at budget `B ≥ 0`, `t` leaves a nonempty uncertified `B`-stem
survivor set on which `t` spends `> B`, and maximum-density test selection satisfies
`price e * (mass(s) - strictPathTail(t, U, B)) ≤ B * mass(hit s e)`;
(2) any `DensityTrace` at budget `B > 0` stopping at spend `≥ 4 * B` (or at tail mass) achieves
`4/5` active-mass contraction `5 * u ≤ a + 4 * x`; and
(3) every budget-doubling `DoublingEpochs` schedule from `a = 0` satisfies the capped-cost
charging inequality `3 * S + 3 * D ≤ 16 * treeExpectedCost(t, U)` with `0 ≤ D`. -/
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
  sorry

/-- **Single-Blocker Linear Separation (`(3/4)|I|(|I|+1)` vs. `2|I|`, `Θ(|U|) · OPT`)**:
for every finite index type `I` with `2 ≤ |I|`, there exists a finite DRD instance
`(H, E, Bool, J)` with target support `U` (`|U| = |I|`) such that unrestricted coordinated DRD
attains optimal expected cost `2 * |I|`, whereas **every** valid decision tree obeying the
instance-independent single-blocker rule `SingleBlockerTree eval region U` has expected cost at
least `(3 / 4) * |I| * (|I| + 1)`, attained with equality by an explicit single-blocker tree. -/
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
  sorry

end DrdSgsd
