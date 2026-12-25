module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Polylogarithmic Decision Region Determination (`SGSD`): Operational Minimax & Expected-Cost Policy Guarantees, Greedy Obstacle Certificates, and Single-Blocker Lower Bounds

Standalone statement surface formalizing the operational *Stem-Greedy Splitting and Doubling*
(`SGSD`) decision-tree policies (`SgsdMinimaxTree` and `SgsdExpectedTree`), universal Chvátal
greedy minority-cover obstacle certificates, and linear single-blocker lower bounds for general
Decision Region Determination (`DRD`) with arbitrary overlapping decision regions, arbitrary
finite test outcome alphabets, and nonuniform rational test costs (`doi:10.5281/zenodo.25430043`).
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

/-- Frozen majority outcome map on `W`: `b e` maximizes `|side eval W e r|` across `r : R`,
guaranteeing `|side eval W e r| ≤ |W| / 2` on every non-majority outcome `r ≠ b e`. -/
def MajorityOutcome {H E R : Type} [DecidableEq R]
    (eval : E → H → R) (W : Finset H) (b : E → R) : Prop :=
  ∀ e r, (side eval W e r).card ≤ (side eval W e (b e)).card

/-- Stitches a test sequence `L` along a frozen majority map `b`, terminating the all-majority
stem at `.leaf j_best` and dispatching each non-majority outcome `r ≠ b e` to `subTree e r hr`. -/
def stitchTree {E R J : Type} [DecidableEq R]
    (b : E → R) (j_best : J)
    (subTree : ∀ (e : E) (r : R), r ≠ b e → DecisionTree E R J) :
    List E → DecisionTree E R J
  | [] => .leaf j_best
  | e :: es =>
      .node e (fun r => if hr : r = b e then stitchTree b j_best subTree es else subTree e r hr)

/-- Operational OPT-oblivious frozen-majority Chvátal greedy minimax DRD tree-building rule:
terminates at `.leaf j` whenever a single region `j` covers `W`; otherwise fixes a frozen majority
outcome map `b` on `W`, runs Chvátal's `GreedyCover` across all feasible threshold-region pairs
`(B_c, j)` with `B_c ∈ {0} ∪ image price`, selects any pair whose greedy cover `G_best` minimizes
`pay price`, stitches `G_best` along `b` to `.leaf j_best`, and recurses via `SgsdMinimaxTree`
on every non-majority branch `side eval W e r` (`r ≠ b e`). -/
inductive SgsdMinimaxTree {H E R J : Type} [Fintype E] [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) :
    Finset H → DecisionTree E R J → Prop where
  | covered (W : Finset H) (j : J)
      (hcov : ∀ h ∈ W, region j h) :
      SgsdMinimaxTree eval region price W (.leaf j)
  | phase (W : Finset H) (b : E → R) (B_best : ℚ) (j_best : J) (G_best : List E)
      (candG : ℚ → J → List E)
      (sub : ∀ (e : E) (r : R), r ≠ b e → DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
      (hmaj : MajorityOutcome eval W b)
      (hB_mem : B_best ∈ insert (0 : ℚ) (Finset.univ.image price))
      (hG_best : GreedyCover eval price b B_best (obstacles region W j_best) G_best)
      (hcand : ∀ B_c ∈ insert (0 : ℚ) (Finset.univ.image price), ∀ j : J,
        (∃ P : List E, Affordable price B_c P ∧ Covered eval b (obstacles region W j) P) →
        GreedyCover eval price b B_c (obstacles region W j) (candG B_c j) ∧
        pay price G_best ≤ pay price (candG B_c j))
      (hsub : ∀ (e : E) (r : R) (hr : r ≠ b e),
        SgsdMinimaxTree eval region price (side eval W e r) (sub e r hr)) :
      SgsdMinimaxTree eval region price W (stitchTree b j_best sub G_best)

/-- Test `e` splits `W` into at least two distinct outcomes. -/
def Splits {H E R : Type} (eval : E → H → R) (W : Finset H) (e : E) : Prop :=
  ∃ h₁ ∈ W, ∃ h₂ ∈ W, eval e h₁ ≠ eval e h₂

/-- Step-1 stem-cover termination test of `SGSD` at budget `z`: some target region `j` admits a
`z`-affordable Chvátal `GreedyCover` of `obstacles region U j` costing at most `H_m * z`. -/
def Step1Available {H E R J : Type} [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ)
    (m : ℕ) (b : E → R) (U : Finset H) (z : ℚ) : Prop :=
  ∃ (j : J) (G : List E),
    GreedyCover eval price b z (obstacles region U j) G ∧
    pay price G ≤ harmonic m * z

/-- Parked predicate of `SGSD` on `U` at budget `z`: neither Step-1 stem-cover termination nor any
`z`-affordable positive-weight minority split is available. -/
def ParkedAt {H E R J : Type} [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) (weight : H → ℚ)
    (m : ℕ) (b : E → R) (U : Finset H) (z : ℚ) : Prop :=
  ¬ Step1Available eval region price m b U z ∧
  ∀ e : E, price e ≤ z → mass weight (hit eval b U e) = 0

/-- Control stages of the operational expected-cost Stem-Greedy Splitting and Doubling (`SGSD`)
decision-tree synthesis algorithm (`doi:10.5281/zenodo.25430043`, Section 3). -/
inductive SgsdStage (H E R J : Type) where
  | tree (W : Finset H)
  | phase (W₀ : Finset H) (a : ℚ) (U : Finset H)
  | round (W₀ : Finset H) (B τ : ℚ) (U : Finset H)
  | stitch (W₀ U : Finset H) (b : E → R) (j : J) (G : List E) (V : Finset H)

/-- Operational OPT-oblivious expected-cost `SGSD` execution relation producing a concrete
`DecisionTree E R J`:
- `.tree W`: preprocesses covered, zero-cost-splittable, and zero-weight subproblems, then enters
  `.phase W 0 W`;
- `.phase W₀ a U`: exits to `.leaf` or next-phase `.tree U` once `U` is covered, halved
  (`|U| ≤ |W₀| / 2`), or zero-weight; otherwise chooses a majority map `b` on `U`, advances budget
  `B ≥ 2 * a` (`B > 0`) to a threshold that is active (`¬ ParkedAt`) relative to that phase
  majority map `b` while `ParkedAt` holds relative to `b` across `[2 * a, B)`, and enters
  `.round W₀ B 0 U` (because `.round` does not carry `b` in its state and may select a tied
  majority map anew, a fresh tie choice in `.round` can immediately park the round without issuing
  a query and hand `U` to `.phase W₀ B U`);
- `.round W₀ B τ U`: checks the pre-query Step-2 spend threshold `τ < 4 * B` before each step (so
  querying a `B`-affordable test in Step 2 can bring accumulated round spending `τ + price e` above
  `4 * B`, up to `5 * B`); when `τ < 4 * B`, chooses a majority map `b` on `U`, requires Step 1
  (`round_step1`, entering `.stitch` with a `GreedyCover` of cost `≤ H_m * B`) whenever
  `Step1Available` holds under `b` (i.e. whenever **any** tied `GreedyCover` execution for some
  region `j` meets the `H_m * B` cost cap, so Step 2 is blocked by `¬ Step1Available` even if
  another tied `GreedyCover` choice exceeds `H_m * B`), parks to `.phase W₀ B U` if `ParkedAt`
  holds under `b`, or executes Step 2 (when `¬ Step1Available`) by querying any `B`-affordable
  test `e` maximizing `mass(hit) / price` (dispatching minority outcomes `r ≠ b e` of size
  `≤ |W₀| / 2` to `.tree` and continuing on `keep eval b U e` at `τ + price e`), and hands `U` to
  `.phase W₀ B U` once `4 * B ≤ τ`. -/
inductive SgsdExec {H E R J : Type} [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) (weight : H → ℚ) (m : ℕ) :
    SgsdStage H E R J → DecisionTree E R J → Prop where
  | tree_covered (W : Finset H) (j : J)
      (hcov : ∀ h ∈ W, region j h) :
      SgsdExec eval region price weight m (.tree W) (.leaf j)
  | tree_zero_price (W : Finset H) (e : E) (k : R → DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
      (hzero : price e = 0)
      (hsplit : Splits eval W e)
      (hk : ∀ r : R, SgsdExec eval region price weight m (.tree (side eval W e r)) (k r)) :
      SgsdExec eval region price weight m (.tree W) (.node e k)
  | tree_zero_mass (W : Finset H) (e : E) (k : R → DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
      (hmass : mass weight W = 0)
      (hsplit : Splits eval W e)
      (hk : ∀ r : R, SgsdExec eval region price weight m (.tree (side eval W e r)) (k r)) :
      SgsdExec eval region price weight m (.tree W) (.node e k)
  | tree_phase_start (W : Finset H) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ W, region j h)
      (hno_zero : ∀ e : E, price e = 0 → ¬ Splits eval W e)
      (hmass : 0 < mass weight W)
      (hW_le : W.card ≤ m)
      (hphase : SgsdExec eval region price weight m (.phase W 0 W) t) :
      SgsdExec eval region price weight m (.tree W) t
  | phase_done_covered (W₀ U : Finset H) (a : ℚ) (j : J)
      (hcov : ∀ h ∈ U, region j h) :
      SgsdExec eval region price weight m (.phase W₀ a U) (.leaf j)
  | phase_done_exit (W₀ U : Finset H) (a : ℚ) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hexit : U.card ≤ W₀.card / 2 ∨ mass weight U = 0)
      (hnext : SgsdExec eval region price weight m (.tree U) t) :
      SgsdExec eval region price weight m (.phase W₀ a U) t
  | phase_next_budget (W₀ U : Finset H) (a B : ℚ) (b : E → R) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hbig : W₀.card / 2 < U.card)
      (hmass : 0 < mass weight U)
      (hmaj : MajorityOutcome eval U b)
      (ha : 0 ≤ a)
      (hB_pos : 0 < B)
      (hdoub : 2 * a ≤ B)
      (hactive : ¬ ParkedAt eval region price weight m b U B)
      (hpark : ∀ z : ℚ, 2 * a ≤ z → z < B → ParkedAt eval region price weight m b U z)
      (hround : SgsdExec eval region price weight m (.round W₀ B 0 U) t) :
      SgsdExec eval region price weight m (.phase W₀ a U) t
  | round_covered (W₀ U : Finset H) (B τ : ℚ) (j : J)
      (hcov : ∀ h ∈ U, region j h) :
      SgsdExec eval region price weight m (.round W₀ B τ U) (.leaf j)
  | round_exit (W₀ U : Finset H) (B τ : ℚ) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hexit : U.card ≤ W₀.card / 2 ∨ mass weight U = 0)
      (hnext : SgsdExec eval region price weight m (.tree U) t) :
      SgsdExec eval region price weight m (.round W₀ B τ U) t
  | round_cap (W₀ U : Finset H) (B τ : ℚ) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hbig : W₀.card / 2 < U.card)
      (hmass : 0 < mass weight U)
      (hcap : 4 * B ≤ τ)
      (hmore : SgsdExec eval region price weight m (.phase W₀ B U) t) :
      SgsdExec eval region price weight m (.round W₀ B τ U) t
  | round_step1 (W₀ U : Finset H) (B τ : ℚ) (b : E → R) (j : J) (G : List E)
      (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hbig : W₀.card / 2 < U.card)
      (hmass : 0 < mass weight U)
      (hτ : τ < 4 * B)
      (hmaj : MajorityOutcome eval U b)
      (hG : GreedyCover eval price b B (obstacles region U j) G)
      (hpay : pay price G ≤ harmonic m * B)
      (hstitch : SgsdExec eval region price weight m (.stitch W₀ U b j G U) t) :
      SgsdExec eval region price weight m (.round W₀ B τ U) t
  | round_park (W₀ U : Finset H) (B τ : ℚ) (b : E → R) (t : DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hbig : W₀.card / 2 < U.card)
      (hmass : 0 < mass weight U)
      (hτ : τ < 4 * B)
      (hmaj : MajorityOutcome eval U b)
      (hparked : ParkedAt eval region price weight m b U B)
      (hmore : SgsdExec eval region price weight m (.phase W₀ B U) t) :
      SgsdExec eval region price weight m (.round W₀ B τ U) t
  | round_step2 (W₀ U : Finset H) (B τ : ℚ) (b : E → R) (e : E)
      (t_maj : DecisionTree E R J)
      (sub : ∀ r : R, r ≠ b e → DecisionTree E R J)
      (huncov : ¬ ∃ j : J, ∀ h ∈ U, region j h)
      (hbig : W₀.card / 2 < U.card)
      (hmass : 0 < mass weight U)
      (hτ : τ < 4 * B)
      (hmaj : MajorityOutcome eval U b)
      (hno_step1 : ¬ Step1Available eval region price m b U B)
      (hprice_e : price e ≤ B)
      (hgain_pos : 0 < mass weight (hit eval b U e))
      (hbest : ∀ f : E, price f ≤ B →
        price e * mass weight (hit eval b U f) ≤ mass weight (hit eval b U e) * price f)
      (hnext_maj : SgsdExec eval region price weight m
        (.round W₀ B (τ + price e) (keep eval b U e)) t_maj)
      (hsub : ∀ (r : R) (hr : r ≠ b e),
        SgsdExec eval region price weight m (.tree (side eval U e r)) (sub r hr)) :
      SgsdExec eval region price weight m (.round W₀ B τ U)
        (.node e (fun r => if hr : r = b e then t_maj else sub r hr))
  | stitch_nil (W₀ U V : Finset H) (b : E → R) (j : J)
      (hcov : ∀ h ∈ V, region j h) :
      SgsdExec eval region price weight m (.stitch W₀ U b j [] V) (.leaf j)
  | stitch_cons (W₀ U V : Finset H) (b : E → R) (j : J) (e : E) (es : List E)
      (t_maj : DecisionTree E R J)
      (sub : ∀ r : R, r ≠ b e → DecisionTree E R J)
      (hmaj : SgsdExec eval region price weight m (.stitch W₀ U b j es (keep eval b V e)) t_maj)
      (hsub : ∀ (r : R) (hr : r ≠ b e),
        SgsdExec eval region price weight m (.tree (side eval V e r)) (sub r hr)) :
      SgsdExec eval region price weight m (.stitch W₀ U b j (e :: es) V)
        (.node e (fun r => if hr : r = b e then t_maj else sub r hr))

/-- Top-level operational expected-cost `SGSD` policy relation (`doi:10.5281/zenodo.25430043`). -/
def SgsdExpectedTree {H E R J : Type} [DecidableEq R]
    (eval : E → H → R) (region : J → H → Prop) (price : E → ℚ) (weight : H → ℚ)
    (m : ℕ) (U : Finset H) (t : DecisionTree E R J) : Prop :=
  SgsdExec eval region price weight m (.tree U) t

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

/-- **Operational Minimax `SGSD` Policy Existence & Universal `⌊log₂ |U|⌋ · H_{|U|}` Guarantee**:
for every feasible finite DRD instance `(eval, region, price, U)` with arbitrary overlapping
decision regions `J`, arbitrary finite outcome alphabet `R`, and nonnegative rational test costs:
(1) the OPT-oblivious frozen-majority greedy minimax rule `SgsdMinimaxTree` produces at least one
decision tree `t_alg`; and
(2) **every** decision tree `t_alg` generated by `SgsdMinimaxTree eval region price U` is valid on
`U` and achieves worst-case path cost `treePath eval price t_alg h ≤ ⌊log₂ |U|⌋ * H_{|U|} * B` on
every `h ∈ U` against **every** valid decision tree `t_opt` of worst-case path cost `≤ B` on `U`. -/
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
  sorry

/-- **Operational Expected-Cost `SGSD` Policy Existence & Universal `(16/3)(5 + H_{|U|})⌊log₂ |U|⌋`
Approximation (`doi:10.5281/zenodo.25430043`, Theorem 1)**:
for every feasible finite DRD instance `(eval, region, price, weight, U)` with arbitrary
overlapping decision regions `J`, arbitrary finite outcome alphabet `R`, nonnegative rational test
costs `price`, and nonnegative prior weights `weight`:
(1) the OPT-oblivious Stem-Greedy Splitting and Doubling rule `SgsdExpectedTree` produces at least
one decision tree `t_alg`; and
(2) **every** decision tree `t_alg` generated by
`SgsdExpectedTree eval region price weight U.card U` is valid on `U` and satisfies the end-to-end
polylogarithmic expected-cost bound
`3 * E[cost(t_alg, U)] ≤ 16 * (5 + H_{|U|}) * ⌊log₂ |U|⌋ * E[cost(t_opt, U)]`
(in particular, `E[cost(t_alg, U)] ≤ 7 * (5 + H_{|U|}) * ⌊log₂ |U|⌋ * E[cost(t_opt, U)]`)
against **every** valid decision tree `t_opt` on `U`. -/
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
  sorry

/-- **Single-Blocker Linear Separation (`(3/4)|I|(|I|+1)` vs. `2|I|`, `Θ(|U|) · OPT`)**:
for every finite index type `I` with `2 ≤ |I|`, there exists a DRD instance `(H, E, Bool, J)` with
finite target support `U : Finset H` (`|U| = |I|`) and Boolean outcomes such that, when expected
query costs are summed over `U` (`treeExpectedCost eval price weight · U`) and **both** comparison
classes require **global validity across every hypothesis `h : H`, including hypotheses outside
`U`** (`∀ h : H, region (treeAnswer eval · h) h`):
(1) unrestricted globally valid decision trees attain exact optimal `U`-summed expected cost
`2 * |I|`; whereas
(2) **every** globally valid decision tree obeying the instance-independent single-blocker rule
`SingleBlockerTree eval region U` incurs `U`-summed expected cost at least
`(3 / 4) * |I| * (|I| + 1)`, attained with equality by an explicit globally valid single-blocker
tree. -/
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
