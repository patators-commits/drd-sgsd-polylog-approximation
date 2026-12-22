# Decision Region Determination: Stem-Certificate Lower Bounds, Harmonic Minority Covers, and Linear Single-Blocker Separation

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization of structural approximation engines and single-blocker lower bounds for general **Decision Region Determination (DRD)** ([`10.5281/zenodo.25430043`](https://doi.org/10.5281/zenodo.25430043)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430043`](https://doi.org/10.5281/zenodo.25430043)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`DrdSgsd.feasible_iff_classes`** — exact equivalence between decision-tree feasibility and full-test equivalence-class region compatibility.
2. **`DrdSgsd.side_half_of_majority`** — frozen-majority halving (`≤ |U|/2`) for every minority test outcome.
3. **`DrdSgsd.stem_certificate`** — **Stem-Certificate Lemma** extracting a nonempty uncertified survivor set on which every valid tree spends `> B`.
4. **`DrdSgsd.chvatal_greedy_harmonic_cover`** — weighted Chvátal greedy minority-cover existence and `H_m` harmonic cost bound.
5. **`DrdSgsd.two_blocker_linear_separation`** — exact `2|I|` vs. `(3/4)|I|(|I|+1)` (`Θ(m)·OPT`) separation between coordinated DRD trees and single-blocker strategies.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `DrdSgsd/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `DrdSgsd/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `DrdSgsd.lean` — top-level bridge connecting `DrdSgsd/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
