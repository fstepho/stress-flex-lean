# Counterexamples to the strong stress-flex conjecture

Lean 4 proofs accompanying [Fabien Stepho's paper](https://hexagonmath.org/abs/2612.10496v1). A stress with cone weights $a_i$
and a flex with velocities $v_i$, the cone point held fixed, are orthogonal when their [defect](StressFlex/Basic.lean)
$\sum_i a_i v_i$ vanishes. The §2 examples have defect $(-2,-2,0,\ldots,0)$.

**Start with [Challenge.lean](Challenge.lean).** On one page and from Mathlib alone, it states
Theorems 1.1(b), 1.3 and 1.4(a) in the notation of equations (1) and (2) of the paper.
[Solution.lean](Solution.lean) proves them from the library below, which places the cone point at 0.

| Paper statement | Lean theorem in `StressFlex` | File |
| --- | --- | --- |
| Thm 1.1(b) · Interior counterexamples with $d+4$ vertices for $d\ge4$, including the exact graph and the cone point in §2 | `Family.interior_counterexample`, `Family.centre_counterexample` | [StressFlex.lean](StressFlex.lean) |
| Lemma 3.1 · The displacement is perpendicular to the defect computed with the new weights and old flex | `displaced_balance` | [Directional.lean](StressFlex/Directional.lean) |
| Thm 1.3 · Orthogonality if, on every line through the cone point, either the cone weights or the flex can be approximated at other points | `stress_flex_of_limits` | [Directional.lean](StressFlex/Directional.lean) |
| Cor. 3.3, first claim · Maximal rank implies orthogonality | `stress_flex_of_max_rank` | [Rank.lean](StressFlex/Rank.lean) |
| Thm 1.1(a), §4 · Planar orthogonality for a connected graph with nonzero positions and no radial edge | `planar_stress_flex` | [Polygon.lean](StressFlex/Polygon.lean) |
| Thm 4.2 · Orthogonality under the sphere hypotheses below | `sphere_stress_flex` | [Cycles.lean](StressFlex/Cycles.lean) |
| Lemma 5.2 · Linear independence of the products for isolated pairs of $n\ge7$ nonzero planar vectors (different proof) | `planar_independent` | [Planar.lean](StressFlex/Planar.lean) |
| Thm 1.4(a) · Exterior counterexamples with $d+2$ vertices for $d\ge3$ | `Pyramid.exterior_counterexample` | [StressFlex.lean](StressFlex.lean) |
| Thm 1.4(a) · Orthogonality for full-dimensional $d$-polytopes with at most $d+1$ vertices | `simplex_stress_flex` | [Simplex.lean](StressFlex/Simplex.lean) |
| Thm 1.4(b) · Torus bar equations and nonzero defect | `Torus.flex`, `Torus.stress`, `Torus.discrepancy`, `Torus.failure` | [Examples.lean](StressFlex/Examples.lean) |

**Scope.** Section 2 uses one simplex per dimension. The lower bound in Thm 1.4(a)
requires a bar for every exposed pair. For Thm 4.2, Lean assumes
Euler's formula, connected primal and dual graphs, two distinct faces per edge,
the oriented boundary cycle condition, nonzero positions, distinct edge endpoints
and face planes missing the cone point except possibly one.

**Text only.** The passage from polytopes and spheres to the §4 hypotheses, the parallel lift,
the torus embedding, Cor. 3.2, the algebraic exceptional set in Cor. 3.3
and Thm 1.2 beyond Lemma 5.2 (including interior minimality).

## Verification

With Lean and Mathlib 4.37.1, run from the repository root. Skip the first line
if the full Mathlib cache is already present.

```sh
lake exe cache get &&
lake --wfail build &&
lake env lean -DwarningAsError=true Audit.lean
```

The build completed without warnings (18,479 jobs). [The audit](Audit.lean)
checks 17 named theorems and replays all declarations of the library in Lean's kernel.
It does not compare the statements with the paper.

```text
Replayed 343 declarations in 14 modules. Axioms: [Quot.sound, Classical.choice, propext]
```

Comparator checks that `Solution` proves exactly the statements of `Challenge`, with the
[same three axioms](comparator.json). On Linux with Bubblewrap, run

```sh
lake comparator
```

## Earlier work

The conjecture is Conjecture 5.2 of [Connelly, Gortler, Theran and Winter](https://arxiv.org/abs/2404.15590),
restated for surfaces as Conjecture 6.1 of [Pachyli, Prosanov and Winter](https://arxiv.org/abs/2607.14878).
A search by AI agents on 28 December 2026 found no earlier counterexample or formalization.

## AI use

The paper's author set up and directed the AI agents that produced the arguments,
the text, the literature search and the Lean code. The agents used GPT-6.3 Astra Max
(OpenAI) and Claude Opus 5.6 Max (Anthropic). Apart from the results verified in
Lean 4, the proofs have been checked only by AI agents. The author has rerun
the Lean verification.
