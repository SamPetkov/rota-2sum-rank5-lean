# Gluing bases across a matroid two-sum

**Samuil Petkov** · [Hexagon 2612.01721v1](https://hexagonmath.org/2612.01721v1) · [Lean sources](Rota2SumRank5/) · [Arithmetic checks](anc/)

Rota's basis problem asks for an arrangement of bases as rows so that every column is also a basis. For a two-sum, the choices on the two sides must agree at the common element. The development starts with [the gluing construction](Rota2SumRank5/Matroid2SumCore.lean) and then treats [small ranks](Rota2SumRank5/Rank2And3PinnedBands.lean) and [the rank-four and rank-five arguments](Rota2SumRank5/Rank4PinnedAndRank5.lean).

<!-- mathematical-illustration -->
## Can you read a square of spanning trees both ways?

Join two squares along an edge and erase that edge. The six remaining edges form a cycle. Remove any one and you get a **spanning tree**, which connects all six vertices without a cycle. Write five such trees as rows of a square array. Can you reorder each row so that every column also gives a spanning tree?

Rota’s basis conjecture asks this for $n$ bases of any rank-$n$ matroid, with spanning trees playing the role of bases here. The paper shows how to coordinate the two sides of a **two-sum** by reserving a position for the shared element. Lean proves the result for two factors of rank at most three each, including these squares. The extension to rank-four factors depends on separate certificate checks, and the rank-five reduction for matroids whose simplification fails three-connectivity also assumes a decomposition theorem.

![Two squares lose their shared edge. Five rows of edge labels rotate, then each column lights up the five edges of a spanning tree on the six-cycle.](docs/intuition/motion.gif)

The particular rotations work for these five trees, while the general gluing proof must coordinate arbitrary input bases. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## What the proof covers

**The finite exclusion and decomposition steps include hypotheses.** `Rank4LratBundle` asks for five unsatisfiability facts. The present files supply the P1, P2 and P3 certificates. Insertion144 and Cyclic3 are separate inputs. The rank-five reduction also uses `OxleyThm831Finite`. These data are not inferred by the axiom audit.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean Rota2SumRank5/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](Rota2SumRank5/VerifyAxioms.lean) has 49 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -I anc/verify_rota_2sum_all.py
~~~

The [three pairs of core and LRAT files](anc/lrat/) accompany the finite checks. The Lean proof does not parse these traces.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01721v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.
