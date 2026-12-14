# Errata and deviations

**Source** · [Samuil Petkov, Hexagon 2612.01721v1](https://hexagonmath.org/2612.01721v1)

The comparison covers the hypotheses of the results exported from [the solution](../Solution.lean) and [the library](../Rota2SumRank5/). We count a source error only when the text can be shown to assert a false statement. There are **zero source errata recorded and one scope note**. This record makes no priority or peer-review claim.

## Formal scope

**The finite exclusion and decomposition steps include hypotheses.** `Rank4LratBundle` asks for five unsatisfiability facts. The present files supply the P1, P2 and P3 certificates. Insertion144 and Cyclic3 are separate inputs. The rank-five reduction also uses `OxleyThm831Finite`. These data are not inferred by the axiom audit.

The theorem signatures determine what a Lean application must provide. An axiom report does not enumerate hypotheses passed as arguments.
