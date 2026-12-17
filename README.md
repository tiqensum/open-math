# TIQEN | Open Math

## Mathematics for All Mankind

*Freely received. Freely given.*

Open mathematical research, formal proofs, computational discoveries, and reproducible experiments.

> Mathematics nobody asked for.  
> Donated to everybody. 

## A177356 · Binary rumor sequences

[How rare can the remaining cases become?](rumor/sparse/README.md) Lean checks a density bound, a branching obstruction and an exact test for pairs of finite decompositions. The four-decomposition computation now covers inputs through 100,000,001.

[When do complementary paths meet?](rumor/balance/README.md) Lean reduces a sufficient condition for continuum many expansions to pairs of finite decompositions with a common last exponent.

[Fixed trajectories and Erdős #261](rumor/erdos261/README.md) gives Lean proofs of two exact expansion criteria and a numerical check of finite decompositions through 100,000,001.

[Can exponential carry complexity persist?](rumor/limits/README.md) Lean verifies that all patterns of a chosen length can occur before termination and gives an exact test for each fixed start.

Which starting values need a separate proof? [Our Lean reduction](rumor/descent/README.md) eliminates the edge family. The earlier computations cover all binary starts through index 2,000,001. Termination remains open. [Why earlier paths cannot cover every positive trajectory](rumor/mergers/README.md) gives a Lean proof and a counterexample. [A further Lean bound](rumor/patterns/README.md) shows every infinite survivor would require exponentially many distinct carry patterns.

## Erdős #1020 · Four disjoint teams

Choose three players and list every team that includes at least one of them. No four teams on that list can be pairwise disjoint. Could a longer list still avoid four disjoint teams?

Our working argument gives two conditions that **any longer list** with this property must satisfy. They apply to every choice of three players and every group of the indicated size.

| Team size | Total players | Minimum teams avoiding all three players | Minimum number of teams missing within each group |
|---|---:|---:|---:|
| 8 | 33 or more | **841,356** | **1,266,621** per group of 31 |
| 9 | 37 or more | **7,420,240** | **11,260,960** per group of 35 |

With exactly 33 or 37 players, the [layer argument](erdos-1020/middle/LAYERS.md) raises the respective missing-team bounds to **1,361,626** and **12,171,930**.

The unrestricted question remains open in this work. [Read the research note and run the checks](erdos-1020/README.md).

## SO(10) · An exact 270° phase crossing

[Explore the Lean proof and reproduce the build](so10-phase/README.md). For the specified inputs, the fixed-scale equations admit a solution with a CP phase of exactly 270°. The physical value remains an experimental question. This work adapts Javi López’s MIT-licensed supplement.

## Balanced four-column arrays

[Run the exact certificate](balanced-arrays/README.md) for simple negative roots through 180 rows and strict interlacing across 178 consecutive pairs. The all-row conjecture remains open in this work.

## Order and geometry

[Explore 13 Lean results](order-geometry/README.md) on what an order tells us about distances and why a symmetry can rule out a canonical ranking.

## Classical mechanics · Can a uniform 9-simplex balance on only one facet?

Under the relative-interior test it has at least two stable facets. [Read the deduction from prior work and run two independent checks](simplex-9/README.md) covering 719 rooted trees. Lean verifies the conditional reduction.

## Research status and release discipline

- [Current mathematical danglers](DANGLERS.md) separates open conjectures from formalization, review and release work.
- [Research protocol](RESEARCH_PROTOCOL.md) defines claim status, evidence lanes, closure and release packets.
- [Project status template](templates/PROJECT_STATUS.md) gives each active project the same auditable record.

## Verification and review

The repository includes Lean and Isabelle proofs of specific steps, Python certificate checks and pencil-and-paper arguments. AI assisted with the derivations, code and writing.

We welcome counterexamples, simpler arguments and independent checks. 
Each project identifies its assumptions, what a proof assistant checked, and what remains open.

*This README is shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).*
