# TIQEN Open Mathematics research protocol

This repository separates discovery, proof, verification and release. A result can be strong in one lane without being closed in the others.

## Status vocabulary

Use exactly one primary status for each claim.

| Status | Meaning |
|---|---|
| `QUESTION` | The target is stated; no result is claimed. |
| `CONJECTURE` | Evidence suggests a statement, but no proof is claimed. |
| `PARTIAL` | A proper subclass, finite range or weaker bound is proved. |
| `CONDITIONAL` | The conclusion is proved from explicitly named unproved inputs. |
| `CANDIDATE_THEOREM` | A complete written argument exists, but independent review is incomplete. |
| `REVIEWED_THEOREM` | The complete argument has received independent mathematical review. |
| `CORRECTED` | A former claim was narrowed or repaired; retain the old version and explain the change. |
| `DISPROVED` | A counterexample or contradiction closes the claim negatively. |

Machine checking is evidence, not a replacement status. Record it separately.

## Evidence lanes

Every headline claim must say which lanes support it.

| Lane | Minimum record |
|---|---|
| Written mathematics | Exact theorem, assumptions, dependency map and proof location. |
| Lean | Toolchain, commit, theorem name, axiom report and whether the headline or only a reduction was checked. |
| Isabelle | Session, declaration names and the same scope boundary. |
| Computation | Source, command, inputs, expected output, resource needs and integrity hashes. |
| External mathematics | Precise cited theorem and the hypotheses used. |
| Modeling or empirical interpretation | The bridge from the mathematical object to the claimed application, plus falsification conditions. |
| Independent review | Reviewer, version reviewed, outcome and unresolved objections. |

Lean and Isabelle are independent formalizations only when their statements and bridges have been compared explicitly. Two successful builds do not by themselves prove that they formalize the same headline claim.

## Required project record

Each active project should maintain a `README.md` or `STATUS.md` containing:

1. **Exact target.** Quantifiers, domain and definitions.
2. **Current result.** Strongest statement actually supported.
3. **Boundary.** What is outside the result.
4. **Dangler.** The smallest missing statement that would materially advance or close the target.
5. **Attack map.** Successful reductions, failed routes and counterexamples to tempting lemmas.
6. **Verification matrix.** Claim-by-claim coverage in each evidence lane.
7. **Reproduction.** Pinned commands, versions, hashes and expected outputs.
8. **Priority and licensing.** Earlier work, attribution and disclosure limits.
9. **Release history.** Tagged versions, corrections and preserved superseded material.

Do not erase failed approaches. Put them in a named research/history location and state what they rule out.

## Closure rule

A project is mathematically closed only when the exact target is proved or disproved. It is release-closed only when the artifacts, hashes, dependencies, reproduction instructions and scope statement are complete. It is review-closed only after independent mathematical review. These closures are separate.

Claims such as “proved,” “solved” or “verified” must name the closure meant. Prefer formulations such as:

- “Lean checks the scalar reduction; graph interpretation remains outside Lean.”
- “The conjecture is proved for blocks of order at most five; the unrestricted case remains open.”
- “A complete candidate proof exists; independent review is pending.”

## Dangler discipline

Maintain one current master list in [`DANGLERS.md`](DANGLERS.md). A dangler is not a general wish. It must identify:

- the exact missing statement;
- what closing it would unlock;
- the strongest current evidence;
- known failed shortcuts;
- the next discriminating attack;
- whether the work is mathematics, formalization, computation, modeling, review or release.

When a dangler closes, move it to the closed table with the commit or release that closed it. Do not silently delete it.

## Release packet

For a tagged research release preserve:

- the manuscript or current note;
- editable source;
- exact proof-assistant sources and lockfiles;
- computational sources and compact certificates;
- `SHA256SUMS` or an equivalent manifest;
- a claim inventory;
- a verification record;
- a corrections/history note;
- the current dangler statement.

The tag identifies bytes. The verification record identifies what those bytes establish.

