# VIRAMELIS III — formalization of stable type proportions under partial information in branching trees

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-23-000070.svg)](https://data.palomar-registry.org/entries/PALOMAR-2026-12-23-000070-v1.json)

**Palomar registration:** [PALOMAR-2026-12-23-000070 v1 (official registry data)](https://data.palomar-registry.org/entries/PALOMAR-2026-12-23-000070-v1.json), registered 23 December 2026 on the exact source commit [`b5f7e464cd2d9098f91f5b2a6cd2d84689a8e481`](https://github.com/nananito-ux/viramelis-iii-lean/tree/b5f7e464cd2d9098f91f5b2a6cd2d84689a8e481). The eight selected declarations passed mechanical verification; the automated editorial review found no blocking problem. The registration covers the exact statements below, not an unconditional mechanization of the full branching-process existence theorem, novelty, or human peer review.

Viktor Diakin, *Stable Type Proportions under Partial Information in Branching Trees*, [Hexagon 2611.01233v1](https://hexagonmath.org/2611.01233v1), Lemma 2.1 and Theorems 3.1, 4.1.

This project formalizes the article's finite-state and pathwise arguments, with the infinite stochastic realization and standard urn-convergence result explicitly separated. It is an AI-assisted formalization maintained by the author; a machine check is not independent human peer review or a novelty certificate.

## Eight compared results

| Declaration | Exact scope |
|---|---|
| `PalomarIII.annotated_mean_matrix` | Finite weighted-sum identity: the marked child sum equals the physical child sum times the type-specific signal weight, assuming each signal row sums to one. The probability interpretation additionally requires each offspring and signal row to be nonnegative and sum to one; sibling physical types need not be independent. |
| `PalomarIII.recursive_frontier_product` | Finite recursive joint weights factor into history weight times the product of frontier weights at every stage (fresh weights nonnegative), including zero-mass histories. Separate theorem `ViramelisIII.recursive_weights_normalized` proves that each frontier weight row sums to one if every initial row and the default row sum to one. To interpret rows as probabilities also require nonnegativity of the initial and default weights. |
| `PalomarIII.realized_recursive_tree_limits` | Assume a probability-space realization with the stated normalized initial/default weights, nonnegative fresh weights, measurable consistent histories, matching selected-state weights (each state row sums to one) and additive count recurrence with almost-sure nonnegative counts. Almost surely, along every diverging subsequence on which the normalized processed state frequencies converge to `x`, the limit `x` is state-feasible. Physical stability along that subsequence (the difference between projected expanded and processed proportions tends to zero) holds if and only if `project (rowMul x G) L j = total (rowMul x G) * project x L j` for all `j`, where `G = meanOffspring p offspring`. Stability itself is not asserted unconditionally. |
| `PalomarIII.physical_limit_has_state_witness` | Under the stated normalized offspring-error limits and nonnegative aggregate counts, if projected processed proportions converge to `y` along a diverging subsequence and physical stability holds along it, there exists a feasible state row projecting to `y` and satisfying projected balance. Convergence of the original state rows is not required. |
| `PalomarIII.strict_urn_spectral_certificate` | Under strictly positive target and surplus, nonnegative irreducible `G` and shift `c` at least every activity, each complex eigenvalue of the shifted generator with nonzero right eigenvector has modulus at most `1+c`; every real left eigenrow at `1+c` is a scalar multiple of the surplus row. This is the article-specific spectral input to the urn theorem. |
| `PalomarIII.binary_stable_interval` | Exact finite binary stable-state interval centered at 1/2, with radius the weighted mean absolute deviation about a weighted median, `∑ i, ν i * abs(r i - m)` (not the median of the absolute deviations), under the hypotheses `Posterior ν r` and `IsMedian ν r m`. |
| `PalomarIII.binary_priority_queue_allstep_upper` | Under `Posterior ν r`, a weighted median, strictly positive signal masses, and the explicit arrival/type-prefix accounting, queue-priority (with square exceptions), and offspring-error limit hypotheses, both the processed and expanded type-A proportions converge to `1/2 + radius ν r m` along all steps. No class-convergence premise. |
| `PalomarIII.mixed_radius_attains_every_deviation` | Given `Posterior ν r` and weighted median `m`, for every `d` between zero and `radius ν r m` there exists a mixture parameter in [0,1] and a weighted median of the mixed posterior with radius `d`. |

The supplementary theorem `ViramelisIII.concrete_binary_upper_endpoint` constructs the concrete exhaustive priority rule with chronological discovery IDs. It derives convergence of actual processed and expanded physical proportions from local two-child type consistency and the two centered-offspring error laws, rather than assuming any queue or class-frequency convergence. The full project also proves explicit finite history normalization and consistency, bounded centered strong laws, inverse activity, first-hit and restart lemmas, shallowest-depth clearing, finite priority choice, a concrete binary exploration with chronological discovery IDs, eventual exhaustive service and FIFO, the marked-child weighted-sum identity, and symmetry of the lower endpoint.

### Scope and external premises

* Lemma 2.1: recursive finite joint weights, factorization, and separate normalization are checked with their distinct hypotheses above. The probability-one theorem explicitly assumes a probability-space realization of finite joint masses, consistent histories, matching selected-state weights, the normalized state rows, and an aggregate additive recurrence `front(n+1,j) = front(n,j) + offspring(out(n),j) - 1{pick(n)=j}`, with almost surely nonnegative counts at every step. This recurrence need not represent the realized frontier or imply the selected node is present before each update. No general legal addressed-tree exploration is claimed from those conditions; the general infinite addressed-tree realization with arbitrary continuous randomized choices is not constructed in this package.
* Theorem 3.1: necessity of feasibility for convergent subsequences, the equivalence characterizing physical stability, the state witness for physically stable limits under the stated error and aggregate-count premises, and the strict-target generator calculations are checked. Janson (2004), *Functional limit theorems for multitype branching processes and generalized Pólya urns*, Theorem 3.21, remains the general external urn convergence result. The staged stopping and exhaustion lemmas are checked separately; a complete infinite concatenated stochastic policy is not asserted as an unconditional Lean theorem.
* Theorem 4.1: the capped-simplex interval, priority endpoint conditional on the explicit local accounting/error assumptions, and interpolation are checked. The concrete finite-frontier policy, exhaustive service, actual FIFO rank accounting and physical endpoint are also proved in `Viramelis_III_ConcreteBinaryEndpoint.lean` conditional on the offspring error laws. Full infinite stochastic realization remains an explicit premise. Appendix cutoff results are not part of the registration.

## Reproduce

Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake build
lake build Challenge
lake env lean -DwarningAsError=true AuditAll.lean
```

`Challenge.lean` is a standalone specification and contains eight intentional proof holes. It is not imported by the implementation. All compared solutions and their proof dependencies are checked without `sorryAx` or unjustified axioms; the audit permits only `propext`, `Quot.sound`, and `Classical.choice`. The automated Palomar preflight uses `comparator.json`.

License: CC BY 4.0. 
