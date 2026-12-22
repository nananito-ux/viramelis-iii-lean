# VIRAMELIS III — formalization of stable type proportions under partial information in branching trees

Viktor Diakin, *Stable Type Proportions under Partial Information in Branching Trees*, [Hexagon 2611.01233v1](https://hexagonmath.org/2611.01233v1), Lemma 2.1 and Theorems 3.1, 4.1.

This project formalizes the article's finite-state and pathwise arguments, with the infinite stochastic realization and standard urn-convergence result explicitly separated. It is an AI-assisted formalization maintained by the author; a machine check is not independent human peer review or a novelty certificate.

## Eight compared results

| Declaration | Exact scope |
|---|---|
| `PalomarIII.annotated_mean_matrix` | Marked child expectation = conditional physical child count times type-specific signal probability, without requiring independent sibling types. |
| `PalomarIII.recursive_frontier_product` | The finite recursive joint masses factor into history mass and normalized posterior product for all stages, including zero-probability histories. |
| `PalomarIII.realized_recursive_tree_limits` | Almost surely, every diverging subsequence of a realization with matching state posterior and nonnegative frontier recurrence satisfies feasible-state and physical stability constraints. |
| `PalomarIII.physical_limit_has_state_witness` | A physically stable limit has a feasible state witness even when state rows on the original snapshots do not converge. |
| `PalomarIII.strict_urn_spectral_certificate` | Shifted nonnegative mean generator: complex spectral bound and uniqueness up to scale of the positive left eigenrow, the article-specific input to the urn theorem. |
| `PalomarIII.binary_stable_interval` | Exact finite binary stable-state interval determined by the median absolute deviation. |
| `PalomarIII.binary_priority_queue_allstep_upper` | All-step upper endpoint for processed and expanded physical fractions from the local queue, discovery/FIFO accounting, square exceptions and offspring-error limits; no class-convergence premise. |
| `PalomarIII.mixed_radius_attains_every_deviation` | The radius of the erased-signal mixture attains every value between zero and the original radius. |

The supplementary theorem `ViramelisIII.concrete_binary_upper_endpoint` constructs the concrete exhaustive priority rule with chronological discovery IDs. It derives convergence of actual processed and expanded physical counts from local two-child type consistency and the two centered-offspring error laws, rather than assuming any queue or class-frequency convergence. The full project also proves explicit finite history normalization and consistency, bounded centered strong laws, inverse activity, first-hit and restart lemmas, shallowest-depth clearing, finite priority choice, a concrete binary exploration with chronological discovery IDs, eventual exhaustive service and FIFO, marked child conditional means, and symmetry of the lower endpoint.

### Scope and external premises

* Lemma 2.1: recursive finite joint and marginal masses and the hidden-frontier product law are checked. The probability-one theorem explicitly assumes a probability-space realization of those finite masses, consistent histories, matching posterior laws and legal frontier recurrence. The general infinite addressed-tree realization with arbitrary continuous randomized choices is not constructed in this package.
* Theorem 3.1: necessity and stability, including physical-only limits, and the strict-target generator calculations are checked. Janson (2004), *Functional limit theorems for multitype branching processes and generalized Pólya urns*, Theorem 3.21, remains the general external urn convergence result. The staged stopping and exhaustion lemmas are checked separately; a complete infinite concatenated stochastic policy is not asserted as an unconditional Lean theorem.
* Theorem 4.1: the capped-simplex interval, priority endpoint conditional on the explicit local accounting/error assumptions, and interpolation are checked. The concrete finite-frontier policy, exhaustive service, actual FIFO rank accounting and physical endpoint are also proved in `ConcreteBinaryEndpoint.lean` conditional on the offspring error laws. Full infinite stochastic realization remains an explicit premise. Appendix cutoff results are not part of the registration.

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
