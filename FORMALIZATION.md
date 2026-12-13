# Lean formalization status

## Verified in GitHub Actions

Run [49115023211](https://github.com/mehtaarnav/arboreal-gas-correlation/actions/runs/49115023211) passed at commit `f1972eb904929750938ff2175b3e023f8811c6ef`:

- Covariance numerator identity and implication from a positive Rayleigh bound.
- Exact block-count change under a list merge, individual active-profile loss bound, and the global bound of 2m-2 active columns for a legal trace.
- Width-two column recurrence: explicit Rayleigh factorization for arbitrary many ordinary columns and strict sign with positive weights.

The last two components are formal statements about their specified list/recurrence models; the graph-to-model correspondence is not yet formalized.

## New code awaiting verification

- `Arboreal/Expansion.lean`: algebraic active/passive expansion for arbitrary lists of weighted state transitions, including an all-passive lower bound under nonnegativity.
- `Arboreal/FiniteCertificate.lean`: reconstructs the finite signed coefficients in Lean using arbitrary-precision integers and its own partition enumerator. The width-four and width-five Boolean claims are attempted via native decision. Native decision depends on Lean's executable evaluation mechanism; it is not a pure kernel reduction of every arithmetic operation.

## Remaining mathematical obligations

1. Prove that the canonical label partition transitions correspond exactly to acyclic bipartite graphs and preserve connectivity.
2. Prove the active profiles, sorting symmetry and mixed-radix keys exhaust all monomials without collision.
3. Prove the hash-map enumeration equals the coefficient expansion, and that its reported sign implies nonnegativity of every relevant polynomial.
4. Combine these into a single unconditional theorem for the actual forest probability measure, including the width-reduction limit.

A green Lean build of the current modules alone is not the full graph theorem. The existing C++ computer-assisted proof and exact checks remain separate. The general conjecture remains unresolved.
