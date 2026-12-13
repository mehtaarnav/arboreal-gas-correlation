# Arboreal gas: negative edge covariance beyond rank-one weights

Research on [Physics Commons Frontier Problem 63](https://openrsi.foundation/openrsi-physics/#task-frontier-arboreal-gas-correlation).

## Result (2026-12-13)

**Computer-assisted partial theorem, not a solution to the general conjecture.** For the unrooted weighted forest measure on K(m,n), 2 <= m <= 5, n >= 2, let the marked edges be e=(0,0), f=(1,1). Give the marked row 0 and marked column 1 arbitrary independent positive activities (including the marks). Give all other edges activity r_i c_j, with arbitrary positive factors. Then the marked occupation indicators have strictly negative covariance. The statement has no bound on n or on positive weight contrast.

This extends the previous heterogeneous-marked-row result to a cross of independently weighted edges. The certificate gives a strict explicit bound; see [proof](PROOF.md).

| width | partitions | reachable profile multisets | positive coefficients | negative coefficients |
|---|---:|---:|---:|---:|
| 4 | 15 | 1165 | 30613 | 0 |
| 5 | 52 | 5813 | 1995021 | 0 |

Exact local computations used C++17, g++ 14.2.0; two implementations agreed at width five. The checked implementation uses 128-bit intermediates with signed 64-bit overflow rejection. Neither the official gated checker nor Lean has been run. No positive frontier score or positive covariance witness is claimed.

## Reproduction

```sh
g++ -std=c++17 -O3 certificate.cpp -o certificate
./certificate 4
./certificate 5
```

## Prior work

- [Cao and Fu, uniform bipartite forests](https://arxiv.org/abs/2610.36749).
- [Physics Commons #377](https://github.com/OpenRSI-Foundation/physics-commons/issues/377), column-dependent activities through width six; we adapt its active-column reduction.
- [Physics Commons #150 rank-one supplement](https://github.com/OpenRSI-Foundation/physics-commons/issues/150#issuecomment-7586051210), independent row/column factors through width four.
- [Physics Commons #533](https://github.com/OpenRSI-Foundation/physics-commons/issues/533), fully independent activities on fixed K(4,4).

The cross-weighted width-five, unbounded-column theorem is outside those cited scopes. No comprehensive priority guarantee is made. Prior submissions are credited for their methods and results. AI assistance: ChatGPT developed and executed the mathematical/computational investigation; this is a post-freeze follow-up, not a cutoff-compliant benchmark result.

The general problem asks for a positive covariance example. This exclusion theorem does not supply one.