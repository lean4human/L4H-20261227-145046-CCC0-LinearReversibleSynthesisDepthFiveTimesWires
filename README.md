# Linear reversible synthesis on a line at five times the wire count

## Original statement

For every positive $n$, each invertible binary $n\times n$ matrix is implemented in the original wire order by a circuit of adjacent CNOT gates of depth at most $5n$.

## Source or original work

The selected preprint cites the linear reversible circuit construction of Kutin, Moulton and Smithline.

## Definitions and assumptions

Each CNOT adds its control coordinate to its target coordinate over $\mathbb F_2$. Each layer consists of gates on disjoint edges of the line. Only CNOT gates are permitted.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5. Conclusions on depth on a line

https://arxiv.org/pdf/2612.39560v1

Paper 6b310dbc952872d42b6604c2 / 5 / line-depth

SHA-256: 61b9a29ed80e8409827569b27eb6ad33b484d5f03d4d7de2ae2d7e8e9965100c

Section 5, paragraph 1, previously known linear reversible bound, page 33

matching the best known result for CNOT circuits.
