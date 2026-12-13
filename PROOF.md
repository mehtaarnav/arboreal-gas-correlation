# Cross-weighted complete bipartite forests

## Statement

Let 2 <= m <= 5 and n >= 2. The two marked edges are e=(0,0), f=(1,1) with arbitrary positive activities x,y. Row 0 ordinary edges have weights s_j (j>=1). Column 1 ordinary edges in rows i>=2 have arbitrary weights z_i. All remaining ordinary edges (i>=1, j!=1) have weights r_i c_j. All parameters are positive. Put H_j=1+s_j+c_j sum_{i=1}^{m-1} r_i for j>=2.

Write A,B,C,D for unrooted forest sums with mark patterns 00,10,01,11, omitting the marked weights. Then

    Z=A+xB+yC+xyD
    R=BC-AD >= s_1 r_1 c_0 product_{j=2}^{n-1} H_j^2 > 0
    Cov(X_e,X_f)=-xyR/Z^2 < 0.

This is an exact computer-assisted theorem for disjoint marks in the indicated positions. It is not an arbitrary-pair theorem for these weights.

## Algebra and connectivity transfer

E[X_e]=x(B+yD)/Z, E[X_f]=y(C+xD)/Z and E[X_e X_f]=xyD/Z. Expanding the covariance numerator gives xy(AD-BC).

Build a forest one right vertex at a time. The state is the partition of left vertices according to connectivity. An attachment subset S is legal precisely if it meets each existing block at most once: two vertices of one block have an existing path, which would close a cycle through the new vertex; otherwise the new vertex joins distinct components. Merge the touched blocks. An empty or singleton subset leaves the partition unchanged. This counts each labelled forest once, including isolated vertices.

Use ordered pairs of forests to compute R; process unmarked columns before columns 0 and 1. A column j>=2 is passive if both attachment subsets S,T have size <=1, otherwise active. A passive column contributes H_j^2, independent of state. An active column decreases the sum of the two block counts by at least one. The sum starts at 2m and cannot fall below 2. Thus at most 2m-2 unmarked columns are active, independently of n.

For an active column, record the profile (a,b), where a=|S excluding 0|+|T excluding 0| and b=1_{0 in S}+1_{0 in T}. Its contribution is c_j^a s_j^b times the product of row factors r_i corresponding to the two subsets. Track each ordinary row degree separately. The block loss is at least max(1,a+b-2). The finite search enumerates every realizable profile multiset of total minimum loss <=2m-2. Sorted order suffices: permuting active right vertices bijects the labelled ordered forest pairs, preserving the row degrees and the mark patterns. Each labelled assignment is restored separately in the full polynomial.

For fixed U, the set of active columns, and a fixed profile assignment P on U, denote the signed terminal polynomial by C_m(sort(P)). Process columns 0 and 1 separately on each partition; count only legal attachments. In column 0 omit the marked weight x, retaining factors r_i c_0. In column 1 omit y, retain the independent s_1 and each independent z_i. The ordered pair of mark patterns (10,01) contributes +1, and (00,11) contributes -1, with the product of ordinary weights. All other pairs contribute zero.

Hence the exact polynomial identity is

    R = sum_{U subset of {2,...,n-1}, |U|<=2m-2}
          (product_{j not in U, j>=2} H_j^2)
          sum_{feasible profile assignments P on U}
            C_m(sort(P)) product_{j in U} c_j^{a_j} s_j^{b_j}.

This is a finite coefficient criterion for arbitrarily many columns, not an extrapolation. An empty pair-state map or a minimum block loss exceeding the budget can be discarded because no legal pair of forests can realize it.

## Certificate

The included C++ verifier generates all partitions as sets of disjoint vertex bitmask blocks, legal subset transitions and active profiles. It represents polynomials as integer coefficient maps. Each key encodes the row-factor degrees with radix 4m+1 (at most 2m relevant columns and two forests). Column 0 and the s_1 field have separate radix 3(2m+1) column slots. The additional column-1 weights z_2,...,z_{m-1} each have a separate radix-3 digit (degree at most two). All encodings are carry-free. The terminal convolution computes the two signed products exactly; all coefficient additions and products use checked signed 64-bit integers with 128-bit intermediates.

The verifier enumerates reachable sorted profile multisets, with no omitted feasible state or nonzero coefficient. It finds:

| m | partitions | active profiles | multisets | positive | negative | stored zero | maximum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 15 | 17 | 1165 | 30613 | 0 | 115442 | 13440 |
| 5 | 52 | 23 | 5813 | 1995021 | 0 | 5991142 | 266112000 |

A separately implemented canonical-label transfer reproduced the width-five counts, including the maximum and stored zeros. The checked verifier also asserts the coefficient of the monomial s_1 r_1 c_0 in the empty-active-set terminal polynomial is 1. Equivalently, deleting all other ordinary marked-column edges leaves a four-cycle with crossing activities p=s_1 and q=r_1 c_0, for which R=pq(1+p)(1+q). Every other term in the active-set reconstruction is nonnegative. Keeping the empty-active-set monomial gives the lower bound claimed in the statement.

The widths 2 and 3 follow from the width-four result by letting the extra ordinary row factors and the corresponding z_i tend to zero. The forest sums are polynomials, the extra vertices become isolated, and the displayed lower bound remains strictly positive.

## Scope and failed extensions

The weights in both marked stars can vary independently; the remaining core is rank one. The marked edges must be positioned as in the statement up to relabelling. A certificate that independently varies both marked columns produced 23,193 negative coefficients at width four in the active-only ansatz. A single extra independent edge in column 0 also produced negative coefficients. These are failures of the coefficientwise proof method, not positive covariance witnesses or disproofs of a stronger theorem.

This uses a mathematical reduction and finite exact computation. It is not yet formalized in Lean. The official gated Physics Commons checker was not run. The general positive-covariance problem remains open.
