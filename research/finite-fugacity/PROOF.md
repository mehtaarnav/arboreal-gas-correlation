# Finite-fugacity necessary conditions for a minimal witness

Date: 2026-12-13. Independent research branch; no claim to solve Problem 63 or to establish priority. AI-assisted derivations. This note applies to matroid independent-set measures, not only graphic matroids. The known cographic counterexample is a useful negative control.

## Setting

Choose a minor-minimal non-I-Rayleigh matroid, if one exists in the minor-closed class under study. All proper deletion and contraction minors are I-Rayleigh at all positive activities. For a graphic witness this means taking a smallest non-Rayleigh graph matroid, allowing multigraph minors. Let e,f have positive covariance. All nonloops have nondegenerate occupation indicators; the empty set and singletons have positive mass.

## 1. Isolation and magnitude of positive pairs

For distinct i,j,k, the law of total covariance gives

Cov(X_i,X_j) = E[Cov(X_i,X_j | X_k)] + Cov(X_i,X_k) Cov(X_j,X_k)/Var(X_k).

Because the conditional laws are deletion and contraction measures, the first term is nonpositive. Dividing by the product of standard deviations gives rho_ij <= rho_ik rho_jk. Thus rho_ef > 0 implies rho_eg and rho_fg have the same nonzero sign for every other nonloop g. If both were positive, applying the inequality to (e,g | f) gives rho_eg <= rho_ef rho_fg, and combining gives 1 <= rho_fg^2. This is impossible because empty and singleton configurations have positive mass. Hence both signs are strictly negative. Positive pairs form a matching.

This argument does not require a stationary point or large activity. In particular, for a candidate e,f to be the violating pair in a minor-minimal graph, every other edge must interact negatively with both marks. Loops can be removed without changing the measure and cannot occur in a minor-minimal witness.

## 2. An odds-ratio bound from log-concavity

Write Z=A+xB+yC+xyD with x,y the marked activities, and all four sectors excluding those activities. A positive pair requires theta=AD/(BC)-1>0. A,B,C,D are positive at such a witness. For a background edge g define q=P(g|00), b=P(g|10), c=P(g|01), d=P(g|11), with conditioning on the mark occupations. Set u=1-b/q, v=1-c/q.

For any positive mark activities let p_i=P(i), and let K=-diag(w) Hess(log Z) diag(w), normalized entrywise by p_i p_j. The ordinary independent-set polynomial is log-concave on the positive orthant (Anari et al., arXiv:1811.01600). Thus K is PSD, with diagonal 1 and off-diagonal -Cov(X_i,X_j)/(p_i p_j). Equivalently this follows by differentiating Z, using its multiaffinity. Take x,y to zero; the entries of K involving the marks have finite limits since A,B,C>0. In that limit K_ef=-theta, K_eg=u, K_fg=v, and the background block is the normalized negative Hessian of log A.

The covariance inequality in section 1, taken in this same limit, gives theta <= q*u*v/(1-q). The signs imply u,v>=0 and this inequality makes them strictly positive. PSD of the principal 3x3 submatrix gives

1-theta^2-u^2-v^2-2*theta*u*v >= 0.

Since u^2+v^2>=2*u*v, we obtain u*v <= (1-theta)/2. Therefore

theta <= q/(2-q) <= w_g/(2+w_g).

The second inequality uses the injection from independent sets containing g to those not containing g, by removal of g. It implies q<=w_g/(1+w_g) in the deleted-mark graph. These inequalities hold for EVERY background edge. In particular, with k background edges and rank r0 of the graph/matroid after deleting both marks, summing q>=2*theta/(1+theta) gives theta <= r0/(2*k-r0). All statements are necessary, not sufficient, and are conditional on the minor-minimal assumption.

There is also a combined inequality. In the limiting PSD matrix K take vector U with entries 1 at e and f, zero elsewhere, and vector V with entries q_g on background edges and zero at the marks. Then U^T K U=2(1-theta) and V^T K V=s-Var(N), where N is the number of selected background edges under A and s=E[N]. Furthermore U^T K V=sum_g q_g(u_g+v_g)>=2 sqrt(theta) sum_g sqrt(q_g(1-q_g)). Cauchy-Schwarz for a PSD matrix therefore gives

theta <= (s-Var(N))/(s-Var(N)+2*(sum_g sqrt(q_g*(1-q_g)))^2).

An entirely rational (weaker) version replaces the denominator's second term by 8*(sum_g q_g*(1-q_g))^2, since sqrt(z)>=2z for 0<=z<=1/4.

## 3. An exact three-edge diagnostic

Conditioning on g=1 and g=0 separately gives

(1+theta)*q*d <= b*c,
(1+theta)*(1-q)*(1-d) <= (1-b)*(1-c).

These are division-free identities from the two conditional Rayleigh differences. They are valid even for vanishing conditional sectors. Combined with the previous section they require q>b,c and, in a simple graphic matroid, d<b,c (because b,c>0). Every background edge must therefore be strictly suppressed by either mark and further suppressed by the other. A proof that some edge cannot obey these constraints in a graphic minimal witness would settle the conjecture. No such proof is supplied.

## 4. Control and limitations

Independent exact enumeration of all 2^17 subsets of Guo's graph at lambda=1/100, then complementing connected spanning subsets to cographic independent sets, reproduced the published covariance 9.438685544466865e-10. All 90 conditional pair checks for the marked triples were nonpositive; all 15 background edges were negatively correlated with both marks. The odds excess was 2.0560271877799077e-8, versus the strongest per-edge upper bound 0.02396527011495757 (minimum over all background edges). The sum bound using expected background size was 0.49860706830887525; the combined rational bound was 0.1924045672667419. These are exact rational checks (decimals displayed for readability), not a demonstration of minor-minimality over all weight assignments. Weighted K4 forest control also passed. Reproduce with `python research/finite-fugacity/check.py`.

This result is a constraint and an explicit limitation: these necessary conditions and matroid log-concavity alone cannot resolve the graphic conjecture, since the cographic positive control also satisfies them. The needed additional input must distinguish graphic from cographic structure. No claim of mathematical novelty is made without a wider priority search.

References:
- Anari, Liu, Oveis Gharan, Vinzant, Log-Concave Polynomials III, https://arxiv.org/abs/1811.01600
- Mani, An extension of matroid rank submodularity and the Z-Rayleigh property, EJC 18 (2011) P113. Prior minor-minimal structural criteria; not the same as the numerical bounds here.
- Guo, Counterexamples to negative correlation in the random-cluster model for 0 <= q < 1, https://hexagonmath.org/2611.01368v1 (AI-generated preprint, not human-verified).
