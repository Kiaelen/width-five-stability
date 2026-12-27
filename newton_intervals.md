# Positive falling-factorial coefficients for prescribed row and pair counts

This note uses the labelled configurations and the template construction of Appendix B of *Sharp stability in the five-column limited augmented Zarankiewicz problem*. The result below is a consequence of the template bounds. Its proof uses no numerical enumeration.

Fix an integer $d\ge 0$. For $n\ge 0$ set $m=14+8n+d$ and $q=11+9n+d$. Count a maximum rectangle-free base together with a family of $q$ admissible disjoint unordered pairs. The rows and columns are labelled. The pairs have neither labels nor orientations.

Let $A,B,C$ be the forced column blocks of sizes $2,2,1$. Put $H=A\cup B$, $X=A\cup C$ and $Y=B\cup C$. A row is whole if its occupied support equals $H,X$ or $Y$. A standard pair joins two whole rows under one of the rules

$$
(H_A,Y_C),\qquad(H_B,X_C),\qquad(X_A,Y_B),
$$

where the subscript gives the block containing the endpoint. Write $R$ for the number of nonwhole rows, $J$ for the number of pairs with at least one occupied opposite corner, and $K$ for the number of nonstandard pairs.

## Claim

Fix a set $\mathcal S$ of allowed triples $(R,J,K)$, independent of $n$. Suppose some configuration at some order has statistics in $\mathcal S$. Let $C_{d,\mathcal S}(n)$ count such configurations and normalize by

$$
C_{d,\mathcal S}(n)
=15m!\,2^{m-10}\frac{(3n)!}{n!(n+d)!}\,Q_{d,\mathcal S}(n).
$$

Write $A_0$ for the first nonnegative integer $n$ giving a positive count and $D_0$ for the degree of $Q_{d,\mathcal S}$. In the basis $(n)_j=n(n-1)\dotsm(n-j+1)$ the coefficient of $(n)_j$ is strictly positive precisely for

$$
A_0\le j\le D_0,\qquad
0\le A_0\le d+1<d+2\le D_0\le 2d+7.
$$

All other coefficients vanish. In particular every nonempty class, even a single prescribed triple, has positive coefficients at both $d+1$ and $d+2$.

## Proof

In the template of Appendix B mark the ten rows with base pairs, the nonwhole rows, the whole rows based at the singleton column, and all rows incident with nonstandard pairs. Every nonstandard pair is recorded. Thus $R,J,K$ are fixed by the template, and a restriction to $\mathcal S$ simply selects a subset of templates.

For a retained template with $b$ marked rows, write $L$ for the first $n$ at which it occurs. The uniform bound of Proposition B.2 gives $L\le d+1$. By the factorial formula and the denominator cancellation in Appendix B the template contributes a polynomial of degree

$$
D=d+b-K-3\le 2d+7.
$$

The factors after cancellation are linear with positive slopes, times a positive constant. They are all positive at $L$ since each required row count is nonnegative there. The polynomial vanishes at $0,\ldots,L-1$. Removing one factor for each such root and absorbing its slope into the constant leaves $(n)_L B(n-L)$, where every ordinary coefficient of $B$ through its degree is positive. The identities

$$
x(x)_i=(x)_{i+1}+i(x)_i,\qquad
(n)_L(n-L)_i=(n)_{L+i}
$$

give strict positivity at exactly the indices $L,\ldots,D$ for this template.

It remains to show that these intervals overlap. For each marked row $r$, let $e_r$ be its number of endpoints used by nonstandard pairs. Call a row short if its occupied support has at most two columns. The compatibility test in the paper implies that every nonstandard pair at a row of support $H$ has a short partner. Therefore

$$
\sum_{r:\,S_r=H} e_r
\le \sum_{r:\,\lvert S_r\rvert\le 2} e_r
\le \#\{\text{short rows with singleton base}\}.
$$

Both sums are over marked rows. In the union of these two groups the sum of $2-e_r$ is at least twice the number of marked rows of support $H$ plus twice the number of short rows with base pairs. Every other marked row has support size three. It contributes at least one if its base has size two and at least zero otherwise. All ten rows with base pairs are marked, so

$$
2b-2K=\sum_{r\ \mathrm{marked}}(2-e_r)\ge 10.
$$

Consequently $D\ge d+2$. Every interval $[L,D]$ contains $d+1$ and $d+2$. Their union is the interval from the least $L$ to the largest $D$, and the template coefficients are nonnegative. The two endpoints are exactly $A_0,D_0$. This proves the claim.

For unrestricted statistics the four empty cases of Appendix B give $A_0=1$ when $d=0,3$, $A_0=2$ when $d=1$, and $A_0=0$ otherwise. Together with $D_0=2d+7$, this recovers the strict positivity assertion for the total count.

## A template attaining the lower degree bound

The bound $b-K\ge5$ for individual templates is sharp. Take $A=\{1,2\}$, $B=\{3,4\}$ and $C=\{5\}$. In the table a string denotes a set of columns. Each line gives two rows and pairs their only endpoints.

| First base | Support | Column | Second base | Support | Column |
| --- | --- | ---: | --- | --- | ---: |
| 12 | 125 | 5 | 34 | 345 | 5 |
| 13 | 123 | 2 | 45 | 345 | 3 |
| 24 | 124 | 1 | 35 | 345 | 4 |
| 14 | 134 | 3 | 25 | 125 | 1 |
| 23 | 234 | 4 | 15 | 125 | 2 |

In every line the two supports meet in a single endpoint column. There are ten marked rows and five nonstandard pairs. Add $n+2$ rows of support $H$ based at column 1 and $n+2$ based at column 3. Add $3n+6$ rows of support $X$ based at column 1 and $3n+6$ of support $Y$ based at column 3. Each standard matching now has size $3n+6$. Thus $m=26+8n$, $q=23+9n$, $d=12$ and $(R,J,K)=(4,5,5)$. This particular template has degree $d+2$. The sum over other templates with the same statistics can have higher degree.
