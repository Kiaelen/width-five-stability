# Direct counting check for the five-column problem

[newton_direct.py](newton_direct.py) computes labelled counts for one fixed column partition and restores the factor 15 for the total. Its default run uses Python 3.9 or newer and the standard library. It reads no data files and writes the results to standard output. Python optimization flags are rejected.

## Commands

Run the following command for every $d$ from 0 through 6.

    python newton_direct.py

Supply individual values to select a smaller test. The repeated-denominator example runs whenever 6 is selected.

    python newton_direct.py 6

With the accompanying **count_small.py** in the same directory, the following command also compares the two counting methods for $d=0,1,2,3$. Each comparison uses $n=0,1,3,2d+9$ and checks every triple $(R,J,K)$.

    python newton_direct.py 0 1 2 3 --compare

The default run took about 10 seconds in one test with CPython 3.14.8, with site packages disabled. Timing varies by computer. It ends with the line

    Direct labelled counts and finite differences passed.

## What is counted

The rows and columns are labelled. The base is part of the configuration and each pair is an unordered pair of distinct cells. The pairs themselves have no labels. For each $d$, the test evaluates the orders $0\le n\le 2d+10$ with $m=14+8n+d$ and $q=11+9n+d$. It assumes the forced partition of the paper, chooses $A=\{1,2\}$, $B=\{3,4\}$ and $C=\{5\}$, then uses the endpoint compatibility rule and the weights in eighths.

1. Choose the support of each of the ten distinct double bases. List a multiset of nonwhole singleton rows and whole rows based at column 5. This leaves only the four classes of ordinary singleton rows. The original slacks charge at least four to every short row, and nine to a one-cell support. Thus at $d\le6$ there is at most one short row, of support size two. Two truncated triples cannot pair. A single pair involving a short row and a truncated triple is the only possible pair between nonwhole rows.
2. Assign each remaining nonwhole endpoint a request for a specific column on a whole support. Count all assignments with a given vector of requests. Every remaining endpoint on $H$ then needs a partner in column 5 of $X$ or $Y$. The two counts of leftover column-5 endpoints sum to the unused slack. Loop over their possible splits. The number of $H$ rows follows from the occupied cell count. Equal sizes of the two residual sides and the two column-5 balances determine the ordinary row counts.
3. Allocate row labels and inject the requests into actual cells. For a side with $f_1,f_2$ fixed cells and $k$ ordinary rows, let $r_1,r_2$ be the two request counts. If $i,j$ requests use fixed cells, the remaining $e=r_1+r_2-i-j$ requests fix the bases of $e$ distinct ordinary rows. The number of assignments, including the free base choices, is

$$
\sum_{i,j}\binom{r_1}{i}(f_1)_i\binom{r_2}{j}(f_2)_j(k)_e\,2^{k-e}
$$

where $0\le i\le\min(f_1,r_1)$, $0\le j\le\min(f_2,r_2)$ and $e\le k$. A possible request for a column of $H$ is handled separately. The ordinary bases on its own side give two choices, exactly one of which supplies the requested cell. The bases on the other side always supply that cell.

4. The final $X$ and $Y$ sides have equal size $M$, with $t_x,t_y$ unpaired endpoints in column 5. Every bijection is allowed. Exactly $a$ pairs use column 5 at both ends in

$$
\binom{t_x}{a}(t_y)_a(M-t_y)_{t_x-a}(M-t_x)!
$$

of these bijections. The number using column 5 at either end is $t_x+t_y-a$, which increments both $J$ and $K$.

Repeated listed singleton rows contribute multiplicity factorials in the label count. Their product divides $d!$ since every listed singleton row costs at least one unit. The script multiplies by $d!$ during aggregation and verifies exact division at the end. It merges identical arithmetic expressions while preserving their multiplicities.

## What is tested

The direct sum uses integer counts. Only after counting does the program divide by $15m!2^{m-10}(3n)!/[n!(n+d)!]$, with the 15 cancelled for one partition. If $F$ denotes this normalized sequence, the coefficient of $(n)_j$ is its $j$th forward difference at zero divided by $j!$. The three extra orders beyond interpolation test vanishing higher differences. The program checks the predicted leading coefficients, the four exceptional zeros for the total, nonnegativity by statistics, and the [interval of positive coefficients](newton_intervals.md) for every observed triple.

| $d$ | Row profiles | Balanced requests | Distinct triples $(R,J,K)$ | $C_d(0)$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 0 |
| 1 | 17 | 26 | 3 | 0 |
| 2 | 163 | 389 | 8 | 38,564,886,321,561,600,000 |
| 3 | 1,135 | 4,160 | 17 | 0 |
| 4 | 6,360 | 35,170 | 31 | 30,051,467,846,224,843,898,880,000 |
| 5 | 30,304 | 248,072 | 50 | 5,108,296,381,017,990,585,384,960,000 |
| 6 | 127,106 | 1,512,710 | 78 | 10,684,215,816,833,180,845,788,364,800,000 |

The balanced-request totals count distinct intermediate cases before aggregation. At $d=6$ there are 14,010 such cases with a short row, including 360 with a pair between nonwhole rows.

### A repeated denominator

At $d=6$ the script constructs three labelled grids at $n=0,1,6$ and checks the base, endpoint matching and original conditions (C2) and (C3) on the cells. The ten base-pair rows are the marked rows. Both shifts are 1, both ordinary side counts are $3n+4$ and all three standard matching sizes are $3n+5$. Apart from the constant $1/10!$, the rational expression before normalization to a polynomial is

$$
\frac{(3n+5)^2}{(n+1)^2}\prod_{i=1}^5(3n+i).
$$

Multiplication by $\prod_{j=1}^6(n+j)$ removes one copy of $n+1$. The factor $3n+3$ removes the other, leaving a factor 3. The program compares this polynomial with the directly normalized contribution of that ordered template at all 23 tested orders.

These are finite checks of consequences of the mathematical argument. No general counting theorem or limiting distribution is certified by this program.
