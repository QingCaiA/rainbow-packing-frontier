# Packing individually rainbow triangles

**QingCaiA · 13 December 2026**

Research, proof development, Lean formalization and writing with OpenAI Codex. [Theorem index](CLAIMS.md) · [Sources and scope](PRIORITY.md) · [Reproduction](README.md)

## 1. The two competing constructions

A finite simple graph has an arbitrary edge colouring, with $c$ colours **actually used**, $n$ vertices, $e$ edges and $q=\binom n2-e$ missing edges. All triangles in a packing have disjoint vertex sets. Within each triangle the colours are distinct. Different triangles can reuse any colours. Write $\nu$ for the maximum packing size. Put

$$
 P=c-q,\qquad B_m(n)=mn-\binom{m+1}2,\qquad
 C_m(n)=\binom{3m-1}2+n-3m+1.
$$

Use integer parameters $m\ge1$, $d\ge1$, $r\ge0$. A graph with no rainbow triangle is called quiet. A colouring with $\nu<m$ is called admissible for $m$. No properness of the host colouring is required. The function $\mathrm{pr}(K_n,mK_3)$ in the [properly coloured subgraph terminology](https://doi.org/10.1007/s00373-021-02351-4) is exactly the maximum $c$ among admissible colourings of the complete graph.

**Theorem 1.** For every $m,n$ the complete-host maximum is

$$
 \mathrm{pr}(K_n,mK_3)=
 \begin{cases}
 \binom n2 & n<3m-1,\\
 \max\{B_m(n),C_m(n)\} & n\ge3m-1.
 \end{cases}
$$

At $n\ge5m-1$, an admissible complete colouring with $c=B_m(n)$ has a quiet induced set of $n-m+1$ vertices using $n-m$ colours. Thus the other $m-1$ vertices cover every rainbow triangle. We assert no uniqueness at the crossover.

The examples are known. For $n\ge m$, order $n-m+1$ vertices and colour an edge there by its larger endpoint. All edges meeting the remaining $m-1$ vertices receive separate fresh colours. The ordered set is quiet, so the count $B_m(n)$ is attained [Kritschgau, queer, Young and Zhou, Construction 2.1](https://arxiv.org/pdf/2402.18053#page=3). For $n\ge3m-1$, give all edges on $3m-1$ vertices distinct colours. Each subsequent vertex adds one new colour on its edges to all earlier vertices. Only the initial clique can contain rainbow triangles. This is the first construction of [Wu, Zhang, Li and Xiao](https://arxiv.org/pdf/2201.03424#page=6), also valid for our weaker disjointness requirement. A single new colour across a join to a quiet ordered set gives the same count when $n\ge3m$ [Kritschgau et al., p. 4](https://arxiv.org/pdf/2402.18053#page=4). The exact difference is

$$
 C_m(n)-B_m(n)=(m-1)(5m-2-n).
$$

Below $3m-1$ simply give every edge its own colour. The gain of Theorem 1 lies in proving that the larger construction always suffices as an upper bound. In particular, $5m-2$ is the exact start of the linear regime for $m>1$ in the range $n\ge3m-1$.

**Theorem 2.** Suppose $\alpha(G)\le d$ and $\nu<m$. Define
$N_d(m)=\min\{6m-1,5m+d-1\}$. Then for $n\ge1$,

$$
 P \le B_m(n)+(m-1)\max\{0,N_d(m)-n\}.                    \tag{1}
$$

For $n\ge N_d(m)$ the threshold is sharp by the first example. Equivalently $e+c>\binom n2+B_m(n)$ forces an $m$-packing there. This includes arbitrary hosts at $n\ge6m-1$ and the whole range of [Conjecture 1.4](https://arxiv.org/pdf/2402.18053#page=2) if $d\le3$. For unrestricted graphs the question left by this bound is $5m+2\le n\le6m-2$ with $\alpha(G)>n-5m+1$. It begins at $m=4$. The correction term below the cutoff is an upper estimate.

**Theorem 3.** Set $R_m(G)=B_m(n)-P(G)$. Suppose $\alpha(G)\le d$, $\nu<m$, $R_m(G)\le r$ and

$$
 n\ge N_d(m)+1+r,\qquad n\ge m+10r+7.                     \tag{2}
$$

There is a quiet set $W$ of size $n-m+1$ such that, writing $j=q(G)-q(G[W])$,

$$
 R_1(G[W])+j\le R_m(G),\qquad q(G)\le r(r+1).
$$

At $r=0$ the graph is complete, $W$ uses $|W|-1$ colours and every edge meeting its complement contributes a distinct colour absent on $W$. The hole bound for a single quiet graph needs no order condition. The value $r(r+1)$ and the deletion-to-cover deduction have [an earlier proof](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72) in another range. The new input here is the range of the essential-vertex argument. Neither (2) nor (1) is claimed optimal outside the stated sharp cases.

## 2. Deletion losses, including colours supported on several vertices

Write $S$ for the current vertex set. For $x\in S$ write $q_x$ for its number of missing neighbours within $S$ and $s_x$ for the number of colours disappearing upon deleting it. Such a colour is *saturated* at $x$. Then

$$
 \ell_S(x)=P(S)-P(S-x)=s_x-q_x.
$$

Choose a distinct representative leaf for each saturated colour. Two joined leaves make a rainbow triangle with their centre since the base colour occurs off the centre. More generally a row from $v$ into $W$ will use one leaf per chosen colour absent on $W$. In particular the same conclusion holds for two joined leaves of that row. Adjacency of the leaves is always needed.

One basic estimate is $P(S)\le |S|-1$ for a nonempty quiet graph [Li, Ning, Xu and Zhang](https://arxiv.org/pdf/1212.6348#page=2). At a vertex of maximum missing degree $h$ the leaves form an independent set, so they number at most $h+1$. Delete that vertex at cost at most one and induct.

Here and below, let $k=m-1$. Call a vertex essential if its deletion leaves no $k$-packing. Suppose for now $k\ge1$, $\nu<m$ and there is no essential vertex. In particular a packing of size $k$ avoiding any specified centre exists.

**Row estimate.** Let $T$ be a rainbow triangle containing $v$, and $W=S\setminus T$. Take $X$ to be a row of representatives at $v$ into $W$ for colours absent on $W$ and different from all three colours of $T$. If $t=\min_x\ell_S(x)$, then

$$
 |X|-q_v\le L=\min\{3k+d-1,\ \max\{3k,4k+2-t\}\}.       \tag{3}
$$

To prove this, fix a $k$-packing avoiding $v$ and let $H$ be its $3k$ vertices. It meets $T$, so at most $3k-1$ representatives lie in $H$. The others form an independent set or we could add a triangle. This gives the first bound and also gives $3k$ whenever at most one leaf lies outside $H$.

We give the cross count from the [earlier packing paper, §3](https://github.com/QingCaiA/rainbow-triangle-packing/blob/671319952b2ae3e0254a576cf7e8335fab57ec72/PAPER.md) in detail. For distinct $x,u\in X\setminus H$, let $Y$ represent the colours saturated at $x$ in $S$. Let $B=X\cap N(u)$. Each $vub$, $b\in B$, is rainbow, hence $B\subseteq H$. In an old triangle $J$ we have $|Y\cap J|+|B\cap J|\le4$. Indeed five incidences allow two different points from $Y$ and the remaining point from $B$ to be assigned. Replace $J$ by two triangles using $x$ and $v,u$ respectively. This is a contradiction, giving $|Y\cap H|+|B|\le4k$.

From $Y\setminus H$ set aside the missing neighbours of $v$ and the possible single representative of the colour $xv$. For each remaining $y$, $xy$ has colour absent off $x$ and different from $vx$. As $vxy$ cannot augment the packing, $vy$ has colour $vx$. In particular $y\in W$ by the exclusion of the internal palette, and $y\notin X$ by uniqueness. If $uy$ existed, $vuy$ would augment since $vy$ and $vu$ have different colours absent on $W$. These remaining $y$ and the disjoint set $X\setminus B$ together number at most $q_u+1$. Thus

$$
 s_x+|X|\le 4k+q_v+q_u+2.                                 \tag{4}
$$

Interchange $x,u$ and add, using $s_x\ge t+q_x$ and $s_u\ge t+q_u$. This proves (3). Applied to the full saturated row at an uncovered vertex $v$ with $W=S-v$, (4) also gives $t\le3k+1$. Indeed with at most one outside representative we have $s_v\le3k+1$, and with two we get $2t\le4k+2$.

**A triangle through the minimum-loss vertex.** If every loss is at least two, each $v$ lies on a rainbow triangle having a spoke saturated at $v$. Otherwise take two different saturated representatives $x,u$ at $v$. Repeat the proof of (4) with $W=S-v$ and $H=\varnothing$. Here $B$ is empty, and the only prohibited triangles used have a saturated spoke at $v$. The resulting inequalities give $\ell_S(x)+\ell_S(u)+2\ell_S(v)\le4$, impossible. If $\ell_S(v)>d$, the representatives contain an edge, so both spokes can be taken saturated.

Choose a minimum-loss vertex $a$ and such a triangle $abc$. Delete $a$ first. Among the three internal colours at most $\eta=1$ if $t>d$, and at most $\eta=2$ otherwise, can survive this first deletion. All other colours lost from then on have representatives in the two rows of (3) at $b,c$. Each missing edge incident with the triangle is counted once. Consequently

$$
 P(S)-P(S\setminus\{a,b,c\})\le t+\eta+2L.                \tag{5}
$$

This order of accounting matters. Counting three full rows gives a term of size $9k$ even near $t=k$. Merely summing three single-point losses could miss colours supported jointly on the deleted vertices.


## 3. An incidence array off a maximum packing

Fix a $k$-packing on $H$ and write $U=S\setminus H$, $u=|U|=n-3k$. This $U$ is quiet. The following estimates work with this one maximum packing, without assuming that every vertex can be avoided.

**Total loss in a quiet graph.** For any quiet $U$,

$$
 \sum_{x\in U}\ell_U(x)\le u.                              \tag{6}
$$

For $x\in U$ and any remaining $y$, a colour saturated at $y$ can be lost from its saturated list on deleting $x$ only if the edge $xy$ was its only occurrence. Each such edge contributes at most one, and their number is at most $s_x$. Missing neighbours of $x$ have their missing degrees reduced by one. Hence the old sum of losses is at most the new sum plus $2\ell_U(x)$. If some loss is nonpositive, delete that point and induct. Otherwise all losses are at least one. A vertex of loss at least two would have two saturated representatives, and the zero-block version of (4) in §2 contradicts the lower bound one on their losses. So every loss is one. This proves (6), including the empty case.

**The array.** For each $x\in U$ retain one representative of each colour saturated at $x$ in $S$ which is absent on $U$. Denote the target set by $A_x\subseteq H$. For the other saturated colours an edge of that colour within $U$ has to meet $x$, so they are counted among the saturated colours there. Since the missing degree cannot increase upon restriction,

$$
 t\le \ell_S(x)\le\ell_U(x)+|A_x|.                       \tag{7}
$$

Two different tests are available for the same array.

* Two targets of a row $x$ joined by an edge make a rainbow triangle with $x$.
* If $xy$ is an edge of $U$ and $a\in A_x\cap A_y$, then $xya$ is rainbow. Both spoke colours are absent on $U$, and the colour of $xa$ is absent off $x$.

Tests that keep only distinct target counts without the second condition lose the following restriction.

**Four rows.** Take disjoint edges $xy,zw$ of $U$. On every old triangle $J$ the four rows have at most eight incidences in total. If no row fills all three cells this is immediate. Suppose $x$ fills its row. The rows $z,w$ have no common target in $J$ since one would combine with the other two cells of $x$ to replace $J$ by two disjoint triangles. Thus $z,w$ together use at most three cells. This suffices unless $y$ is full too. Then neither $z$ nor $w$ can use two cells because $x,y$ can use the remaining target together. This proves the assertion. No relation between the palettes of the two resulting triangles enters this argument.

To use these rows we need control of their losses. In a nonempty quiet graph either there is an isolated vertex, or there is an edge whose endpoint losses sum to at most two. Choose a vertex of maximum missing degree $h$. If it has at most one saturated colour, use any neighbour. Every vertex has at most $h+1$ saturated colours by independence of the leaves. Otherwise choose two saturated representatives $x,u$, with $q_x\ge q_u$. By (4) with zero blocks, the centre and $x$ have combined loss at most two.

Apply this twice, removing the first pair before the second choice. Restoring one vertex increases any surviving loss by at most one, since at most one old representative was lost and missing degree only increases on restoration. Thus we can take four endpoints of combined original loss at most eight. In the isolated case a point had loss $1-u$ initially, or at most $1-(u-2)+2$ after restoring two vertices. If $u\ge k+3$ either value is at most $2-k$. Now (7) and $|A_x|\le3k$ in the isolated case, or (7) summed with the four-row bound in the other case, give

$$
 t\le2k+2\quad\text{if }n\ge4k+3.                         \tag{8}
$$

**Columns.** Assume only $\alpha(G[U])\le d$. A column on $a\in J$ with more than $d+2$ entries forces each companion column on $J$ to be independent in $U$. Indeed if two joined rows hit the companion, remove those two rows. A joined pair still hits $a$, giving the forbidden augmentation. Every triangle accounts for at most $\max\{u+2d,3(d+2)\}$ entries. Summing (7) and using (6) yields

$$
 u(t-1)\le k\max\{u+2d,3(d+2)\}.                           \tag{9}
$$

In particular, if $u\ge d+6$ and $u>2k$, then $t\le k+d$ by integrality. Equation (9) is the step that uses *all* the losses of the quiet set. Replacing each one by a separate independence bound gives a weaker estimate.

## 4. Proof of Theorem 2

Use the right side of (1) with target $k+1$. Write $N=\min\{6k+5,5k+d+4\}$ and $M=\max\{n,N\}$. The expression is

$$
 F_k(n)=n-1+k\big(M-(k+3)/2\big).
$$

The second piece has slope one. In particular the deletion of a point costing at most one is always affordable, even at the transition.

Induct on $n\ge1$ simultaneously for all targets. For $k=0$ use the quiet bound. For $k\ge1,n\le3$ the trivial edge count suffices. For larger $n$, first use a point costing at most one, if present. Next, if some vertex is essential, delete it at cost at most $n-1$ and decrease the target. The new maximum $M'$ in $F_{k-1}(n-1)$ is at most $M-1$ since the cutoff drops by at least five. Substitution gives $F_k(n)-F_{k-1}(n-1)\ge n-1$.

It remains to have $t\ge2$ and no essential vertex. Delete the triangle of (5), leaving no $k$-packing. For $M'=\max\{n-3,N_d(k)\}$,

$$
 F_k(n)-F_{k-1}(n-3)=M-k+2+(k-1)(M-M').                  \tag{10}
$$

Here $M-M'\ge3$, and it is at least five when $n+1<N$. Thus the allowance is at least $N+2k-1$, with $2(k-1)$ extra in this last case.

If $t\le k+2$ then (3) and (5) bound the cost by
$\min\{6k+2d+t,8k+6-t\}$. The second term is at most $8k+4$, while the average of the two terms is $7k+d+3$. Together these give $N+2k-1$.

If $t>k+2$ the cost is at most $6k+t+\eta$. For $n+1\ge N$, (8) applies and gives a cost at most $8k+4$. When $d\le k+1$ and $k\ge2$, we have $u\ge d+6$, $u>2k$, so (9) also gives a cost at most $7k+d+2$. For $k=1,d=1$ use $t\le4$ and $\eta=1$. This covers both choices of $N$. Finally, if $n+1<N$, the coarse bound $t\le3k+1$ gives cost at most $9k+3$, reduced to $9k+2$ when $d=1$. These fit $N+4k-3$. Induction proves (1).

This proof locates a limitation of the estimates. At $n=5k+7$ a direct induction with the conjectured linear formula would allow $7k+6$ for one triangle. When $t>k+2$, the two-row calculation with $\eta=2$ and (8) allows $8k+4$. In the array two rows can mark the same two targets and the other two rows can mark those same two as well. This uses eight incidences without the particular pair-versus-singleton exchange used in (8). The illustration concerns the local test only. It gives no counterexample to the conjecture. The column argument controls the excess through independence, and does not eliminate it for large $d$.


## 5. The exact complete-host calculation

In a complete host $d=1$. A quiet set has at most one saturated colour at each vertex, so (7) gives $|A_x|\ge t-1$. When $t\ge2$ we have $\eta=1$ and $L\le3k$ in (5). The cost we must finance is therefore at most $6k+t+1$.

We give two supplementary estimates for the array.

1. If $u\ge3$, choose distinct $x,y,z\in U$. Put $B=A_x\cap A_y$. Every $b\in B$ makes $xyb$ rainbow. As in §2, $|A_z|+|B|\le4k$ by replacing one triangle if there are five incidences. Since $|A_x|+|A_y|\le3k+|B|$, we obtain $3t\le7k+3$.
2. If $k=1$ and $u\ge4$, then $t\le2$. Otherwise four rows each hit at least two of the three targets. Divide the four into pairs. Each pair has a common target. Two different common targets give disjoint triangles, so a single target belongs to all four rows. Give each row another target. Two rows have the same other target. Pair those two and use the first target for the remaining pair, a contradiction.

For the special case $k=1,n=6$ we prove $c\le11$ directly. Take a rainbow triangle $abc$ if one exists. The other three vertices form a quiet set $U$ using at most two colours. If each row from $a,b,c$ into $U$ uses at most two colours absent on $U$, there are at most $2+3+6=11$ colours. Otherwise, say $a$ has three. Then $a$ works with any two points of $U$, so $bcv$ fails to be rainbow for every $v\in U$. The edges $bv,cv$ together contribute at most one colour apart from that of $bc$. The graph off $a$ uses at most $2+1+3=6$ colours and restoration costs at most five.

We can now repeat the induction of §4 using $N=5k+3$ and $M=\max\{n,N\}$. For $k=0$ use the quiet bound. For $k\ge1$ and $n\le3k+2$ the trivial $\binom n2$ suffices. Twice the difference between $F_k(n)$ and this trivial bound is $(3k+2-n)(3k-1+n)\ge0$. This leaves $u\ge3$ and, after the special case, $n\ge7$. The two single-point deletion steps in §4 are unchanged.

In the remaining case (10) pays at least $7k+2$, with an additional $k-1$ available when $n=N-1$ and $2(k-1)$ when $n\le N-2$. Check $6k+t+1$ against this budget.

* For $k=1$ use estimate 2.
* For $k\ge2$ and $n\le N-2$ use estimate 1, which yields $t\le3k-1$.
* For $k\ge2$ and $n\ge N-1$ we have $u\ge2k+2$. If $u\ge7$, (9) with $d=1$ gives $t\le k+1$. The sole exception is $k=2,n=12,u=6$, where $6(t-1)\le2\cdot9$ gives $t\le4$. The extra unit at $N-1$ pays for it.

Thus $F_k(n)$ bounds the count at every positive order. For $n\ge3k+2$ it is precisely the maximum of the two lines in Theorem 1. The constructions in §1 give the other direction at all orders, including the empty graph.

For the equality statement suppose $k\ge1$, $n\ge5k+4$ and $c=B_{k+1}(n)$. The upper bound at $n-1$ implies $t\ge k+1$. If no vertex were essential the preceding estimates would give a triangle costing at most $7k+2$. The upper bound off any triangle imposes a loss at least $B_{k+1}(n)-B_k(n-3)=n+2k-1\ge7k+3$. So some vertex is essential. It costs at most $n-1$ to delete and equality must persist for the reduced target. Iteration gives the asserted quiet set. This deduction does not require a classification of the colourings inside it.

## 6. Stability in incomplete hosts

Assume the hypotheses of Theorem 3. Again let $m=k+1$ with $k\ge1$, and suppose that every vertex can be avoided. By (1) at $n-1$ and at $n-3$ for one fewer target, respectively,

$$
 t\ge k+1-r,\qquad
 P(S)-P(S\setminus T)\ge n+2k-1-r
$$

for every rainbow triangle $T$. If $r<k$ then $t\ge2$, and §4 gives a triangle costing at most $N_d(m)+2k-1$. This contradicts (2).

If $r\ge k$, take any rainbow triangle, available because a $k$-packing exists. Use (3) with the lower bound $k+1-r$ for each of its three rows, counting the three internal colours separately. This costs at most $3+3(3k+1+r)$. The lower bound would give $n\le7k+7+4r$, contrary to $n\ge k+8+10r$. The distinction lets the cover argument work even when the residual packing target gets small compared to the deficit.

For an essential $v$, its loss is at most $n-1-q_v$, so
$R_k(S-v)+q_v\le R_{k+1}(S)$. Both conditions (2) persist at $n-1,m-1$. Iterate until the remainder $W$ is quiet. Every removed hole was charged exactly once, giving $R_1(W)+j\le R_m(S)$.

For completeness here is the one-triangle stability input from [the earlier paper, §6](https://github.com/QingCaiA/rainbow-triangle-packing/blob/671319952b2ae3e0254a576cf7e8335fab57ec72/PAPER.md). In a nonempty quiet set write $D=n-1-P$. First $q_v\le D$ for every $v$. If there are saturated spokes at $v$, any representative misses at least $s_v-1$ other representatives off $v$. By induction the deficit off $v$ is at least $s_v-1$. Use $D(S)=D(S-v)+1+q_v-s_v$. For $s_v=0$ use the quiet bound directly on the remainder, with one vertex immediate.

To get $q\le r(r+1)$ whenever $D\le r$, proceed by induction on order. Take a vertex $v$ of maximum missing degree $h\le r$. If $h=0$ we are done. If $s_v\le h$ its deletion reduces the deficit allowance by one and costs at most $r$ holes. Otherwise $s_v=h+1$, so the independent representative set $X$ consists of vertices adjacent to everyone outside $X$. For any neighbour $y$ of $v$ outside $X$, choose a leaf $z$ with $vz$ different in colour from $vy$. Then $zy$ must repeat $vy$, because $vz$ has a colour absent off $v$. Thus $vy$ is itself absent from the saturated palette, and the same reasoning works for every leaf. Delete $v$ and then any $x\in X$. A colour disappearing at the second deletion has to be represented towards one of the $h$ missing neighbours of $v$, since the other leaves repeat all spokes to the indicated common neighbours. The second loss is at most zero, while the first is one. We have spent $2h\le2r$ holes and reduced the deficit allowance by one. The induction closes by $(r-1)r+2r=r(r+1)$.

Finally $q(S)\le j+(r-j)(r-j+1)\le r(r+1)$. At zero deficit the graph is complete and the quiet core is optimal. The difference in the two colour counts then equals the number of edges outside the core, proving the colour assertion of Theorem 3.

## 7. What transfers

The point of the array is the pair of tests in §3. The four-row and column estimates hold for **arbitrary** target sets satisfying the indicated triangle implications. The four-row lemma uses both implications only for its specified rows and pairs. The column lemma uses only the second one and independence off the packing. In either case the proof needs only the absence of the particular one-to-two replacements used there. The formal statements use a maximum packing to supply that absence. The projection to such an array in (7) is specific to disappearing colours. The loss estimate (6) is separate and needs only the quiet remainder.

Choosing representatives, changing viewpoints between rows and targets, and pairing local resources also occur in [prescribed-colour work](https://github.com/QingCaiA/rainbow-friendship-order/blob/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c/PROOF.md). Rotations of triangle packings have older precedents in [Moon](https://doi.org/10.4153/CJM-1968-012-x) and [Allen et al.](https://arxiv.org/pdf/1403.3837#page=8). The application here uses vertex-disjointness in the array, retains all potentially lost internal colours, and pays missing edges in the deletion score. The proof imposes no class-size quotas or minimum colour degrees. It gives no theorem for a packing required to be globally rainbow, and no classification of growth rates for quota problems.
