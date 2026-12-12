# A nearly linear lower bound for knights against a lone king

**Abstract.** Fix a white king and $p$ white knights anywhere on a square board. Uniformly in the board size and for either side to move, at most

$$O\!\left((p+1)^2\log^{40}(p+2)\right)$$

starting squares of the black king are wins for White. Thus if $p=o(n/\log^{20}n)$ the winning fraction tends to zero, uniformly over White's placement on the $n\times n$ board. The proof uses Muxi Li's local escape certificates. Instead of assigning a separate scale to each triple of knights, we charge motion to the whole army and choose a route by averaging over its possible endpoints.

## 1. Game and local input

We use [Li's game and notation](https://arxiv.org/abs/2612.15793v1) for [Beasley's finite-board questions](https://www.jsbeasley.co.uk/besn/s8.pdf#page=8). Kings step in any of eight directions. A knight jumps by a signed permutation of $(1,2)$. Black may capture an undefended knight. Positions must be statically legal, including Black being out of check if White moves first. Stalemate and infinite play are draws. No move limit or reachability condition is imposed. The question is whether White can force mate.

Li proved a uniform escape theorem for fixed $p$ and a quantitative result up to $p^3\le 6(1-\eta)\log n/\log\log n$. His Section 7 asks whether the dependence between overlapping triples can be used. Our argument uses the fact that White moves just one piece at a time, even in a large army.

Write $H=10^9$. Until we count starting squares, lengths are in units of $H$ squares. Write $x$ for the black king and $W_i$ for the white labels, with $W_0$ the white king. Keep all $P=p+1$ labels, even following a capture. A captured label is frozen at its position **at the beginning of the elementary step in which it was captured**. This convention concerns estimates at step boundaries only. The captured piece plays no further role on the board.

Let

$$g(z)=\max(|z_1|,|z_2|)+\tfrac12\min(|z_1|,|z_2|),\qquad d_i=\|W_i-x\|_\infty.$$

The vertices $E$ of the $g$-unit ball are the four axial unit vectors and $(\pm2/3,\pm2/3)$ with independent signs. Set $v=0.999$ and $e_0=10^{-5}$.

**Elementary step.** Suppose Black is to move, at distance at least 2 from every edge, and within distance $10^4$ in the sup norm there are at most two knights and no king together with a knight. For any requested $u\in E$, Black can either draw or complete a positive number of rounds (a black move and a white reply), ending with

$$
g(\Delta x-u)\le e_0,\qquad
\tfrac58 g(\Delta W_0)+\tfrac38 g(\Delta W_i)\le v\quad (1\le i\le p),\qquad
\sum_i g(\Delta W_i)\le 3v. \tag{1}
$$

The sum includes the white king, $i=0$. A draw includes a run that continues indefinitely with legal moves. Only surviving pieces have to obey the local population restriction. Our strategy enforces it even with frozen labels. Throughout, local safety means this restriction holds at each elementary **start**. Inside an elementary step Li's strip strategy handles approaches and captures.

**Justification of the strengthened estimates.** Use the proof of [Li, Proposition 4.1](https://arxiv.org/pdf/2612.15793v1#page=6). That proof uses the separation from the centres at the start only to infer the stated local population restriction. The strategy selects the local group once per run. The strip tests, duration estimate, displacement error and legality argument are unchanged.

For clarity, work in ordinary squares in this paragraph. Use either weights $5/8,3/8$ on a king and knight or weights $1/3$ on **every** label including the white king. For the labels surviving the run, bound the weighted sum of individual $g$-displacements. In Li's interval between first and last contact, each selected piece has displacement at most $A+510$, for signed progress $A\ge-200$. The number of moves by other pieces is at most $0.39A+200$ by Li's (14). In the first weighting, selected weight is at most $5/8$ and one external move costs at most $15/16$. In the second these bounds are $2/3$ and $5/6$. So the two upper bounds are

$$
\tfrac58(A+510)+\tfrac{15}{16}(0.39A+200),\qquad
\tfrac23(A+510)+\tfrac56(0.39A+200).
$$

Both are at most $0.992A+1000$. There is no factor depending on the number of external pieces. The remaining at most four intervals each have $T\le A+1$ rounds with $A\ge0$ and cost at most $(15/16)T$. Each of at most two exceptional rounds costs at most $15/16$ and has progress at least $-3/2$. By the triangle inequality the total cost is at most $0.992(H+2)+2000<vH$. This also covers no contacts by omitting the contact interval. Labels frozen this step contribute zero. Rescaling gives (1).

We can now work with an abstract adversary. It chooses any outcome of (1) after seeing the requested direction. Our strategies will ensure the local population condition at every elementary start. Section 5 checks the edges. As in Li, a first invalid request could be followed by artificial exact steps with stationary labels. Our bounds exclude that first invalid request.

## 2. A fixed starting scale

We first build steps that can tolerate a large **constant** number of nearby labels. This part is independent of $p$. It uses a moving centre and the single-centre detour in [Li, Lemma 5.1](https://arxiv.org/pdf/2612.15793v1#page=8).

Put $J=61$, $q=10^{20}$, $h_i=q^i$ for $0\le i\le J$, and $k_i=2^{i-1}+1$ for $1\le i\le J$. Let $B=10^8$. For $1\le i\le J$ use radii

$$a_i=10^4h_{i-1},\qquad R_i=5B h_{i-1}.$$

Put $a_{J+1}=(20/3)h_J$. The level 1 condition is that no king-knight pair is within $R_1$ of $x$. For $i\ge2$ the level $i$ condition is that at most $k_{i-1}$ labels lie within $R_i$. All population tests use closed sup-norm balls about $x$.

**Low-level claim.** At level $i\ge1$, assume the conditions through $i$ and at most $k_i$ labels within $a_{i+1}$. For any $u\in E$, a step of $h_i$ elementary steps can end with all conditions through $i$ restored and

$$g(\Delta x-h_i u)\le e_i h_i,\qquad e_i=e_0+1.5\cdot10^{-6}i<0.00025.$$

It is locally safe throughout. The outer population bound is a starting hypothesis only.

**Proof.** Fix the labels initially within $a_{i+1}$. During the whole step the relative displacement of any label is at most $(1+e_0+3v)h_i<4.001h_i$, so outsiders cannot enter $R_i$. For $i=1$ use the $5/8,3/8$ centre of the selected king-knight pair if present. If absent, two selected knights alone are safe and the level 1 condition is automatic.

For $i\ge2$ pad the selected list to size $k_i$ with stationary dummy points if needed. Sort the coordinates separately and let each coordinate of $C$ be the average of the middle three ranks. If more than $k_{i-1}$ selected labels are within $r$ of $x$, then $g(x-C)\le1.5r$. Indeed, among $2s+1=k_i$ entries at least $s+2$ are in both coordinate intervals, so the middle three ranks in each sorted list lie in the corresponding interval. For a king-knight pair the same implication holds if both are within $r$.

Each elementary step moves $C$ by at most $v$ in $g$. For the sorted centre, sorting two real lists cannot increase the sum of absolute differences, by uncrossing inverted pairs. Thus $3|\Delta C_x|\le\sum|\Delta W_{i,x}|$, and likewise for $y$. To see that combining different ranks costs nothing, use

$$3\bigl(|\Delta C_x|+\tfrac12|\Delta C_y|\bigr)\le\sum_i g(\Delta W_i)\le3v$$

and interchange the axes.

Write $h=h_{i-1}$. We must keep the level $i$ condition at the **smaller** radius $a_i$ at every child-step start and restore it at $R_i$ at the end. This is just what the level $i-1$ claim needs as its outer bound. When $i=1$, a child is elementary and at most two selected pieces are near. The smaller pair condition suffices.

If $g(x-C)<8Bh$, first request directions away from the centre until $g(x-C)\ge8Bh$. At each child start take a supporting functional for $x-C$ and a vertex attaining 1 on that functional. At zero take any such pair. This increases the distance by at least $(1-v-e_{i-1})h\ge0.00075h$. During the first $3\cdot10^7$ children, relative motion is less than $4.001\cdot3\cdot10^7h<R_i-a_i$, so the initial count suffices. After that, if still moving outward, centre distance exceeds $1.5a_i$. The outward phase costs at most $1.1\cdot10^{12}$ children.

Now follow $u$ while $g(x-C)\ge (8B+3)h$. The relative vector changes by at most $2h$ per child. At a first interruption the distance is between $8Bh$ and $(8B+3)h$. If fewer than $720000B$ children remain, move outward to the end. Otherwise use Li's single detour of $720000B$ children and resume $u$. The detour keeps distance at least $5Bh$ and ends with projection greater than $10Bh$ along a supporting functional for $u$. This projection then increases. In particular the final distance is at least $8Bh>1.5R_i$.

Here are the detour estimates to specify exactly what is used. In relative coordinates go radially to radius $11Bh$, then along that octagon to $11Bh u$. The reference path has $g$-length at most $179Bh$. Split into 720000 equal-length parts. For each part, over $B$ children aim at the next relative waypoint using the centre at batch start. If the tracking discrepancy is at most $(v+e)Bh$, where $e=e_{i-1}+8/B$, the target is within $(v+e+0.00025)Bh<Bh$. Express the normalized displacement in the convex hull of $E$ and round the eight counts to integers summing to $B$, with error at most one each. Displacement error is at most $eBh$. The centre adds at most $vBh$, closing the induction from discrepancy zero. Within a batch the distance is at least $(8-v-e-2)Bh\ge5Bh$. This construction uses only the current state.

At most $7.4\cdot10^{13}$ child directions changed. Each change costs at most $2h$ in displacement. Dividing by $qh$ gives the claimed error increment. All smaller conditions are restored by the child steps. This proves the claim.

Consequently, writing $s_0=2h_J/3$, $D_0=h_J$ and $M_0=10^{18}$, we have a base step with the following properties.

* Assume the low-level conditions and at most $M_0$ labels within $10s_0$. This is sufficient because $M_0\le k_J$.
* For any sign vector $u\in\{-1,1\}^2$, request $(2/3)u$ in the claim. The displacement in $D_0$ elementary steps differs from $s_0 u$ by at most $s_0/4$ in the sup norm. All low-level conditions are restored.
* At every elementary endpoint during this step, displacement from its start is at most $2s_0$, since $(1+e_0)h_J<2s_0$.

## 3. Two averaging estimates

Define $f_a(t)=\min(1,a/t)$ for $t>0$ and $f_a(0)=1$. Let $r\ge10$ be an integer and fix a sign vector $u$. Partition $ru+[-r/8,r/8]^2$ into $(2r)^2$ squares of side $1/8$. Choose $Y$ uniformly from their centres. For fixed $w\in\mathbb R^2$,

$$
\Pr\{\operatorname{dist}_\infty(w,[0,Y])\le13\}
\le 16f_{20}(\|w\|_\infty),\qquad
\mathbb E f_{23}(\|w-Y\|_\infty)\le384/r. \tag{2}
$$

Equivalently, sample a continuous uniform point $Z$ in the large square and take the centre $Y$ of its cell. These differ by at most $1/16$ in the sup norm. For the first inequality put $d=|w_1|=\|w\|_\infty$ after exchanging axes. Only $d>20$ needs consideration. If the segment to $Y$ comes close, the segment to $Z$ comes within $13+1/16$. Thus $|w_2-w_1Z_2/Z_1|\le(13+1/16)(1+9/7)<30$. Conditional on $Z_1$, this restricts $Z_2$ to an interval of length at most $60(9r/8)/d$. Divide by $r/4$. For the second inequality, $f_{23}(\|w-Y\|_\infty)\le f_{24}(\|w-Z\|_\infty)$. The probability that $\|w-Z\|_\infty\le t$ is at most $\min(1,64t^2/r^2)$. Integration of the tail of $1/\|w-Z\|_\infty$ gives expectation at most $16/r$.

## 4. Larger scales

Set $C=10^6$. While $M_{j-1}<P$, define successively for $j\ge1$

$$
b_j=\min\left(\left\lfloor\frac{M_{j-1}}{10^9 2^j}\right\rfloor,
\left\lceil\frac{P}{M_{j-1}}\right\rceil\right),\quad
M_j=b_jM_{j-1},\quad r_j=C b_j,\quad
s_j=r_j s_{j-1},\quad D_j=2r_j D_{j-1}. \tag{3}
$$

Stop at $L$ with $M_L\ge P$. Each $b_j\ge2$ by induction from $M_0$. Notice $D_j/s_j=(3/2)2^j$. A step of level $j$ consists of $2r_j$ child steps and lasts $D_j$ elementary steps.

The new level $j$ condition is

$$V_j=\sum_{i:d_i\le4s_j}f_{20}(d_i/s_{j-1})\le0.01M_{j-1}. \tag{4}$$

It controls angular obstruction from the start. We will restore it by averaging over a two-dimensional square of endpoints.

**High-level claim.** Suppose all low-level conditions and (4) through level $j$ hold, with at most $M_j$ labels in the ball of radius $10s_j$. For any sign vector $u$, a locally safe level $j$ step restores these conditions, except for the outer population hypothesis. Its displacement differs from $s_j u$ by at most $s_j/4$ in the sup norm. Its excursion at elementary endpoints is at most $2s_j$. Along either signed coordinate the step never retreats more than $13s_{j-1}/4$ behind the start, for $j\ge1$.

**Proof.** The base step was proved in Section 2. At a higher level use units of $s_{j-1}$, start at the origin, and write $r=r_j$, $M=M_{j-1}$. Record the initial locations $w_i$ of the at most $M_j$ labels within $10r$. For a target $Y$ as in (2) let $N$ count these locations within 13 of the segment and let $Z=\sum_i f_{23}(\|w_i-Y\|_\infty)$ over the recorded labels. Only locations within $4r$ can count toward $N$. By (2) and (4),

$$\mathbb E N\le0.16M,\qquad \mathbb E Z\le384 M_j/r=0.000384 M.$$

There exists a single $Y$ with $N\le M/2$ and $Z\le0.005 M$, since the sum of the two Markov bounds is less than one. Choose it **before** seeing any replies.

Track the reference points $tY/(2r)$, $t=0,\ldots,2r$. In each coordinate independently choose the sign pointing to the next reference point, breaking ties arbitrarily. The tracking error at every child endpoint is at most $5/4$. Indeed the gap before moving is at most $5/4+9/16$, and the signed advance lies in $[3/4,5/4]$. The final error from $ru$ is at most $r/8+5/4\le r/4$. The bounds on excursion and retreat follow from the straight segment, this tracking error, and the excursion at most 2 within a child.

It remains to justify every child request against moving labels. At any prefix the number of labels that have ever moved more than one unit from their initial locations is at most

$$3D_j/s_{j-1}=4.5\cdot 2^j r\le 0.0045M. \tag{5}$$

This charges total variation from (1), and uses (3). At a child start, a label within 10 of the king that has not moved more than one must have been within $10+1+5/4<13$ of the segment. Such a label was recorded. Thus the outer bound $M$ holds for every child. All smaller conditions are restored by induction, so this argument applies successively.

At the final endpoint, any label counted in (4) that moved at most one also started within $10r$. Its distance to the king is at least $\|w_i-Y\|_\infty-1-5/4$. Hence its contribution is at most $f_{23}(\|w_i-Y\|_\infty)$. Including (5), the new $V_j$ is at most $0.005M+0.0045M<0.01M$. This completes the induction.

## 5. Entering from the boundary and staying on the board

Here are sufficient conditions on the initial square, before either side has moved.

1. No white piece is within $100s_0$.
2. For each $1\le j\le L$,
   $$U_j=\sum_{i:d_i\le100s_j} f_{100}(d_i/s_{j-1})\le0.001 M_{j-1}.$$

Assume $n-1\ge100H s_L$. Choose the signs of a diagonal pointing toward the middle in both coordinates, with either choice at a tie, and retain them throughout the entry. Allow an initial white move if necessary. First make $\lfloor8H s_0\rfloor$ ordinary diagonal black moves with white replies. These are legal since the initial separation is greater than $100s_0$ and each round closes it by at most $3/H$. This gives clearance greater than $7s_0$ and all low-level conditions.

For $j=1,\ldots,L$ in order, take six level $j$ steps in the chosen direction. Before the first step at each such level, the king has shifted at most $9s_{j-1}$ from the initial square. The sum of label displacements is at most $100\cdot2^{j-1}s_{j-1}$. These follow by adding the initial walk, the optional white move, and the bounds $6(5/4)s_i$ and $18D_i$ for each earlier level, using $s_i/s_{i-1}\ge2\cdot10^6$. The same bounds with subscript $j$ hold before any of the six steps at that level.

Consequently at most $100\cdot2^{j-1}$ labels have shifted more than $s_{j-1}$ before entering level $j$. All other contributions to $V_j$ are bounded by their contributions to the initial $U_j$, since distances changed by at most $10s_{j-1}$. This gives $V_j\le0.01M_{j-1}$. Before each step at level $j<L$, any label now within $10s_j$ either contributed 1 to the initial $U_{j+1}$ or shifted more than $s_j$. The count is at most $0.001M_j+100\cdot2^j<M_j$. At the top, $M_L\ge P$ suffices. Every smaller condition has been restored.

In each coordinate, clearance from the edge behind the king increases by at least $6(3/4)s_j$ over six steps. During a step the retreat bound $13s_{j-1}/4$ leaves clearance greater than 2. The edge ahead is safe because its initial distance was at least $(n-1)/(2H)$ and the total excursion through entry is below $12s_L$. The king finishes entry with clearance greater than $4s_L$, also when $L=0$.

Finally take top-level steps forever, choosing both signs toward the entry endpoint. At each completed step the sup distance to that endpoint is at most $5s_L/4$, by the signed displacement bounds. At intermediate elementary endpoints the distance is at most $(5/4+2)s_L$. Thus every elementary request has the required edge clearance. Every completed elementary step has positive duration. This proves escape.

## 6. Counting and asymptotics

When $n-1<100H s_L$, all squares together number $O((H s_L)^2)$. Otherwise count failures of the entry conditions. At most $O(P(Hs_0)^2)$ squares fail the first. For a fixed white label the sum of its contributions to $U_j$ over all starting squares is at most

$$1+8(100H s_j)(100H s_{j-1}),$$

by counting the $8t$ lattice points at positive integer sup distance $t$ on the unscaled grid. Thus the number failing the second condition is at most

$$O\!\left(P H^2 \sum_{j=1}^L \frac{s_j s_{j-1}}{M_{j-1}}\right)=O((H s_L)^2).$$

Indeed each summand equals $s_j^2/(C M_j)$, and successive terms grow by a factor $C r_j$. Also $P s_0^2\le M_0 s_L^2$. This proves the count in terms of $s_L$.

If $L>0$, then $M_L<2P$. Before the final level, $M_j\ge M_{j-1}^2/(2\cdot10^9 2^j)$. It follows that $\log_{10}M_j\ge6\cdot2^j$ for $j<L$, since $\log_{10}M_0=18$ and $\sum_{i\ge1}(10+i)/2^i=12$. Therefore $2^L=O(\log(P+1))$. As $C<2^{20}$,

$$s_L=s_0 C^L M_L/M_0=O(P\log^{20}(P+1)).$$

This proves the stated bound, including $L=0$. At least $n^2-9P$ starting squares are legal for a fixed statically legal placement of White, since each piece excludes at most its own square and eight attacked squares. The assertion about the winning fraction follows.

## Scope and credit

The constants are very large. This argument does not locate a transition board size for any fixed material. Its local chess input is Li's computer-assisted proof, specifically the four strip certificates in Section 3 and their application in Section 4. The new argument concerns simultaneous control of the labels, the selection of routes at growing scales and the count of exceptional starts. The motivating three-knight conjecture is [Václav Kotěšovec's comment on OEIS A227437](https://oeis.org/A227437). Its eventual failure of a general win already follows from Li's Theorem 1.1. The maximum mate length over winning positions is a different quantity.
