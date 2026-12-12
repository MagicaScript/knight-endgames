# A linear lower bound for knights against a lone king

**Abstract.** Fix a white king and $p$ white knights anywhere on a square board. Uniformly in the board size and for either side to move, at most

$$O\!\left((p+1)^2\right)$$

starting squares of the black king are wins for White. Thus if $p=o(n)$ the winning fraction tends to zero, uniformly over White's placement on the $n\times n$ board. We strengthen a local estimate of Muxi Li to control the total displacement of the attacking army. At a fixed scale the defending king then follows a strategy for a fractional version of Conway's angel problem. A reflecting map and a visibility window allow an infinite path to stay on the finite board.

## 1. Game and local input

We use [Li's game and notation](https://arxiv.org/abs/2612.15793v1) for [Beasley's finite-board questions](https://www.jsbeasley.co.uk/besn/s8.pdf#page=8). Kings step in any of eight directions. A knight jumps by a signed permutation of $(1,2)$. Black may capture an undefended knight. Positions must be statically legal, including Black being out of check if White moves first. Stalemate and infinite play are draws. No move limit or reachability condition is imposed. The question is whether White can force mate.

Li proved a uniform escape theorem for fixed $p$ and a quantitative result up to $p^3\le 6(1-\eta)\log n/\log\log n$. His Section 7 asks whether the dependence between overlapping triples can be used. The improvement here is the uniform quadratic dependence on $p+1$, which yields a linear lower bound on the material needed for a general win. We use the fact that White moves just one piece at a time to control the total motion of the army. We then charge the changing influence of all the reflected pieces to one bounded deposit budget.

Write $H=10^9$. In Sections 1 and 2, lengths are in units of $H$ squares unless specified otherwise. Write $x$ for the black king and $W_i$ for the white labels, with $W_0$ the white king. Keep all $P=p+1$ labels, even following a capture. A captured label is frozen at its position **at the beginning of the elementary step in which it was captured**. This convention concerns estimates at step boundaries only. The captured piece plays no further role on the board.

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

We can now work with an abstract adversary. It chooses any outcome of (1) after seeing the requested direction. Our strategies will ensure the local population condition at every elementary start. Section 4 checks the edges. As in Li, a first invalid request could be followed by artificial exact steps with stationary labels. Our bounds exclude that first invalid request.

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

Consequently, writing $s_0=2h_J/3$ and $M_0=10^{18}$, we have a base step with the following properties.

* Assume the low-level conditions and at most $M_0$ labels within $10s_0$. This is sufficient because $M_0\le k_J$.
* For any sign vector $u\in\{-1,1\}^2$, request $(2/3)u$ in the claim. The displacement in $h_J$ elementary steps differs from $s_0 u$ by at most $s_0/4$ in the sup norm. All low-level conditions are restored.
* At every elementary endpoint during this step, displacement from its start is at most $2s_0$, since $(1+e_0)h_J<2s_0$.
* By summing (1) over these steps, the sum of sup-norm displacements of **all** labels between the ends of the base step is at most $3vh_J<4.5s_0$.

## 3. A fractional angel

We use the fractional form of [Oddvar Kloster's border-curve strategy](https://doi.org/10.1016/j.tcs.2007.08.006). [Kloster's variations](https://web.archive.org/web/20091202085923/http://home.broadpark.no/~oddvark/angel/variations.html) describe unit steps against a devil that damages half a cell per turn. [Péter Gács, Section 1.1](https://arxiv.org/pdf/0706.2817#page=1) treats distributed damage, and [Cranston, Kinnersley, Milans, Puleo and West, Section 6](https://arxiv.org/pdf/1108.0710v1#page=11) discuss adapting Kloster's proof to fractional damage. [Tesseract and Matthew Bolan](https://math.stackexchange.com/questions/155777/guaranteed-checkmate-with-rooks-in-high-dimensional-chess) used angel strategies for rooks in infinite high-dimensional chess. We give the comparison for the precise form needed here, allowing diagonal moves and staying still.

**Lemma.** The cells of the square grid $\mathbb Z^2$ initially have weight zero and the angel starts at the origin. On each turn a devil deposits nonnegative weights of finite support and total at most $1/4$. The weights accumulate. The angel can always move to a cell at sup distance at most one whose accumulated weight is less than one.

**Proof.** We specify the border-curve facts needed for the adaptation. An oriented path on cell edges agrees outside a finite portion with the northbound line just west of the starting cell. It comes with a set $V$ of cells differing in finitely many places from the western half-plane. We require the following.

* An edge used once has its left cell in $V$ and its right cell outside $V$. An edge used twice is traversed in opposite directions, with both cells in $V$. No edge is used more than twice.
* Across an unused edge both cells have the same membership in $V$. The cells of $V$ are connected by steps across unused edges.

The initial line has these properties. Two elementary consequences are Kloster's extension and shortcut operations.

* At a single traversal, replacing the edge by the other three sides of its right cell adds that cell to $V$ and two edges to the path length. An already used side of that cell was traversed once in the opposite direction. The added cell joins $V$ across the now unused edge.
* If an edge occurs twice, remove the entire subwalk between the two occurrences, including both. This gives a valid path with a superset of $V$. Indeed, join the centres of the adjacent cells by a simple path of centres in $V$ across unused edges. Close it by the step through the repeated edge. The resulting simple lattice polygon passes through no grid vertex, as centres and vertices are offset by $(1/2,1/2)$. It meets the original path only at the two traversals of that edge. Both infinite tails lie outside, so the intervening walk lies inside. Add all cells whose centres are strictly inside the polygon to $V$. The boundary centres already belong to $V$. Except for the repeated edge, each removed edge has midpoint strictly inside. The segment joining the two adjacent cell centres through that midpoint can meet the polygon only at an endpoint, so both centres are inside or on the boundary. A retained edge likewise has no strictly interior adjacent centre. Inside cells connect to the boundary by unused edges, for instance by walking in one coordinate until the first boundary centre. This gives both required properties.

At any stage the angel sits on the right cell of a distinguished edge, the perch. The first perch is on the initial line. Each turn, after deposits, allow any path with these properties whose set contains the previous $V$ and whose past up to and including the perch is unchanged. Choose one minimizing
$$ F_t(\lambda)=L(\lambda)-2\mu_t(V_\lambda). $$
Here $L$ counts excess length over the initial straight line between common tails. It is a nonnegative integer. The measure $\mu_t$ records deposits through turn $t$, omitting each deposit made in a cell already in $V$ just before that update. The old path is admissible. A minimum exists since the finite support gives only finitely many subset weights. For ties maximize $\mu_t(V_\lambda)$. Advance the perch by **one** edge on the chosen path $\lambda_t$. The right cells of consecutive edges are at sup distance at most one.

No singly traversed future edge can have a right cell of weight at least one. Such a cell lies outside $V$ and has never been in it, so all its weight was recorded. Extending at this edge would improve the objective or its tie-break.

We show that no twice-traversed edge lies in the future either. Write $F_t^*=F_t(\lambda_t)$ and start with $F_0^*=0$. Each new deposit counts only outside the previous $V$, so $F_t^*\le F_{t-1}^*$. Suppose an edge in the future of the old perch occurs twice on $\lambda_t$. Shortcut it, saving $l$ edges and obtaining $\kappa$ with enlarged set. If both traversals are in the future this immediately contradicts minimization. Otherwise the first traversal is in the fixed past. Let $i<t$ be the turn at which the perch advanced onto it. Then $\kappa$ was admissible at turn $i$, since the shortcut begins after that turn's old perch and the sets have only grown. The intervening advances give $l\ge t-i$. Hence
$$
F_i(\kappa)\le F_t^*-l+2(t-i)/4<F_i^*,
$$
a contradiction. If the first traversal is on the initial past, including its initial perch, take $i=0$ in the inequality. Here $l\ge t$ and $F_0(\kappa)=L(\kappa)\ge0$ suffices. Thus the next cell can always be used. This proves the lemma.

## 4. Keeping the infinite path on a finite board

Let $S=Hs_0$ in ordinary squares. In this section use units of $S$ for coordinates, set $L=1000P$, and suppose $n-1\ge 10000PS$. For the initial black king and white pieces, let $D_i$ denote their initial sup distances in these units. We will prove that the following two conditions suffice for escape.
$$
D_i>100\quad\text{for every }i,\qquad \sum_i 1/D_i\le 1. \tag{2}
$$

Allow one initial white move if needed. In each coordinate choose the sign toward the middle of the board, breaking ties arbitrarily. Black walks $\lfloor 20S\rfloor$ ordinary diagonal steps in these fixed signs, with white replies. This is safe since the initial separation loses at most $2/S$ in the initial white move and $3/S$ per round. Take the resulting black king as origin, with axes in the chosen signs. The entire square $[0,L]^2$ has clearance at least 19 from every edge. All low-level conditions hold, since every white label has distance greater than 39. Let $W_{i,0}$ denote these new coordinates. In particular
$$\|W_{i,0}\|_\infty\ge D_i-61.$$

A precedent for reflection in a different pursuit game is [Benjamin Gillott, Theorem 1.3](https://arxiv.org/pdf/2504.14265#page=7). For real $a$, put $R(a)=\operatorname{dist}(a,2L\mathbb Z)$. Map a virtual cell $z\in\mathbb Z^2$ to
$$F(z)=(R(z_1/2),R(z_2/2))\in[0,L]^2.$$
This map is $1/2$-Lipschitz in the sup norm. Write $z_0=0$ for the angel's first cell. One virtual turn will use one base step. At the end of turn $t$, let $x_t,W_{i,t}$ be the actual king and the labels, respectively, with $x_0=0$. We will keep
$$
\|x_t-F(z_t)\|_\infty\le5/4,\qquad
\#\{i:\|W_{i,t}-x_t\|_\infty\le10\}\le M_0. \tag{3}
$$

The first inequality is automatic when base steps are available. After the angel chooses $z_t$, direct each of the two signs toward $F(z_t)$ from $x_{t-1}$. The gap in either coordinate is at most $5/4+1/2$, and the signed displacement lies in $[3/4,5/4]$. Thus the error returns to at most $5/4$. The excursion bound of 2 within a base step leaves more than enough edge clearance for every elementary request.

To arrange the second inequality define $[u]_0^1=\max(0,\min(1,u))$ and
$$
\alpha_{i,t}=\min(1,100t/D_i),\quad
\beta_t(z)=[2-\|z-z_{t-1}\|_\infty/L]_0^1,\quad
\phi(d)=[18-d]_0^1.
$$
Before the angel moves at turn $t\ge1$, compute the field
$$
A_t(z)=\frac{\beta_t(z)}{M_0}\sum_i \alpha_{i,t}\,
\phi(\|F(z)-W_{i,t-1}\|_\infty).
$$
Set $A_0=0$. The devil deposits $\max(0,A_t(z)-A_{t-1}(z))$ in cell $z$. Consequently the cumulative weight always dominates $A_t$.

**Budget.** For any label at a given turn, at most 22500 cells contribute a positive term. Indeed $\beta_t>0$ limits each coordinate to an open interval of length $4L$, one period of $R(z_j/2)$. Each half-integer in $[0,L]$ occurs at most twice there. Fewer than 75 half-grid values lie within 18 of the corresponding label coordinate. Thus there are at most $150^2$ cells. The change in the visibility factor is at most $1/L$ from one turn to the next, since the angel takes a step of length at most one. The change in the ramp is at most $100/D_i$. The third factor changes by at most the label displacement, with sum across labels at most 4.5 per base step. These factors lie in $[0,1]$. Bounding positive product changes only where the new term is positive, we get total deposits at most
$$
\frac{22500}{10^{18}}\left(P/L+100\sum_i 1/D_i+4.5\right)<1/4.
$$
At the first turn the ramp alone gives the bound, since it starts at zero. Thus this is an admissible devil.

**Detection.** Any reachable $z_t$ has $\beta_t(z_t)=1$ and $\|F(z_t)\|_\infty\le t/2$. If at the end of this turn a label is within 10 of the actual king, then
$$
\|F(z_t)-W_{i,t-1}\|_\infty\le5/4+10+4.5<17.
$$
So its kernel value is 1. Its initial distance satisfies
$$D_i\le61+4.5(t-1)+17+t/2\le100t,$$
so its ramp is also 1. Each such label contributed $1/M_0$ even before the step. The angel chose a cell of accumulated weight less than 1, proving (3).

At time zero both conditions hold. Inductively, the second condition at time $t-1$ and the restored low-level conditions allow the step at time $t$. The estimates then hold against every sequence of replies. The angel lemma provides a strategy for infinitely many turns. Each completed turn takes positive time, so Black avoids mate.

## 5. Counting exceptional starting squares

If $n-1<10000PS$, the board has at most $(10000PS+1)^2$ squares. Otherwise at most $P(200S+1)^2$ choices of the black king violate the first part of (2). Among the remaining choices, if the second part fails, labels at distance more than $2P$ contribute at most $1/2$ in total. Thus the sum from labels within $2P$ exceeds $1/2$.

For one label, at positive integer distance $k$ in ordinary squares there are at most $8k$ choices, each contributing $S/k$. Summing through $\lfloor2PS\rfloor$ contributes at most $16PS^2$. Summing over all $P$ labels and doubling gives at most $32P^2S^2$ more exceptions. This proves the claimed $O(P^2)$ bound uniformly, including edge and corner starts.

Each white piece excludes at most nine starting squares by occupancy and attack. The legal choices therefore number at least $n^2-9P$, giving the vanishing fraction when $P=o(n)$. In particular any attack that can win from every legal interior placement needs $\Omega(n)$ knights.

## Scope and credit

The constants are large. This argument does not locate a transition board size for any fixed material. Its local chess input is [Muxi Li's computer-assisted proof](https://arxiv.org/abs/2612.15793v1), specifically the four strip certificates in Section 3 and their application in Section 4. The border argument in Section 3 follows [Oddvar Kloster, A solution to the Angel Problem](https://doi.org/10.1016/j.tcs.2007.08.006), with a fractional budget and one-edge advance. The motivating three-knight conjecture is [Václav Kotěšovec's comment on OEIS A227437](https://oeis.org/A227437). Its eventual failure of a general win already follows from Li's Theorem 1.1. The maximum mate length over winning positions is a different quantity.
