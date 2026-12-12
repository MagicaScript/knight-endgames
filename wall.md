# Two rows of knights force mate

**Theorem.** On every $n\times n$ board with $n\ge6$, White can place a king and $4\lceil n/4\rceil$ knights so that, with White to move, **every legal starting square of the black king loses**. Mate takes at most

$$
2\lceil n/4\rceil(n-5)
$$

White moves. There is no move-count rule. In particular the least army capable of this form of general win has order $\Theta(n)$ by the [escape bound](escape.md).

The placement of White's pieces precedes the choice of the defending king's square. We do not give White the ability to install a wall from an arbitrary opening position. A legal start has no overlap, no adjacent kings and Black out of check.

The idea of advancing a wall appears in [D M's 2019 answer on Chess Stack Exchange](https://chess.stackexchange.com/questions/19503/knights-necessary-to-mate-king-on-large-finite-board). That answer suggests a sparser arrangement with a mobile reserve. We use two complete rows of paired files and give a move order which handles captures, the board edges and stalemate.

## Choosing the files

Number files and ranks from $0$ to $n-1$. For each complete block of four files use its middle two. If there is a partial block, add the last two files of the board. Equivalently, take pairs

$$
(a_j,a_j+1),\quad a_j=\min(4j+1,n-2),\quad 0\le j<\lceil n/4\rceil.
$$

These pairs are disjoint even with a one-file tail. Write $C$ for the selected files. Each file differs by one from a member of $C$. Each missing file differs by two from a member of $C$. In a full block this follows by examining the four residues. A tail of one or two has no missing file, and the first of three has the last as its distance-two partner.

Put the white king on $(0,0)$ and a knight in each file of $C$ on both ranks 1 and 2. The king never moves.

- Every square on ranks 0, 3 and 4 is attacked from two ranks away.
- On ranks 1 and 2 the gaps are attacked by knights on the other rank.
- All $n(n-5)$ squares on ranks 5 and higher are legal starts.

## The sweep

![A pair of ranks advancing in front of the white king](wall.svg)

Let $f$ be the fixed front rank, initially 2. The other row moves from rank $f-1$ to $f+1$. In each pair the two knights exchange files, so each delivery is a knight jump to a fresh square. We may choose any order of destinations.

Black starts the sweep on rank at least $f+3$. The fixed row covers **every** square on rank $f+2$. Black can never cross this rank during the sweep. No knight is further forward than $f+1$, so no capture is possible. Each delivery is therefore legal.

The crucial point is the order of play.

1. If Black stands on rank $f+3$, choose a destination in a selected file one away from Black's file. It is still empty, since otherwise the corresponding knight would already check Black. Deliver it now, giving check.
2. If Black stands higher, make any pending delivery. A sideways step on that same rank is available, since all knights are at least three ranks away. A sideways neighbor exists even at an edge.

These choices never stalemate. On completion, rank $f+3$ is fully attacked. If Black has replied, its new rank is at least $f+4$. The next two ranks of knights are in exactly the same formation with $f$ increased by one. In the last sweep $f=n-4$, so no Black reply can survive completion. There are at most $n-5$ sweeps of $2\lceil n/4\rceil$ deliveries each. For $n=6$ there is only the final sweep.

## A corner with quadratically many winning starts

There is also a construction for a large board and comparatively few knights. Let $m$ be a positive multiple of four and $h=2m$. Assume $n\ge h+3$. Use files $0$ through $m-1$ for a strip and the same paired-file pattern, now of width $m$. Place the two rows on ranks $h$ and $h+1$, moving toward rank 0. Put the white king at $(0,h+2)$.

At file $m+2$, put a stationary column of knights on ranks $0\le y<h$ with $y\bmod4\in\{1,2\}$. These attack every square of file $m$ in this range, including the two ends. None attacks the interior of the strip. The stationary column costs $h/2=m$ knights. The two sweeping rows cost $m$ altogether.

Every square with $0\le x<m$ and $0\le y\le h-3$ is a winning start, for either side to move. Black cannot move through file $m$, including diagonally, since every attainable crossing rank is guarded. The other three boundaries are either board edges or the advancing wall. In the reversed coordinates $y'=h+2-y$, the strip has height $h+3$ and the preceding proof applies without change. An initial Black move remains in the strip or would enter check. No sideways escape is needed outside its width.

With $p=2m$ knights this gives

$$
m(h-2)=p^2/2-p
$$

winning starting squares. For arbitrary $p\ge8$ and $n\ge p+3$, take $m=4\lfloor p/8\rfloor$ and put the at most seven spare knights on rank $h+2$, in files 1 through 7. Their attacks stop at rank $h$, clear of the defending king's region. This proves that the uniform $O((p+1)^2)$ bound has sharp order, even on much larger boards.

## A sharp order for every density away from the endpoints

Let $W(n,p)$ be the largest number of winning starts over legal placements of the white pieces, with the side to move specified in advance. If $p\ge8$ and $T=n^2-p\ge144$, then

$W(n,p)=\Theta(\min\{p^2,T\}).$

Escape gives the first upper bound. Occupancy gives the second. Let $m$ be the largest multiple of four at most $u=\min(p/2,\sqrt{T}/3)$. Then $4\le m$, $m\ge u/2$, $n\ge 3m$ and $2m\le p$. Use the corner of width $m$ and height parameter $h=2m$. Reserve the rectangle $[0,m+1]\times[0,2m+1]$ for play. Its $(m+2)(2m+2)\le 9m^2\le T$ squares leave at least $p$ squares outside. The stationary column and white king use $m+1$ of them. The $p-2m$ extra knights fit in the rest.

Each spare knight is at least three files or five ranks from every black square in the swept region. They cannot block a delivery or cause stalemate. This gives $W(n,p)\ge m(2m-2)\ge m^2\ge\min(p^2,T)/36$.

## Formal verification

[Wall.lean](Wall.lean) uses Lean 4.36.0 and the standard library. Run `lean Wall.lean`.

- `disjoint`, `count`, `cover`, `gaps` and `delivery` check the file construction, including incomplete blocks.
- `legal_delivery` proves that each step moves exactly the intended knight by a legal jump onto an empty square. `same_rows` justifies renaming the rows at the end of a sweep.
- `barrier` proves every legal king reply stays beyond the barrier and cannot capture. `choose` prevents stalemate. `all_starts` supplies a finite winning strategy from every allowed start.

The inductive certificate `Sweep` uses the geometry of these two rows. Black replies are all neighboring board squares free of knight attack. The fixed white king is too far away to affect them. Empty delivery lists only advance the row index. The well-founded recursion decreases the pair consisting of the remaining height and the number of pending deliveries, in lexicographic order. The explicit move bound, corner embedding and asymptotic conclusions are proved in the text.
