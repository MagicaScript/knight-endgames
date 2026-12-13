# Can a sparse lattice of knights force mate?

**There is a largest winning spacing.** This settles the existence question for both infinite armies in [John Beasley's 1997 article, questions 1 and 2](https://www.jsbeasley.co.uk/besn/s8.pdf#page=8). Each maximum lies in $[3,10^{60})$, for either starting turn. Its exact value is open. The proof does not assume that winning spacings form an interval.

[Read the paper](Lattice-Knights.pdf) · [Download the offline study](https://github.com/MagicaScript/knight-endgames/raw/refs/heads/main/lattice/Strategies.html) · [LaTeX source](Lattice-Knights.tex)

## How quickly can White win?

Black has a lone king at the origin of the integer plane. Place a white knight at every other point of $s\mathbb{Z}^2$. In the second game replace the knight at $(s,0)$ with the white king. On each turn move one man. Black may capture an unguarded knight. Checkmate wins, while stalemate and infinite play draw.

The entries count White moves up to and including mate against best defense.

| Spacing | White army | White starts | Black starts |
| ---: | --- | ---: | ---: |
| 2 | Knights | 3 | 3 |
| 2 | Knights and king | 3 | 2 |
| 3 | Knights | 4 | 4 |
| 3 | Knights and king | 4 | 4 |

Open the downloaded [study](Strategies.html) in a browser with HTML5 and ES2020 support. Select a starting position, play White's strategy and choose any legal reply for Black. The study runs offline with no dependencies. For spacing three with knights alone, try White's first move from $(0,-3)$ to $(-1,-1)$. Black can go south or west. Both choices lead to three quiet White moves in total before the mating check.

## Why sufficiently sparse armies fail

For any finite or infinite army of knights with at most one white king, suppose each pair of white men differs by at least $10^{60}$ in at least one coordinate. Black survives from **every legal square**, even right next to a knight. The result covers irregular formations and formations of positive density.

[Muxi Li](https://arxiv.org/abs/2612.15793v1) proved escape against a fixed number of knights on large finite boards and supplied local strategies. Our [finite-board paper](../Knights-and-a-Lone-King.pdf) used a bound on total motion. On the infinite lattice there are infinitely many attackers even at low density. We control the cost of approaching from the side, steer around moving groups of pieces, and charge a fractional version of [Kloster's angel strategy](https://doi.org/10.1016/j.tcs.2007.08.006) only for increases of local concentration. An unchanged background costs nothing. Section 8 of the paper gives further context, including [Erickson's density problem](https://research.ibm.com/blog/ponder-this-december-2011).

## Evidence and reproduction

Run `python verify.py` from the repository root using the [documented toolchains](../README.md#reproduce-the-checks). The script prepares the shared Lean module, checks Li's four local tables and runs the following files.

- [LatticeMates.lean](LatticeMates.lean) proves eight upper bounds in the Lean kernel. Each strategy starts on the whole infinite board. Every legal escape is covered and each leaf requires checkmate.
- [shorter.rs](shorter.rs) rules out shorter wins by exhaustive search, even allowing White to pass. With $h$ White moves remaining it suffices to consider moves with both endpoints within radius $3h+1$ of Black. Section 2 proves this reduction. The eight survival counts are respectively $2,2,2,1,3,3,3,3$ in table order.
- [Tent.lean](Tent.lean) proves the variation and population estimates, the budget on every finite rectangle, and numerical inequalities used in the pursuit argument. The infinite escape result is a mathematical proof with selected steps formalized.

To typeset the paper, run `pdflatex -interaction=nonstopmode -halt-on-error Lattice-Knights.tex` twice in this directory. We used [TeX Live 2019](https://tug.org/texlive/) with pdfTeX 1.40.20, the packages listed in the preamble, and embedded TikZ figures. The PDF is included.

Research and implementation by MagicaScript with OpenAI Codex.
