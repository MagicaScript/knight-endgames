# Knights and a lone king

## Infinite boards

**Both of Beasley's infinite knight lattices have a largest winning spacing.** With or without a white king and for either side to move, the maximum lies in $[3,10^{60})$. White forces mate within four moves at spacings two and three. At spacing $10^{60}$ or greater, even a nonperiodic army with the same minimum separation cannot force mate from any legal start.

[Read the infinite-board paper](lattice/Lattice-Knights.pdf) · [Play the eight strategies offline](https://github.com/MagicaScript/knight-endgames/raw/refs/heads/main/lattice/Strategies.html) · [Results and verification](lattice/README.md)

## Finite boards

**The minimum number of knights for a general win grows linearly with the board width.** On the $n\times n$ board, White chooses one king and $p$ knights. Black then chooses any legal starting square for the lone king. With White moving first, let $m(n)$ be the least $p$ for which one placement wins against every such start. We require at least one legal start. We obtain

$$m(n)=\Theta(n),\qquad m(n)\le4\lceil n/4\rceil\quad(n\ge6).$$

[Read the nine-page paper](Knights-and-a-Lone-King.pdf) · [Escape proof](escape.md) · [Winning construction](wall.md)

![White uses two rows of knights to force the black king back](wall.svg)

## How many starting squares can be won?

Fix which side moves first. Let $W(n,p)$ be the largest number of winning black king starts over White placements. For $p\ge8$ and $n^2-p\ge144$,

$$W(n,p)=\Theta\big(\min\{p^2,n^2-p\}\big).$$

The constants are absolute. In particular, no arrangement of $o(n)$ knights wins from a positive fraction of legal starts as $n$ grows. Conversely for $n\ge p+3$ a corner construction wins from at least $p^2/2-O(p)$ starts. The largest possible distance from the black king to its nearest white opponent in a winning position is of order $p$ in this range.

We use static chess legality with no move-count rule. Checkmate wins. Stalemate and infinite play draw. Black may capture knights. When White moves first the black king must start out of check. These are endgame results. [The three-knight question](a227437.md) was already answered in the sense of eventual failure of a general win by Muxi Li.

## What changes when there are many knights?

[Muxi Li's paper](https://arxiv.org/abs/2612.15793v1) proves escape against any fixed number of knights. Its quantitative argument works with a moving point for each triple. Our argument bounds the **total** motion of the attacking pieces during an escape run. Black uses that bound to follow a path from a fractional version of Conway's angel problem. A reflection map folds the infinite path into a square on the finite board.

The arXiv paper supplies the local chess argument. We independently checked its four finite certificates against the stated inequalities. The large-scale pursuit argument and the count of starting squares are mathematical proofs with selected steps checked in Lean. The bounds have very large constants and do not identify a first drawn board size.

## Reproduce the checks

From the repository root, run `python verify.py`. With [uv](https://docs.astral.sh/uv/) the equivalent command is `uv run --no-project --python 3.14.6 verify.py`. Neither command needs third-party Python packages.

The script uses installed compilers when they match the pinned versions. Otherwise it asks the respective toolchain managers to install those versions, if available. It downloads only [Li's arXiv v1 source archive](https://arxiv.org/src/2612.15793v1) for the data, reads four specified tables, and caches them under `.build/`. It runs no code from that archive. Later checks with the same tools and cache work offline.

| Component | Source and version | Purpose |
| --- | --- | --- |
| Python | [CPython](https://www.python.org/downloads/) 3.10 or newer, tested with 3.14.6 | Standard library only, for orchestration and downloading tables |
| Lean | [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) via [elan](https://github.com/leanprover/elan) or a standalone installation | Proof checking with the bundled Std library |
| Rust | [Rust 1.93.0](https://blog.rust-lang.org/2026/01/22/Rust-1.93.0/) via [rustup](https://rustup.rs/) or a standalone installation with a native linker | Certificate checker with the Rust standard library |
| Certificate data | [arXiv:2612.15793v1](https://arxiv.org/abs/2612.15793v1), 9 December 2026 | `K/axis.csv`, `K/diagonal.csv`, `NN_axis/fast.csv`, `NN_diag/cert15b.txt` in `anc/` |

### Expected results

[The Rust checker](verify_strips.rs) tests the existence of one legal black step that works against every allowed local White reply, including a pass. It checks the same move against both diagonal inequalities for zero or one knight. Exterior cases use the arguments in Li's Section 3.

| Strip | Starting states tested |
| --- | ---: |
| King, north | 7,392 |
| King, diagonal | 8,096 |
| Two knights, north | 32,324,316 |
| Up to two knights, diagonal | 3,980,355 |
| **Total** | **36,320,159** |

The four excluded axial states are checked separately, including the prohibition on entering them.

The top-level Lean files can also be checked directly with `lean FileName.lean`.

- [Mate.lean](Mate.lean) verifies a mate in one on every board of side at least four and proves the implication from a uniform escape hypothesis to eventual failure of the general-win condition.
- [Ranks.lean](Ranks.lean) proves that sorting paired coordinates cannot increase their total absolute displacement. It also proves the displacement and concentration estimates for the average of the middle three ranks.
- [Route.lean](Route.lean) checks weighted motion inequalities, the detour budget and the coordinatewise steering rule.
- [Angel.lean](Angel.lean) checks the extension and shortcut score comparisons, sums the deposit budget over a finite set of cells, verifies the detection threshold and proves a quadratic bound for the exceptional set of starting squares.
- [Fold.lean](Fold.lean) proves the one-step bound for reflected coordinates and the limit of 22,500 cells per label in the moving window.
- [Wall.lean](Wall.lean) proves the two-row strategy for every board size in the theorem, including the legality of each delivery, the barrier to king replies and the absence of stalemate.

The [infinite-board checks](lattice/README.md#evidence-and-reproduction) establish the eight short mate distances and verify selected estimates for the sparse-army theorem.

## Provenance

This research was developed with OpenAI Codex for MagicaScript. AI agents drafted the mathematical argument, wrote the verification code and reviewed the proof. The project builds on [John Beasley's questions](https://www.jsbeasley.co.uk/besn/s8.pdf#page=8), [Václav Kotěšovec's conjecture](https://oeis.org/A227437) and [Muxi Li's uniform escape theorem and certificates](https://arxiv.org/abs/2612.15793v1). The angel argument adapts [Oddvar Kloster's strategy](https://doi.org/10.1016/j.tcs.2007.08.006). [Péter Gács](https://arxiv.org/abs/0706.2817) also studied a fractional game. The [Lean formalization of the three-knight result](https://github.com/lefttosolve2/open-math-agents/pull/260328) is due to mbilenko03. D M proposed a sparser advancing wall in a [2019 discussion](https://chess.stackexchange.com/questions/19503/knights-necessary-to-mate-king-on-large-finite-board). We give a complete strategy with a different arrangement. Our finite-board contributions are the uniform escape and counting bounds, their sharp orders and the matching constructions. The infinite-board paper proves escape for arbitrarily many uniformly separated attackers and answers Beasley's first two questions. Priority is not claimed for the underlying angel or wall ideas.
