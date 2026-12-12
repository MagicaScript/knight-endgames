# A lone king on a large chessboard

For any fixed placement of a white king and $p$ white knights on an $n \times n$ board, we obtain an upper bound of $O((p+1)^2\log^{40}(p+2))$ on the number of winning black king starting squares. This implies that the winning fraction tends to zero whenever $p=o(n/\log^{20}n)$, with either side to move.

[Read the mathematical argument](escape.md) or [see how this relates to OEIS A227437](a227437.md).

## What changes when there are many knights?

[Muxi Li's paper](https://arxiv.org/abs/2612.15793v1) proves escape against any fixed number of knights. Its quantitative argument works with a moving point for each triple. Our argument bounds the **total** motion of the attacking pieces during an escape run. Over longer runs only a small number of pieces can move far. Black chooses a route that avoids concentrations of the remaining pieces and ends with room for another run.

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

Each Lean file can also be checked directly with `lean FileName.lean`.

- [Mate.lean](Mate.lean) verifies a mate in one on every board of side at least four and proves the implication from a uniform escape hypothesis to eventual failure of the general-win condition.
- [Route.lean](Route.lean) checks weighted motion inequalities, feedback along a route, charge transfer, and finite endpoint selection given the two mean bounds.
- [Scale.lean](Scale.lean) proves bounds on the capacity recursion, including the final shortened step, motion budget and logarithmic overhead.

## Provenance

This research was developed with OpenAI Codex for MagicaScript. AI agents drafted the mathematical argument, wrote the verification code and reviewed the proof. The project builds on [John Beasley's questions](https://www.jsbeasley.co.uk/besn/s8.pdf#page=8), [Václav Kotěšovec's conjecture](https://oeis.org/A227437) and [Muxi Li's uniform escape theorem and certificates](https://arxiv.org/abs/2612.15793v1). The [Lean formalization of the three-knight result](https://github.com/lefttosolve2/open-math-agents/pull/260328) is due to mbilenko03. The new quantitative argument is presented for independent review.
