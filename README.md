# rubiks-cube-solver

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/cihuy13/rubiks-cube-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/cihuy13/rubiks-cube-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

A Rubik's Cube solver for the [make.fun bounty "Build the best Rubik's Cube solver, 29 November 2026"](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129): a single `main.ts` (Node 22, no dependencies) that answers every cube of a 10-instance set in one run.

## How it works

A fresh implementation of the Kociemba two-phase algorithm:

- **Cubie model** (`CP/CO/EP/EO`) with facelets parsed from the Kociemba net (faces U, R, F, D, L, B). All 18 face turns are derived from 3D rotations and composed from 6 base turns.
- **Phase 1** drives the cube into the G1 subgroup (twist = 0, flip = 0, slice edges in place) with an IDA* search pruned by three runtime-generated tables: `sliceTwist` (495×2187), `sliceFlip` (495×2048) and the joint `twistFlip` (2187×2048) table.
- **Phase 2** solves within G1 using only the 10 G1 moves, pruned by `cornSlice` and `edgeSlice` (40320×24 each). All tables are generated at runtime by BFS — nothing is shipped as data.
- **Six orientations**: the same search runs against three G1 axes (U/D, R/L, F/B), each forward and on the inverse cube, and the best solution found is kept.
- **Shortening**: after a first solution at 21/22 moves, the solver re-tries one move shorter, then another, down to 16 moves, within a fixed per-cube node budget — so the output is fully deterministic (same bytes on every run) and never depends on the wall clock.

## Results (local, kit scorer)

| Set | Score | Moves (avg) | Wall |
| --- | --- | --- | --- |
| Practice set | 710,690 | 18.7 | 17.9 s |
| Fresh set A (self-drawn) | 739,784 | 19.3 | 12.2 s |
| Fresh set B (self-drawn) | 689,530 | 19.4 | 12.4 s |

House baseline two-phase 1.0.0 scores 564,967 on the practice set (21–22 moves). Every instance is answered on every set (passed 10/10); two runs on the practice set write byte-identical output.

## Run

```sh
node main.ts
```

It reads `/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`), creating each output directory itself. Solutions are space-separated moves in half-turn metric (`U U2 U'` each count as one move), one line per cube.
