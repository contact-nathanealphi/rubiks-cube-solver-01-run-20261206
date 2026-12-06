# Rubik's Cube Solver

![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)
![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/contact-nathanealphi/rubiks-cube-solver-01-run-20261206/rank.svg)
![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/contact-nathanealphi/rubiks-cube-solver-01-run-20261206/reward.svg)

Node entry (`main.ts`): a WebAssembly two-phase (Kociemba-style) Rubik's
Cube solver embedded as brotli+base64. Six variants per cube (three axis
relabellings, each on the cube and its inverse) feed resumable phase-1
sessions ordered by a phase-2 lower bound; phase 2 closes with
pattern-database IDA* plus a meet-in-the-middle table. A first pass
secures a valid solution for every cube, a rescue stage prioritises
stragglers, and improvement rounds spend a shared node pool where the
gap to the lower bound looks most promising. All limits are node
counts, never wall-clock time, so repeated runs produce identical
output files.

The WASM core source is `solver.c` at commit 07de3556 in this repo's
history (built with `clang --target=wasm32 -O2`). Solutions are written
after each phase, so valid output exists from the first pass onward.
