# A 2-approximation for orienteering

**Hong Li**  
School of Mathematics and Statistics, Yunnan University  
[honglimath@126.com](mailto:honglimath@126.com)

This repository contains a Lean 4 formalization of the main result of my manuscript *A 2-approximation for orienteering*. Some details of the construction and proof differ from the manuscript. Lean verifies the theorem as stated in the source files.

## Main result

Consider a finite undirected metric with rational distances and nonnegative rational vertex rewards. Given endpoints $s,t$ and a rational budget $B \ge d(s,t)$, the algorithm returns an $s$–$t$ walk $P$ satisfying

$$
\ell(P) \le B, \qquad w(P) \ge \mathrm{OPT}/2.
$$

The endpoints may coincide. Each visited vertex earns its reward once.

[`Orienteering.binary_two_approximation`](Orienteering/BinaryApproximation.lean) proves both guarantees for the same walk. It also gives a uniform polynomial bound in the [input length](Orienteering/BitsInputLength.lean) on the explicit work counter of the [binary algorithm](Orienteering/BinaryFullSolve.lean). The counter measures binary arithmetic and data structure operations, starting from a binary input table.

## Verification

With Lean 4.24.0 and its standard library, run the following commands from the repository root.

```sh
lake build
lake env lean -t0 review/MainClaim.lean
```

[MainClaim.lean](review/MainClaim.lean) checks the theorem statement and prints its axiom dependencies. For an additional kernel check, run `lake env lean -t0 -j1 -s65536 --run review/Replay.lean`.

## AI use

GPT Astra (OpenAI) developed most of the mathematical proof. I also used ChatGPT (OpenAI) and Claude (Anthropic) to help develop the arguments and prepare the manuscript. I understand the broad framework and believe the approach is sound, but I have not checked the details of the proof. Codex (OpenAI) carried out the Lean formalization.
