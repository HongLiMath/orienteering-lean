# A 2-approximation for orienteering

**Hong Li**  
School of Mathematics and Statistics, Yunnan University  
[honglimath@126.com](mailto:honglimath@126.com)

This repository contains the Lean 4 formalization of Theorem 1 in [*A 2-approximation for orienteering*](https://hexagonmath.org/2612.02129v1) (Hexagon 2612.02129v1).

## Main result

Consider a finite undirected metric with rational distances and nonnegative rational vertex rewards. Given endpoints $s,t$ and a rational budget $B \ge d(s,t)$, the algorithm returns an $s$–$t$ walk $P$ satisfying

$$
\ell(P) \le B, \qquad w(P) \ge \mathrm{OPT}/2.
$$

The endpoints may coincide. Each visited vertex earns its reward once.

[`Orienteering.binary_two_approximation`](Orienteering/BinaryApproximation.lean) proves both guarantees for the same walk. It also gives a uniform polynomial bound in the [input length](Orienteering/BitsInputLength.lean) on the explicit work counter of the [binary algorithm](Orienteering/BinaryFullSolve.lean). The counter measures binary arithmetic and data structure operations, starting from a binary input table.

## Beyond a factor of two

In [*A 1.94281-Approximation for $k$-MST*](https://arxiv.org/abs/2612.22839), Gholami et al. obtain a Lagrangian-multiplier-preserving (LMP) guarantee strictly below 2 for rooted prize-collecting Steiner tree. Their progress on a long-standing barrier for primal-dual methods makes it natural to ask whether one can also break the factor of 2 for undirected orienteering. A key challenge is to turn savings in tree cost into savings in the excess length of a walk between prescribed endpoints.

## Directed orienteering

For a Lean 4 formalization of the feasibility and approximation guarantees of a constant-factor algorithm for the directed case, see [Directed orienteering in Lean 4](https://github.com/HongLiMath/directed-orienteering-lean).

## Verification

With Lean 4.24.0 and its standard library, run the following commands from the repository root.

```sh
lake build
lake env lean -t0 review/MainClaim.lean
```

[MainClaim.lean](review/MainClaim.lean) checks the theorem statement and prints its axiom dependencies. For an additional kernel check, run `lake env lean -t0 -j1 -s65536 --run review/Replay.lean`.

## AI assistance and provenance

> GPT Astra (OpenAI) discovered the main proof ideas underlying the results. We also used ChatGPT (OpenAI) and Claude (Anthropic) to help develop the arguments and prepare the manuscript. We have reviewed the broad outline of the proof. The strategy appears sound to us, but we have not verified the details ourselves.
>
> The main result (Theorem 1) has been formally verified in Lean 4. Codex (OpenAI) carried out the formalization, which uses an explicit binary cost model for the running time bound. Some details of the construction and proof differ from those given here. The Lean source is available at [github.com/HongLiMath/orienteering-lean](https://github.com/HongLiMath/orienteering-lean/tree/3970abc87f9e6aa4ae47a402e7885b2fd7832e97).
