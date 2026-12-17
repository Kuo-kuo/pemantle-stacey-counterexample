# A Single-Edge Counterexample to the Pemantle–Stacey Conjecture

[中文](README.zh-CN.md) · [English paper](paper/main-en.pdf) · [中文论文](paper/main-zh.pdf) · [Lean entry point](lean/Submission.lean)

This repository contains a paper and Lean 4 formalization for a counterexample to the **global** clause of [Pemantle and Stacey, Conjecture 5.3](https://www2.math.upenn.edu/~pemantle/papers/stacey.pdf). The paper constructs a connected, uniformly bounded-degree simple graph $G$ and a single new edge giving $G^+$, with recovery rate one and infection rate measured per oriented edge.

$$
\lambda_1(G^+) \le e^{-20} < \frac{51}{50}e^{-20} \le \lambda_1(G).
$$

The original graph stays connected. The inequalities hold for both the fixed-vertex and finite-seed definitions of global survival. The result does not assert a change in the local-survival threshold.

## Materials

| Material | Location |
| --- | --- |
| Paper and LaTeX sources | [paper/](paper/) |
| Public Lean theorems | [lean/Submission.lean](lean/Submission.lean) |
| Exact statement and graph conditions | [ClockCounterexampleStatement.lean](lean/PS/ClockCounterexampleStatement.lean) |
| Proof and verification guide | [lean/README.md](lean/README.md) |

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), Git, Python 3, curl and tar. The project pins Lean 4.19.0 and its dependencies.

```sh
cd lean
python3 tools/bootstrap.py
lake build
lake env lean Submission.lean
```

Run `bash verify.sh` from `lean/` for the wider declaration and dependency audit. The Lean checker verifies the written formal statements, not external peer review or the equivalence of every informal step to the manuscript.

## Credits and license

The paper credits GPT 6.3 Astra, Kimi 3.1 Pro and Jiang Yike. See [credits](paper/CREDITS.md) for the reported contributions. This release uses the [Apache License 2.0](LICENSE). Third-party dependencies retain their own licenses.
