# A Lean Certificate for the Refutation of Pintz's $R_0$ Bound

In Lean 4.36.0 (`Mathlib v4.36.0`), we prove that there exists a finite set $S$ of positive odd squarefree integers satisfying

$$\sum_{m \in S} \frac{f(m)}{\operatorname{ord}_m(2)} > \frac{193656}{100000} = 1.93656, \qquad f(m) = \prod_{p \mid m} \frac{1}{p - 2},$$

where $f(1) = 1$ and $\operatorname{ord}_1(2) = 1$. Every term of the auxiliary series $R_0 = \sum_{m \ge 1,\, 2 \nmid m,\, \mu^2(m)=1} f(m)/\operatorname{ord}_m(2)$ is positive. Combined outside Lean with the twin-prime constant bound $C_0 > 0.6601618158$ (quoted from Wrench in Platt and Trudgian 2015, p. 55, eq. (3), [arXiv:1404.5669](https://arxiv.org/abs/1404.5669)), this finite subsum contradicts the published upper bound $C_0 R_0 < 1.2784421041$ of J. Pintz (2006, Lemma $2''$).

L. Eriksson ([AIRR preprint ARR-2026-67SVA6J4588YQS5T](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/)) previously refuted Pintz's bound via exact integer computation ($R_0 > 1.936666046253$) and a separate interval enclosure ($1.936677367451 < R_0 < 1.936832955$). This repository verifies a weaker finite-subsum certificate ($1.936562059570 > 1.93656$) inside Lean; see [`r0-bound-disproof-lean/README.md`](r0-bound-disproof-lean/README.md) for details, proof architecture, and verification scope.

## Building

All Lean sources and checksums live in [`r0-bound-disproof-lean/`](r0-bound-disproof-lean/). Main declaration: `solution : RomanoffR0Disproof.TargetStatement` in `r0-bound-disproof-lean/Solution.lean`.

```bash
cd r0-bound-disproof-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
