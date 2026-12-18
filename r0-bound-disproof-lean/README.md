# A Lean Certificate for the Refutation of Pintz's $R_0$ Bound

We prove `solution : RomanoffR0Disproof.TargetStatement` in Lean 4.36.0 (`Mathlib v4.36.0`): there exists a finite set $S$ of positive odd squarefree integers such that

$$\sum_{m \in S} \frac{f(m)}{\operatorname{ord}_m(2)} > \frac{193656}{100000} = 1.93656, \qquad f(m) = \prod_{p \mid m} \frac{1}{p - 2},$$

where $\operatorname{ord}_m(2)$ is the multiplicative order of $2$ in $(\mathbb{Z}/m\mathbb{Z})^\times$ (with $f(1) = 1$ and $\operatorname{ord}_1(2) = 1$). A sparse dynamic program and single-prime extensions implicitly construct $S$ and give the lower bound

$$\frac{1934222304853}{10^{12}} + \frac{2339754717}{10^{12}} = \frac{1936562059570}{10^{12}} = 1.936562059570 > 1.93656.$$

The certified lower bound exceeds $1.93656$ by $2059570 / 10^{12} = 0.000002059570$.

## Relation to Pintz (2006) and Prior Work

With $f$ as above, consider the positive series $R_0 = \sum_{m \ge 1,\, 2 \nmid m,\, \mu^2(m)=1} f(m)/\operatorname{ord}_m(2)$. Lemma $2''$ of **János Pintz (2006)** ([doi:10.1007/s10474-006-0060-6](https://doi.org/10.1007/s10474-006-0060-6)) stated $C_0 R_0 < 1.2784421041$, where

$$C_0 = \prod_{p > 2}\left(1 - \frac{1}{(p - 1)^2}\right) > 0.6601618158$$

is the twin-prime constant (as quoted from J. W. Wrench in D. J. Platt and T. S. Trudgian 2015, p. 55, eq. (3), [arXiv:1404.5669](https://arxiv.org/abs/1404.5669)). Since $0.6601618158 \times 1.93656 = 1.278442966005648 > 1.2784421041$ and every term of $R_0$ is positive, any finite subsum exceeding $1.93656$ refutes Pintz's upper bound.

**Lluis Eriksson (2026)** ([AIRR preprint ARR-2026-67SVA6J4588YQS5T](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/); [code](https://github.com/lluiseriksson/romanoff-lower-bound-c45)) previously refuted Pintz's bound by exact integer computation, obtaining $R_0 > 1.936666046253$; a separate interval enclosure in the same paper gives $1.936677367451 < R_0 < 1.936832955$, accompanied by Lean checks for parts of the algebraic argument and 71 listed multiplicative orders. The present certificate gives the weaker lower bound $1.936562059570$ and formalizes the finite-subsum chain from set membership, weights, and multiplicative orders to the sum inequality in Lean.

## Proof Architecture

The formalization spans 32 `.lean` files:

- **`Challenge.lean`**: Specifies `romanoffWeight`, `romanoffTerm`, `TargetStatement`, and the target declaration `solution`.
- **`R0/Defs.lean`**: Mirrors the definitions and defines trial-division primality over the 81 primes $\le 419$ (valid for all $n < 421^2 = 177{,}241$), binary modular exponentiation `powMod`, and $32 \times 32$ sparse-DP primitives.
- **`R0/Theory.lean`**: Proves soundness of trial-division primality (`isGoodPrimeOrd_sound`), `powMod`, the order upper bound $m \mid 2^t - 1 \ (t > 0) \implies \operatorname{ord}_m(2) \le t$, pairwise-disjoint odd squarefree DP invariants (`runChunk_valid`), and disjoint single-prime $B$-extensions.
- **`R0/APrimes.lean`, `R0/Buckets.lean`, `R0/DataA0`–`A3`, `R0/VerifyA0`–`A3`**: Uses 177 odd primes and 12,805 sparse-DP transitions across 1,024 buckets (downward-rounded at scale $10^{12}$, with pairwise-disjoint families of integers per bucket to prevent double-counting), yielding finite subsum $\ge 1.934222304853$.
- **`R0/TopStates.lean`, `R0/DataB0`–`B7`, `R0/VerifyB0`–`B7`**: Uses 1,422 further odd primes ($p < 177{,}241$; 1,599 primes total) via disjoint single-prime extensions over 140 selected DP states, adding $\ge 0.002339754717$.
- **`R0/Main.lean` & `Solution.lean`**: Combines the disjoint $A$- and $B$-families to prove `solution : RomanoffR0Disproof.TargetStatement`.

Lean checks primality, modular powers, DP transitions, and downward-rounded sums via `decide`/`rfl` (kernel evaluation) and `simp` rewriting, without `native_decide`. The proof depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and Limitations

- **Formalized scope**: The Lean theorem proves a finite subsum (`∃ S : Finset ℕ, ... > 193656/100000`). The infinite series $R_0$, its comparison with finite subsums, identification with Pintz's notation, and the $C_0$ conversion to Pintz's Lemma $2''$ lie outside Lean.
- **No density bound**: This repository does not prove a bound on Romanoff's constant $C_{45}$ (entry `45a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/45a.html)) or an upper bound on $R_0$.
- **Certificate generation**: Offline scripts selected the 177 base primes, 1,422 extension primes, 12,805 transitions, and 140 top states and generated the `Data*`/`Verify*` tables; those search scripts are not included.
- **Review status**: Independent human review is pending (`formalization.yaml` `review.status: unreviewed`).

## Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0. `Solution.lean` and its 30 local dependencies contain no `sorry` and do not import `Challenge.lean`. `SHA256SUMS.txt` covers all 39 other files in `r0-bound-disproof-lean/`. `comparator.json` configures external Comparator checking (not executed by `lake build`). From `r0-bound-disproof-lean/`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
```

Running `lake build` compiles `Challenge` (producing an expected warning for its single intentional Comparator `sorry` placeholder) and `Solution`. To inspect the axiom list directly, run `printf 'import Solution\n#print axioms solution\n' | lake env lean --stdin`.

## References

- **J. Pintz (2006)**: *A note on Romanov's constant*, Acta Math. Hungar. 112 (2006), 1–14, Lemma $2''$, [doi:10.1007/s10474-006-0060-6](https://doi.org/10.1007/s10474-006-0060-6).
- **D. J. Platt and T. S. Trudgian (2015)**: *Linnik's approximation to Goldbach's conjecture, and other problems*, Journal of Number Theory 153 (2015), 54–62, p. 55, eq. (3), [arXiv:1404.5669](https://arxiv.org/abs/1404.5669) (quoting J. W. Wrench's value $C_0 > 0.6601618158$ for the twin-prime constant).
- **L. Eriksson (2026)**: *Refuting Pintz's $R_0$ Upper Bound and New Certified Lower Bounds for Romanoff's Constant via Exact Conditional Moment Contraction*, AIRR preprint [ARR-2026-67SVA6J4588YQS5T](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/), [code repository](https://github.com/lluiseriksson/romanoff-lower-bound-c45).
- **`teorth/optimizationproblems` entry `45a`**: Romanoff's constant $C_{45}$ ([page](https://teorth.github.io/optimizationproblems/constants/45a.html)).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
