# Conditional Certified Lower Bound $d \ge 0.10834$ on Romanoff's Constant ($C_{45a}$)

This package provides a Lean 4.36.0 (`Mathlib v4.36.0`) **conditional lower-bound certificate** establishing

$$d \ge \frac{10834}{100000} = 0.10834$$

for Romanoff's constant (`C_45a` in `teorth/optimizationproblems`), strictly improving the live baseline $0.107648$, assuming the three explicit analytic hypotheses stated in `Challenge.lean:TargetStatement`. It avoids the disproved Pintz (2006) Lemma $2''$ inequality $R_0 < 1.93656$ (for the Lean finite-subsum refutation of Pintz's bound, see the companion package [`../r0-bound-disproof-lean/`](../r0-bound-disproof-lean/), published as `PALOMAR-2026-12-19-000209 v1`).

## Mathematical Bridge and Scope

Let $d = \liminf_{x \to \infty} |\{n \le x : n = p + 2^k,\ p \text{ prime},\ k \ge 0\}| / x$ denote Romanoff's lower density, let $f(m) = \prod_{p \mid m} \frac{1}{p - 2}$ (with $f(1) = 1$, $\operatorname{ord}_1(2) = 1$), and let $L = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 31 = 7{,}912{,}905$ with common period $\mathrm{PER} = \operatorname{lcm}_{p \mid L} \operatorname{ord}_p(2) = 120$. For the 16 positive divisors $g_i = \mathrm{div120}(i)$ of $120$, define the intended bucket sums over positive odd squarefree integers coprime to $L$:

$$B^{\mathrm{true}}_i = \sum_{\substack{m \ge 1,\, 2 \nmid m,\, \mu^2(m)=1 \\ \gcd(m, L)=1,\, \gcd(\operatorname{ord}_m(2), 120)=g_i}} \frac{f(m) g_i}{\operatorname{ord}_m(2)}.$$

`Challenge.lean:TargetStatement` quantifies over arbitrary $d, C_0 \in \mathbb{R}$ and $B^{\mathrm{true}} : \mathrm{Fin}\,16 \to \mathbb{R}$ and derives $10834/100000 \le d$ from three hypotheses supplied by published analytic theorems:

1. **Wrench (1961)**: $0 < C_0 \le 0.66016181585$ (twin-prime constant upper bound).
2. **Khalfalah–Pintz (2006), Theorem 2**: $R_0 = \sum_{m \ge 1,\, 2 \nmid m,\, \mu^2(m)=1} f(m)/\operatorname{ord}_m(2) \le 1.93780$. Because every term $f(m)/\operatorname{ord}_m(2)$ is positive, for every pair of finite sets $S_{\mathrm{cop}} \subseteq S_{\mathrm{all}}$ of positive odd squarefree integers with $S_{\mathrm{cop}}$ coprime to $L$ and $S_{\mathrm{all}} \setminus S_{\mathrm{cop}}$ not coprime to $L$, we have $B_{\mathrm{cop}}(S_{\mathrm{cop}}, i) \le B^{\mathrm{true}}_i$ for each $i \in \mathrm{Fin}\,16$ (where $B_{\mathrm{cop}}(S_{\mathrm{cop}}, i)$ restricts the sum defining $B^{\mathrm{true}}_i$ to $m \in S_{\mathrm{cop}}$), and the disjointness of the remaining coprime terms from $S_{\mathrm{all}}$ yields the combined finite-sum and bucket-remainder bound
   $$\sum_{i=0}^{15} \frac{B^{\mathrm{true}}_i - B_{\mathrm{cop}}(S_{\mathrm{cop}}, i)}{g_i} + \sum_{m \in S_{\mathrm{all}}} \frac{f(m)}{\operatorname{ord}_m(2)} \le R_0 \le \frac{193780}{100000}.$$
3. **Elsholtz–Schlage-Puchta (2018)**: The `CAP = 8` second-moment sieve lower bound modulo $L$ implies that for every choice of positive integers $j : \mathrm{Fin}\,L \to \mathbb{N}$ ($\forall k,\ 1 \le j(k)$), with $\kappa = C_0 P_L / (120 \log 2)$ and $\nu = (L / \varphi(L)) / (120 \log 2)$,
   $$\frac{1}{L} \sum_{k \in \mathrm{Fin}\,L} \left(\frac{2}{j(k) + 1} G_k - \frac{8 \kappa}{j(k)(j(k) + 1)} \sum_{i=0}^{15} B^{\mathrm{true}}_i S_{k, g_i}\right) \nu \le d.$$

**Outside Lean**: This package does *not* formalize the definitions of $d$, $C_0$, $R_0$, or $B^{\mathrm{true}}$, the proofs of Wrench (1961), Khalfalah–Pintz (2006) Theorem 2, or the Elsholtz–Schlage-Puchta (2018) `CAP = 8` moment inequality, the infinite-series justification connecting $B^{\mathrm{true}}$ and $R_0$ to the universally quantified finite-pair hypothesis in `TargetStatement`, or the offline search scripts that generated the `Data*`/`Verify*` and orbit tables.

## Comparison with Prior Work

- **Live `teorth/optimizationproblems` baseline**: $0.107648$ (unstarred entry `C_45a`). The conditional certificate here yields $0.10834$ ($+0.000692$) without relying on Pintz (2006) Lemma $2''$ ($R_0 < 1.93656$).
- **Lluis Eriksson (2026)** (*Refuting Pintz's $R_0$ Upper Bound and New Certified Lower Bounds for Romanoff's Constant via Exact Conditional Moment Contraction*, AIRR preprint [`ARR-2026-67SVA6J4588YQS5T`](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/); [code](https://github.com/lluiseriksson/romanoff-lower-bound-c45)): Previously refuted Pintz's $R_0$ upper bound by exact integer computation ($R_0 > 1.936666046253$) and interval arithmetic ($1.936677367451 < R_0 < 1.936832955$), accompanied by Lean checks for parts of the algebraic argument and 71 listed multiplicative orders, and derived new certified lower bounds for Romanoff's constant via exact conditional moment contraction. (The specific numerical density lower bound from Eriksson's preprint is not reproduced or checked in this repository.) By comparison, the present package uses the explicit `CAP = 8` moment hypothesis from Elsholtz–Schlage-Puchta (2018) together with Khalfalah–Pintz (2006) Theorem 2 ($R_0 \le 1.93780$) and Wrench (1961) ($C_0 \le 0.66016181585$), and formalizes in pure Lean 4.36.0 the entire sparse-DP certificate ($S_{\mathrm{cop}} \subseteq S_{\mathrm{all}}$, certified $B_g^{\mathrm{hi}}$, and $R_{0,\mathrm{lo}}$), the 7-prime CRT 120-bit mask-orbit reduction, the `log2_bounds` enclosure, and the 16 tail-dominance and final rational inequalities.

## Proof Architecture

`Solution.lean` does not import `Challenge.lean` and assembles:

- `Challenge.lean`: Canonical definitions of `L_MOD`, `PHI_L`, `PER`, `div120`, `romanoffWeight`, `romanoffTerm`, `isGoodRes`, `goodCount`, `sqSum`, `P_ELL`, and `TargetStatement`.
- `C45a/Defs.lean`, `C45a/Theory.lean`: Unconditional trial-division primality ($< 421^2 = 177{,}241$), exact binary modular exponentiation, exact multiplicative-order certification, and dual-bound (lower + upper on the identical finite family $S_{\mathrm{cop}} \subseteq S_{\mathrm{all}}$) $32 \times 32$ table-backed sparse DP soundness (`stage1_stage2_extract`).
- `C45a/Buckets.lean`, `C45a/DataS1_0..2.lean`, `C45a/VerifyS1_0..2.lean`, `C45a/DataS2.lean`, `C45a/VerifyS2.lean`: 170 coprime primes ($5{,}118$ transitions) and 7 modulus primes ($5{,}120$ transitions), certifying **certified upper bounds** $B_g^{\mathrm{hi}}$ (`bgList`, at scale $\mathrm{SCALE} = 10^{12}$) and a certified lower bound $R_{0,\mathrm{lo}} = 1.934218461619$ (`r0LoNum / SCALE`). Stage 1 upper-bound transitions (`applyTransHi`) round up via `(w + (p - 2) - 1) / (p - 2)` and bucket aggregation (`sumBgRow`) rounds up via `(w * g + L - 1) / L`, proving $B_{\mathrm{cop}}(S_{\mathrm{cop}}, i) \le B^{\mathrm{hi}}_i$ (combined with $B_{\mathrm{cop}} \le B^{\mathrm{true}}$ to bound $B^{\mathrm{true}}_i \le B^{\mathrm{hi}}_i + (B^{\mathrm{true}}_i - B_{\mathrm{cop}}(S_{\mathrm{cop}}, i))$ inside `final_analytic_step`). Lower-bound transitions and `sumDivRow` round down via floor division, proving $R_{0,\mathrm{lo}} \le \sum_{m \in S_{\mathrm{all}}} f(m)/\operatorname{ord}_m(2)$.
- `C45a/OrbitsTheory.lean`, `C45a/OrbitBridge.lean`, `C45a/OrbitStep04.lean`, `C45a/OrbitStep5.lean`, `C45a/OrbitStep6.lean`: Exact 7-prime CRT bijection mapping each residue class $k \pmod L$ via `maskOfFin` to a **120-bit bitmask of excluded exponents** $c \in \mathrm{Fin}\,120$ (bit $c$ is set iff $k \equiv 2^c \pmod p$ for some $p \mid L$, proved by `isGoodRes_iff_testBit`). Grouping those 120-bit masks under cyclic rotation modulo 120 (`rotMask`) yields **822 canonical mask-orbit representatives** (`finalPairs`) while retaining residue-class multiplicities as weights. Because `goodCountMask`, `sqSumMask`, and `jOfMask` are shift-invariant (`ShiftInvariant`), `sum_fin_L_MOD_eq_finalTable` and `tableWeightedSum_eq_pairs` preserve exact sums across all $7{,}912{,}905$ residue classes.
- `C45a/OrbitsTheory.lean` (`log2_bounds`, lines 1048–1085): Proves the enclosure $6931471803/10^{10} < \mathrm{Real.log}\,2 < 6931471808/10^{10}$ directly in Lean (not via Mathlib's `Real.log_two_gt_d9` / `Real.log_two_lt_d9`, despite an outdated inline comment at line 1046):
  - Lower bound: applies Mathlib's `Real.exp_bound'` with $n = 8$ and $x = 6931471803 / 160000000000$ to obtain $\exp(x) \le 104427378242/10^{11}$, checks $(104427378242/10^{11})^{16} < 2$ by exact rational arithmetic (`norm_num`), and concludes via `Real.lt_log_iff_exp_lt`.
  - Upper bound: applies Mathlib's `Real.sum_le_exp_of_nonneg` with $n = 8$ and $x = 6931471808 / 160000000000$ to obtain $104427378243/10^{11} \le \exp(x)$, checks $2 < (104427378243/10^{11})^{16}$ by exact rational arithmetic (`norm_num`), and concludes via `Real.log_lt_iff_lt_exp`.
- `C45a/OrbitEval0.lean`, `C45a/OrbitEval1.lean`, `C45a/Main.lean`, `Solution.lean`: Exact integer aggregation of $(G_k, S_{k,g})$ across all 822 mask orbits by parameter $j(k) \in \{1, \dots, 34\}$ and exact rational verification of all 16 tail-dominance bounds and the final lower bound $0.1083421\dots \ge 10834/100000$, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), without `native_decide` or `sorry`.

## Building

```bash
lake build
```

## References

- **C. Elsholtz and J.-C. Schlage-Puchta (2018)**: *On Romanov's constant*, Math. Z. 288, 713–724, [doi:10.1007/s00209-017-1908-x](https://doi.org/10.1007/s00209-017-1908-x).
- **A. Khalfalah and J. Pintz (2006)**: *On the representation of Goldbach numbers by a bounded number of powers of two*, Elementare und analytische Zahlentheorie, Franz Steiner Verlag, 129–142, Theorem 2.
- **J. W. Wrench, Jr. (1961)**: *Evaluation of Artin's constant and the twin-prime constant*, Math. Comp. 15, 396–398, [doi:10.1090/s0025-5718-1961-0124305-0](https://doi.org/10.1090/s0025-5718-1961-0124305-0).
- **L. Eriksson (2026)**: *Refuting Pintz's $R_0$ Upper Bound and New Certified Lower Bounds for Romanoff's Constant via Exact Conditional Moment Contraction*, AIRR preprint [ARR-2026-67SVA6J4588YQS5T](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/), [code repository](https://github.com/lluiseriksson/romanoff-lower-bound-c45).
- **`teorth/optimizationproblems` entry `45a`**: Romanoff's constant $C_{45}$ ([page](https://teorth.github.io/optimizationproblems/constants/45a.html)).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
