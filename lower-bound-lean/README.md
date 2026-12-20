# Certified Lower Bound $d \ge 0.10834$ on Romanoff's Constant ($C_{45a}$)

This repository provides a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization certifying a lower bound

$$d \ge \frac{10834}{100000} = 0.10834$$

on Romanoff's constant (`C_45a` in `teorth/optimizationproblems`), strictly improving the live baseline $0.107648$ while completely avoiding the disproved Pintz (2006) Lemma 2'' inequality $R_0 < 1.93656$ (for the Lean finite-subsum refutation of Pintz's bound, see the companion package [`../r0-bound-disproof-lean/`](../r0-bound-disproof-lean/), published as `PALOMAR-2026-12-19-000209 v1`).

## Analytic Hypotheses (Explicitly Stated in `Challenge.lean`)

1. Twin-prime constant upper bound $C_0 \le 0.66016181585$ (Wrench 1961).
2. Romanoff-Erdos series upper bound $R_0 \le 1.93780$ (Khalfalah-Pintz 2006, Theorem 2).
3. Elsholtz-Schlage-Puchta (2018) `CAP = 8` second-moment lower bound over residue classes modulo $L = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 31 = 7{,}912{,}905$ (period $\mathrm{lcm}_{p \mid L} \operatorname{ord}_p(2) = 120$), using Mathlib's `Real.log 2` bounded via `Real.log_two_gt_d9` / `Real.log_two_lt_d9`.

## Proof Architecture

`Solution.lean` does not import `Challenge.lean` and assembles:

- `Challenge.lean`: Canonical definitions of `L_MOD`, `PHI_L`, `PER`, `div120`, `romanoffWeight`, `romanoffTerm`, `isGoodRes`, `goodCount`, `sqSum`, `P_ELL`, and `TargetStatement`.
- `C45a/Defs.lean`, `C45a/Theory.lean`: Unconditional primality (`< 421^2 = 177{,}241`), exact binary modular exponentiation, exact multiplicative-order certification, and dual-bound (lower + upper on the identical finite family $S_{\mathrm{cop}} \subseteq S_{\mathrm{all}}$) 32x32 table-backed sparse DP soundness.
- `C45a/Buckets.lean`, `C45a/DataS1_0..2.lean`, `C45a/VerifyS1_0..2.lean`, `C45a/DataS2.lean`, `C45a/VerifyS2.lean`: 170 coprime primes ($5{,}118$ transitions) + 7 modulus primes ($5{,}120$ transitions), certifying exact divisor sums $B_g^{\mathrm{hi}}$ and $R_{0,\mathrm{lo}} = 1.934218461619$.
- `C45a/OrbitsTheory.lean`, `C45a/OrbitBridge.lean`, `C45a/OrbitStep04.lean`, `C45a/OrbitStep5.lean`, `C45a/OrbitStep6.lean`: Exact 7-prime CRT bijection and cyclic-shift orbit compression reducing all $7{,}912{,}905$ residue classes modulo $L$ to $822$ canonical shift orbits without loss.
- `C45a/OrbitEval0.lean`, `C45a/OrbitEval1.lean`, `C45a/Main.lean`, `Solution.lean`: Exact integer aggregation of $(G_k, S_{k,g})$ across all $822$ orbits by parameter $j(k) \in \{1, \dots, 34\}$ and exact rational verification of all 16 tail-dominance bounds and the final lower bound $0.1083421\dots \ge 10834/100000$, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), without `native_decide` or `sorry`.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
