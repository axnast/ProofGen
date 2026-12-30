# Exact $p$-adic Valuations and Sharp Congruences for Wronskian Constants via Exterior Algebra and Interlacing Involutions

Exact $p$-adic valuation $v_p(c(p))=p-1$ and sharp residue $c(p)/p^{p-1}\equiv(-1)^{p(p+1)/2}\pmod p$ for all primes $p\ge2$, resolving Shah–Kiselev Conjecture 8.6 modulo their Theorem 2.2 and Claim 5.4 (Theorem (SK)), via a Generalized Window-Invariant Theorem proved twice (exterior algebra and interlacing involution). Authors: Rajveersinh Pardeshi and Ayan Asthana (ProofGen Project), December 2026.

## Status

- **Paper (mathematics):** complete modulo Shah–Kiselev Theorem 2.2 (collapse to Wronskian) and Claim 5.4 (monomial formula), cited as Theorem (SK). No other unproved input.
- **Lean formalization:** kernel-verified subset-DP core in [`../../ProofGen/ShahKiselev/Main.lean`](../../ProofGen/ShahKiselev/Main.lean) (`ProofGen.ShahKiselev`, commit `fcb1967`, `main`; Lean 4.36.0, Mathlib v4.36.0) — see honest scope below.

## Artifacts

- [`shah_kiselev_wronskian.pdf`](shah_kiselev_wronskian.pdf): *Exact $p$-adic Valuations and Sharp Congruences for Wronskian Constants via Exterior Algebra and Interlacing Involutions* (Rajveersinh Pardeshi and Ayan Asthana, ProofGen Project, December 2026).
- [`shah_kiselev_wronskian.tex`](shah_kiselev_wronskian.tex): complete paper source (article 11pt; compile with `tectonic shah_kiselev_wronskian.tex`).
- [`../../ProofGen/ShahKiselev/Main.lean`](../../ProofGen/ShahKiselev/Main.lean): Lean 4 formalization of:
  - `window_invariant`: subset-DP window theorem (`fF F (Icc (-(n-1)) (n-1)) = c^(2n-1)`)
  - `wedgeAll_omegaFn`: Lemma C.6 (`omega`-wedge identity)
  - `fallingZ_prime_exists`, `Wfact_prime_exists`: Wilson lemmas C.10/C.11
  - `valuation_eq_of_monomial_identity`: $v_p$ form ($p^{p-1}\mid c(p)$, $p\nmid c(p)/p^{p-1}$, residue $(-1)^{p(p+1)/2}$) **under explicit hypothesis `hmono`**

## Honest scope

Lean proves the subset-DP core under `hmono` = the SK monomial identity transported to DP form. **Not** formalized in Lean: list-permutation form of Lemma C.5, walk bijection C.4 transport, differential-operator definition of $c(n)$. Lean is not claimed to prove the differential-operator side. Build: `lake build` 19520 jobs, exit 0; axioms `[propext, Classical.choice, Quot.sound]`.

## Reproduce

```bash
tectonic findings/shah_kiselev_wronskian/shah_kiselev_wronskian.tex
lake build ProofGen.ShahKiselev.Main
```
