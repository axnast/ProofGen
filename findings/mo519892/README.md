# MathOverflow 519892 — Least Multiplier for Window Sums of an Integer-Valued Polynomial

**Status: PROVED.** For $f(k)=\sum_{m=0}^{d}c_m\binom{k}{m}$ with $c_m\in\mathbb Z$ and
window sums $V(a,L)=\sum_{k=a+1}^{a+L}f(k)$, the least positive integer $g$ such that
$L\mid gV(a,L)$ for all $a\ge0$, $L\ge1$ is
$g(f)=\operatorname{lcm}_{0\le m\le d}\Lambda_{m+1}/\gcd(\Lambda_{m+1},|c_m|)$,
where $\Lambda_r=\operatorname{lcm}(1,\dots,r)$. The paper gives a complete
mathematical proof: Mahler expansion/uniqueness, the $p$-adic valuation of $\Lambda_r$,
telescoping, the $\beta$-expansion of $V(a,L)$ in the basis $\binom{a+1}{r}$, a $p$-adic
sufficiency estimate from $L\mid j\binom{L}{j}$, and sharpness via an exact-valuation
$\beta$-coefficient at $L=p^{v_p(\Lambda_{m+1})}$ for the least maximising index $m$.

## Artifacts

- [`mo519892.pdf`](mo519892.pdf): *The Least Multiplier for Window Sums of an
  Integer-Valued Polynomial* (Rajveersinh Pardeshi and Ayan Asthana, "ProofGen Project",
  December 2026), 8 pp. Source: [`mo519892.tex`](mo519892.tex).
- [`../../ProofGen/MO519892.lean`](../../ProofGen/MO519892.lean): Lean 4 formalization;
  main theorem `MO519892.main`. The module is imported in `ProofGen.lean` (line 46) as
  `ProofGen.MO519892`.
- MathOverflow question: <https://mathoverflow.net/questions/519892>

## Honest scope

The paper is a self-contained mathematical proof; Lean appears only in the short final
"Formal verification" section of the paper. The Lean file contains no
`sorry`/`admit`/`native_decide`/custom `axiom` (checked by text scan), and in this
worktree `lake build ProofGen.MO519892` elaborated the module successfully
(`Ran ProofGen.MO519892`, with only a module-system import-style warning). The overall
lake invocation nevertheless exited 1 in this environment because of intermittent
upstream Mathlib failures under parallel load (failed-to-read-olean / `bad_alloc`
errors in unrelated Mathlib targets, varying between runs); that environment issue is
not in `ProofGen/MO519892.lean` itself. Re-running the build on a machine with a warm
Mathlib cache is the way to confirm exit 0.

## Reproduce

```bash
cd findings/mo519892
tectonic mo519892.tex
cd ../..
lake build ProofGen.MO519892
```

Paper build (2026-12-31, this worktree): `tectonic mo519892.tex` exited 0, produced an
8-page PDF, with no undefined references/citations and no warnings in the TeX log
(a non-fatal Fontconfig message from the local TeX installation appears on stderr).
