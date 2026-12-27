# A Counterexample to WOWII Conjecture 395a

**Status:** Conjecture **REFUTED** — explicit kernel-checked counterexample.
**Authors:** Rajveersinh Pardeshi and Ayan Asthana (ProofGen Project), December 2026.

## Files

| File | Content |
|---|---|
| [`conjecture395a.pdf`](./conjecture395a.pdf) | Research paper, 7 pp. |
| [`conjecture395a.tex`](./conjecture395a.tex) | LaTeX source (compile with `tectonic conjecture395a.tex`). |
| [`../../ProofGen/Conjecture395a/Main.lean`](../../ProofGen/Conjecture395a/Main.lean) | Headline theorem `ProofGen.WOWII395a.conjecture395a_false`. |

## Result

The 395a variant asserts, for every connected graph $G$,

$$\gamma_2(G)\ \le\ |M|+\mu\bigl(G[V\setminus A_\delta]\bigr)+\mu\bigl(G[N(A_2)]\bigr),$$

where $M$ is the set of vertices whose degree is the smallest mode of the degree sequence
(with the tie-break of the conjecture statement), $A_\delta$ the minimum-degree set and
$A_2$ the degree-two set.

We exhibit a connected graph on **33 vertices** — a hub, two isomorphic 9-vertex gadgets,
and fourteen leaves — for which

- $\gamma_2(G)\ge 24$ (a lower bound suffices for the refutation),
- $|M|=14$ (the leaves, $M$ coinciding with $A_\delta$ here),
- $\mu(G[V\setminus A_\delta])\le 9$,
- $\mu(G[N(A_2)])=0$,

so the right-hand side is at most $14+9+0=23<24$. The conjecture is false.

## Lean formalization status

- Module: `ProofGen/Conjecture395a/` (`Core.lean`, `Graph.lean`, `Gamma2.lean`, `Matching.lean`, `Main.lean`).
- Headline theorem: `ProofGen.WOWII395a.conjecture395a_false`, zero `sorry`.
- Axiom audit: `[propext, Classical.choice, Quot.sound]`.
- Build: `lake build ProofGen.Conjecture395a` exits 0.

## Reproduce

```
lake build ProofGen.Conjecture395a
tectonic findings/conjecture395a/conjecture395a.tex
```
