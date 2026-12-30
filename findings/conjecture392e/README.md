# A Counterexample to WOWII Conjecture 392e

**Status:** Conjecture **REFUTED** — explicit kernel-checked counterexample.
**Authors:** Rajveersinh Pardeshi and Ayan Asthana (ProofGen Project), December 2026.

## Files

| File | Content |
|---|---|
| [`conjecture392e.pdf`](./conjecture392e.pdf) | Research paper, 6 pp. |
| [`conjecture392e.tex`](./conjecture392e.tex) | LaTeX source (compile with `tectonic conjecture392e.tex`). |
| [`../../ProofGen/Conjecture392e/Main.lean`](../../ProofGen/Conjecture392e/Main.lean) | Headline theorem `ProofGen.WOWII392e.conjecture392e_false`. |

## Result

For every connected graph $G$,

$$\gamma_2(G)\ \le\ \mu(G)+\mu(G[N(A_2)])+|A_\delta|,$$

where $\gamma_2$ is the 2-domination number, $\mu$ the matching number, $A_2$ the set of
degree-two vertices and $A_\delta$ the set of minimum-degree vertices.

We exhibit a connected graph $C$ on **20 vertices** — two 9-vertex blocks attached to a
common hub, the hub additionally carrying one leaf — with

- $\gamma_2(C)=11$,
- $\mu(C)=9$,
- $\mu(C[N(A_2)])=0$ (the neighbourhood of $A_2$ induces an edgeless graph),
- $|A_\delta|=1$,

so the right-hand side is $9+0+1=10<11$. The conjecture is false. The same block count
gives a family $\mathcal F_k$ with $\gamma_2(\mathcal F_k)=5k+1$ against right-hand side
$4k+2$; equality holds only at $k=1$.

## Lean formalization status

- Module: `ProofGen/Conjecture392e/` (`Graph.lean`, `Gamma2.lean`, `Matching.lean`, `Main.lean`).
- Headline theorem: `ProofGen.WOWII392e.conjecture392e_false`, zero `sorry`, no `native_decide`
  (finite checks by kernel `decide` and `omega`).
- Axiom audit: `[propext, Classical.choice, Quot.sound]`.
- Build: `lake build ProofGen.Conjecture392e` exits 0.

## Reproduce

```
lake build ProofGen.Conjecture392e
tectonic findings/conjecture392e/conjecture392e.tex
```
