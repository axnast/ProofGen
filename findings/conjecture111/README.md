# WOWII Conjecture 111 — Independence Bounds via Complement Degrees

**Status: PROVED unconditionally.** For every finite simple connected graph $G$,
$\alpha(G) \le \lceil 1 + |\bar N(S)|\,(l(G)-1)\rceil$, where $S$ is the set of
maximum-degree vertices in the complement $\bar G$, $\bar N(S)$ is the union of
their open neighbourhoods in $\bar G$, and $l(G)$ is the average over $v$ of
$\alpha(G[N(v)])$. See the paper for the full proof (deletion/component
induction, double count against a maximum independent set, complement degree
count) and sharpness on stars $K_{1,n-1}$.

## Artifacts

- [`conjecture111.pdf`](conjecture111.pdf): *An Unconditional Proof of WOWII
  Conjecture 111: Independence Number Bounds via Complement Degrees*
  (Rajveersinh Pardeshi and Ayan Asthana, "ProofGen Project", December 2026),
  8 pp. Source: [`conjecture111.tex`](conjecture111.tex).
- [`../../ProofGen/Conjecture111.lean`](../../ProofGen/Conjecture111.lean):
  single-module Lean 4 formalization; main theorem
  `ProofGen.Conjecture111.conjecture111` at line 829.
- WOWII list: <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html>
  (Conjecture 111; URL as cited in the Lean file).

## Honest scope

The Lean module proves the bound unconditionally (`lake build
ProofGen.Conjecture111` exits 0, 6443 jobs, linter warnings only; no
`sorry`/`admit`/`native_decide`; `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]`). It does **not** formalize the
stars tightness example — that is a pen-and-paper computation in the paper
(§4). Note also: the header "proof sketch" in `Conjecture111.lean` describes a
spanning-tree averaging step that is false as stated and is *not* the
formalized argument; the formal proof uses the deletion/component induction,
and the paper flags this discrepancy (§1, Remark 3.5). The
definitions in the paper are the file's exact definitions
(`indepNeighborsCard`, `averageIndepNeighbors`/`l`, `S`, `NS`).

## Reproduce

```bash
tectonic findings/conjecture111/conjecture111.tex
lake build ProofGen.Conjecture111
```
