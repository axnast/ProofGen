# WOWII Conjecture 179 — paper and Lean proof

Formal research paper for WOWII Conjecture 179, together with pointers to the
Lean formalisation it describes.

- **Paper (PDF):** [`conjecture179.pdf`](./conjecture179.pdf)
- **Paper source:** [`conjecture179.tex`](./conjecture179.tex)
  (article, 11pt; packages limited to geometry, amsmath, amssymb, amsthm,
  mathtools, booktabs, enumitem, hyperref, xcolor, microtype)

## Statement

For every finite simple connected graph $G$ on at least two vertices,
$$L_s(G)+b(G)\;\ge\;\Delta(G)+\gamma(G)+\max_v l(v),$$
where $L_s(G)$ is the maximum number of leaves in a spanning tree, $b(G)$ is
the maximum order of an induced bipartite subgraph, $\gamma(G)$ is the
domination number, and $l(v)$ is the independence number of the subgraph
induced by the open neighbourhood $N(v)$. The paper also proves the stronger
form with the independent domination number $i(G)$ (so $i(G)\ge\gamma(G)$) in
place of $\gamma(G)$.

## Lean sources

- Definitions:
  [`../../ProofGen/Conjecture179/Defs.lean`](../../ProofGen/Conjecture179/Defs.lean)
  (`SimpleGraph.leafCount`, `spanningTreeLeafNumber`, `bipartiteNumber`,
  `IsDominatingSet`, `dominationNumber`, `independentDominationNumber`,
  `localIndepNumber`, `maxLocalIndepNumber`, and basic API).
- Proof (Lemmas 1–4 and main theorems):
  [`../../ProofGen/Conjecture179/Proof.lean`](../../ProofGen/Conjecture179/Proof.lean)
  - Lemma 1 `exists_indep_dominating_containing`
  - Lemma 2 `bipartiteNumber_ge_indepDom_add_maxLocal`
  - Lemma 3 `exists_spanningTree_ge_leafCount_of_isTreeOn`
    (one-edge step `leafCount_le_leafCount_sup_edge`)
  - Lemma 4 `exists_spanningTree_leafCount_ge_maxDegree`
  - `ProofGen.Conjecture179.strengthened179`
  - `ProofGen.Conjecture179.conjecture179`

## Upstream credit (retained)

The mathematical argument follows the upstream proof attached to the task
(`Open Mathematical Conjecture Resolution (3).pdf`, WOWII Conjecture 179,
Lemmas 1–4), as stated in the header of `Proof.lean`. Both `Defs.lean` and
`Proof.lean` carry the header notice **"Copyright 2026 The Formal Conjectures
Authors"** under the **Apache License, Version 2.0**. Conjecture 179 is from
*Written on the Wall II* (DeLaVina, August 8 2005; West, REGS 2009), as cited
in the `Defs.lean` header. The paper credits all of this prominently (abstract,
provenance paragraph, acknowledgement, and references) and does not erase the
upstream attribution.

## Reproduction

From the repository root:

```powershell
lake build ProofGen.Conjecture179.Proof
```

(reinforced by the repository-standard full `lake build`). The end of
`Proof.lean` contains

```lean
#print axioms ProofGen.Conjecture179.strengthened179
#print axioms ProofGen.Conjecture179.conjecture179
```

reporting only `[propext, Classical.choice, Quot.sound]` for both theorems.

To rebuild the paper (from this directory):

```powershell
tectonic conjecture179.tex
```

## Honest scope

- The Lean theorems are unconditional for finite simple connected graphs with
  $|V|\ge2$ (Lean signature: `[DecidableRel G.Adj]`, `G.Connected`,
  `2 ≤ Fintype.card V`).
- The paper presents the full mathematical argument of Lemmas 1–4, including
  the one-edge leaf-monotonicity injection inside Lemma 3 and the bridge
  argument for acyclicity of the maximum-degree star in Lemma 4, summarising
  the corresponding tactic proofs.
- No sharpness/equality-case claim is made; the file proves the inequalities
  as stated.
- Targeted build evidence at write-up time: `lake build
  ProofGen.Conjecture179.Proof` completed successfully (2503 jobs; linter/style
  warnings only, no errors, no `sorry` warnings).
