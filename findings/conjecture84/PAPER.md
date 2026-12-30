# The Tree--Radius Bound: An Unconditional Proof of WOWII Conjecture 84

Rajveersinh Pardeshi and Ayan Asthana ("ProofGen Project"), December 2026.

- PDF: [conjecture84.pdf](./conjecture84.pdf) (12 pages)
- Source: [conjecture84.tex](./conjecture84.tex)
  (`tectonic findings/conjecture84/conjecture84.tex`, exit 0)
- Lean module: `ProofGen/Conjecture84/` (definitions in `Conjecture84.lean`)
- Headline theorem: `ProofGen.Conjecture84.conjecture84 : Conjecture84Statement`
  in `ProofGen/Conjecture84/Conjecture84Main.lean` (line 111), defined as
  `conjecture84_unconditional` in `Conjecture84CutVertex.lean`.

Scope: the paper presents only the final unconditional proof of
`tree(G) >= 2*rad(G)/delta(G)` for finite simple connected `G` with
`delta(G) > 0` — the Erdős–Saks–Sós bound `2*rad(G)-1 <= tree(G)`
(Chung's proof, formalized in `Conjecture84TreeBound.lean`),
Gebendorfer's cut-vertex bound `2*rad(G) <= tree(G)` (formalized in
`Conjecture84CutVertex.lean`), the `delta(G) >= 2` case via
`rad(G)+1 <= tree(G)`, the `rad(G) <= 1` case via an induced edge, and
the `delta(G) = 1` closing argument (leaf-neighbour cut vertex, plus
the tree case). Earlier exploratory/regime material in this folder is
superseded and is not presented.
