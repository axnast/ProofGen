# WOWII Conjecture 137 — induced paths versus complement path covers

`path(G) >= 4 / p(Gbar)` for every finite simple connected graph `G` on
`n >= 2` vertices, where `path(G)` is the number of vertices of a largest
induced path and `p(Gbar)` is the minimum number of vertex-disjoint induced
paths covering the complement `Gbar`. Proved unconditionally in Lean 4
(no Seinsche/cograph theory): if `p(Gbar) = 1`, a one-part path cover of
`Gbar` is an induced spanning path, connectivity forces it to have at
least four vertices, and `f2, f0, f3, f1` induce a `P4` in `G`, so
`path(G) >= 4 = 4/p(Gbar)`; if `p(Gbar) >= 2`, then
`4/p(Gbar) <= 2 <= path(G)`.

## Artifacts

- [`conjecture137.pdf`](conjecture137.pdf): *An Unconditional Proof of WOWII
  Conjecture 137: Induced Paths versus Complement Path Covers*
  (Rajveersinh Pardeshi and Ayan Asthana, ProofGen Project, December 2026).
  Source: [`conjecture137.tex`](conjecture137.tex).
- [`../../ProofGen/Conjecture137.lean`](../../ProofGen/Conjecture137.lean):
  the Lean formalization. Headline theorem
  `ProofGen.Conjecture137.conjecture137 : Conjecture137Statement`
  (line 364); statement at lines 358–360; definitions `pathNumber`
  (lines 71–73) and `pathCoverNumber` (lines 163–167).

## Honest scope

Every proof step in the paper is reconstructed from
`ProofGen/Conjecture137.lean` (case split `p(Gbar) = 1` vs `>= 2`; the
complement-of-a-path argument; the isolated-middle-vertex argument forcing
at least four vertices; the induced `P4` `f2, f0, f3, f1`).

The Lean file contains no sharpness/extremal example. The short sharpness
remark in the paper (e.g. `K2` giving equality, and the edgeless graph on
4 vertices showing connectivity is needed) is elementary, explicitly
labelled in the paper as **not formalized**, and is not claimed as a Lean
result.

Verification (this worktree): full `lake build` exit 0 (19520 jobs);
`lake build ProofGen.Conjecture137` exit 0 (2167 jobs); no
`sorry`/`admit`/`native_decide`/custom `axiom` in the file;
`#print axioms ProofGen.Conjecture137.conjecture137` =
`[propext, Classical.choice, Quot.sound]` (standard axioms only).

## Reproduce

```bash
tectonic findings/conjecture137/conjecture137.tex
lake build
lake build ProofGen.Conjecture137
```

Axiom check (scratch file importing the module):

```lean
import ProofGen.Conjecture137
#print axioms ProofGen.Conjecture137.conjecture137
-- [propext, Classical.choice, Quot.sound]
```
