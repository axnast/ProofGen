# WOWII Conjecture 189 — Even Distances and Hamiltonian Paths

**Status: PROVED unconditionally (Lean).** For every finite simple connected
nontrivial graph $G$ with $\max_v \operatorname{distEven}(v) \le 1+\sigma(G)$
— where $\operatorname{distEven}(v)$ counts the vertices at even distance
from $v$ and $\sigma(G)$ is the second-smallest degree — $G$ has a
Hamiltonian path. See the paper for the exact definitions, the main theorem,
and a faithful structured outline of the proof (metric preliminaries with
diameter $\le 5$, minimum-cut corners, cone-completion/longest-cycle
transfer, Menger/linkedness infrastructure, exterior rotation–extension, the
small-order window $7\le\sigma\le21$, $4\sigma\le n+5\le5\sigma$, and the
final $\kappa=2$ case analysis).

## Credit (important)

This paper is an expository companion. **The proof is upstream:** it is a
port of the complete Apache-2.0 Lean proof by **@ali-hamdan-007** and
contributors in `ali-hamdan-007/open-math-agents` (commit
`be02fab7011704d4d4fcb24924d84da5d32617b2`), building on @carl2sheriff
(short-order theorem, protected-path estimates, R2), @computerfreak97 (R1
path/metric arguments), philipsaint (Dirac formalization), @mkahugu, and
@koolkao (Ma–Ning–Zhao linked-set theorem). See §1.2 of the paper and the
header of `ProofGen/Conjecture189/Proof.lean` (lines 21–35, 50–58).

## Artifacts

- [`conjecture189.pdf`](conjecture189.pdf): *Even Distances and Hamiltonian
  Paths: A Proof of WOWII Conjecture 189* (Rajveersinh Pardeshi and Ayan
  Asthana, "ProofGen Project", December 2026). Source:
  [`conjecture189.tex`](conjecture189.tex). Compiled with `tectonic`
  (exit 0, no undefined references; page count in the build log of the
  committing session).
- [`../../ProofGen/Conjecture189/Proof.lean`](../../ProofGen/Conjecture189/Proof.lean):
  single-file port of the upstream proof (52,823 lines, 470 source modules);
  main theorem `ProofGen.Conjecture189.conjecture189` at line 52814.
- [`../../ProofGen/Conjecture189/Defs.lean`](../../ProofGen/Conjecture189/Defs.lean):
  local definitions matching `google-deepmind/formal-conjectures`
  (`distEven`, `degreeSequence`, `secondSmallestDegree`, connectivity,
  circumference).
- WOWII list: <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html>
  (Conjecture 189).

## Honest scope

- The Lean formalization proves the theorem unconditionally: project-wide
  `lake build` exits 0 (19,520 jobs); `#print axioms` at `Proof.lean:52821`
  reports exactly `[propext, Classical.choice, Quot.sound]`. Source audit
  for this paper confirmed zero `sorry`/`admit`/`native_decide`/custom-axiom
  occurrences in `Proof.lean` and `Defs.lean`. This paper's preparation did
  **not** re-run the full Lean build; the build/axiom claims are those
  recorded for the ProofGen tree.
- **The paper is an outline-level reconstruction**, not a line-by-line
  translation. Lemma statements are transcribed from the file; the metric
  block, cut calculus, cone transfer, small-order window, and final assembly
  (§§4.1–4.3, 4.6–4.8) follow the file closely. The Menger/linkedness block
  (§4.4) is summarized by exact statements, and the exterior
  rotation–extension bulk (§4.5, roughly lines 3700–45500 of `Proof.lean`)
  is summarized from module names, sampled lemma statements, and the final
  call graph — flagged as such in the paper (Remark in §5). The Lean file,
  checked by the kernel on build, is the authoritative proof.

## Reproduce

```bash
tectonic findings/conjecture189/conjecture189.tex
lake build   # project-wide; or: lake build ProofGen.Conjecture189.Proof
```
