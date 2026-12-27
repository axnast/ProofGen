# OEIS A182750 — Paper

**Title:** *The Largest $n$-Digit Multiple of $n$ with Exactly $n$ Divisors: Proof of the OEIS A182750 Conjecture Modulo Explicit Prime-Gap Theorems of Nagura and Dusart*  
**Authors:** Rajveersinh Pardeshi and Ayan Asthana ("ProofGen Project"), December 2026

## Files

- [a182750.pdf](./a182750.pdf) — compiled paper (8 pages)
- [a182750.tex](./a182750.tex) — LaTeX source (`article`, 11pt; packages limited to geometry, amsmath, amssymb, amsthm, mathtools, booktabs, enumitem, hyperref, xcolor, microtype)

## Overview

For $a(n)$ = the largest $n$-digit multiple of $n$ with exactly $n$ divisors
($0$ if none exists), the OEIS A182750 conjecture (Jon E. Schoenfield,
Jun 01 2024) asserts $a(n)>0$ for all nonsquarefree $n\ne4$. The paper
constructs, for a prime $q$ with $q^2\mid n$, an integer
$B=\prod_p p^{f(p)-1}$ from a greedy factorization of $n/q$ such that
$n\mid B$, $\tau(B)=n/q$, and $\log B<n/2$. A prime $r$ in
$(X,\,X\cdot 10^{1/(q-1)})$ for $X=(10^{n-1}/B)^{1/(q-1)}$ then gives the
valid multiple $m=Br^{q-1}$.

Sections: introduction and exact Lean definitions; validity criteria;
Lemma 1 (greedy factorization, including the repaired $q>p$ subcase);
Lemma 2 ($B$ properties); Lemma 3 ($\log B<n/2$); Lemma 4 (bounds on $X$);
the unconditional $4\mid n$ or $9\mid n$ case via Bertrand's postulate;
the Nagura/Dusart prime-existence step; Lean formalization status;
references.

## Honest scope

- **Unconditional in Lean** (Mathlib Bertrand only):
  Lemmas 1–4 (`greedy_factorization`, `B_props`, `log_B_lt_half_n`,
  `targetX_bounds`), the assembly lemma `a_pos_of_prime_in_interval`, and
  `a_pos_of_sq_dvd_two_or_three` ($a(n)>0$ for $n\ne4$ with $4\mid n$ or
  $9\mid n$).
- **Conditional in Lean, complete modulo published theorems:**
  `a182750_of_nagura_dusart : NaguraHypothesis → DusartHypothesis →
  A182750Conjecture`. These are explicit `Prop` hypotheses, not axioms:
  - `NaguraHypothesis` — Nagura (1952): for real $x\ge25$, a prime $p$ with
    $x<p<6x/5$.
  - `DusartHypothesis` — Dusart (2018, Prop. 6.8): for real $x\ge396738$, a
    prime $p$ with $x<p\le x\bigl(1+1/(25(\log x)^2)\bigr)$.
  
  Nagura (1952) and Dusart (Prop. 6.8, 2018) are *not* formalized in Lean
  in this repository; they are cited in the paper as published theorems
  and taken as named hypotheses in Lean. Formalizing them in Lean is the
  remaining gap for a fully unconditional Lean theorem (only the
  $q\in\{2,3\}$ case is unconditional today).

## Links

- OEIS A182750: https://oeis.org/A182750
- Lean statement: [`ProofGen/A182750/Statement.lean`](../../ProofGen/A182750/Statement.lean)
- Lean construction: [`ProofGen/A182750/Construction.lean`](../../ProofGen/A182750/Construction.lean)
- Lean barrel: [`ProofGen/A182750/Main.lean`](../../ProofGen/A182750/Main.lean)
- Existing research notes in this folder: [README.md](./README.md),
  [proof.md](./proof.md), [audit.lean](./audit.lean), [check_greedy.py](./check_greedy.py)

## Verification performed

- `lake build ProofGen.A182750.Main` — exit 0 (Build completed successfully;
  only style/deprecation linter warnings, no errors). The module contains
  12 audited theorems (3 in `Statement.lean`, 9 in `Construction.lean`),
  matching the root README and `audit.lean`.
- `lake env lean findings/a182750/audit.lean` — exit 0; all 12 theorems
  depend only on `[propext, Classical.choice, Quot.sound]` (no `sorry`,
  no custom axioms).
- `tectonic a182750.tex` — exit 0, **8 pages**, no undefined
  references/citations and no overfull boxes. Remaining warnings: five
  minor underfull `\hbox` (badness 1509–2726), plus the environment's
  `Fontconfig error: Cannot load default config file` note (does not
  affect output). PDF text extraction confirms authors/date and no `??`
  markers.

Pre-existing files in this folder (`README.md`, `proof.md`, `audit.lean`,
`check_greedy.py`) were not modified; this paper adds only
`a182750.tex`, `a182750.pdf`, and this `PAPER.md`.
