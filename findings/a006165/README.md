# Peter Bala's Six Conjectures on OEIS A006165

Research paper (self-contained mathematical proof, not a formalization report):

- [`a006165.tex`](a006165.tex) — LaTeX source (article, 11pt)
- [`a006165.pdf`](a006165.pdf) — compiled PDF, **6 pages**
- Authors: Rajveersinh Pardeshi and Ayan Asthana ("ProofGen Project"), December 2026

## Status

The paper proves all six conjectures for every `n ≥ 2` (and every
`k ≥ 2` in (vi)):

1. Dyadic closed form on `[2^m, 2^{m+1}]`:
   `a(n) = min(n − 2^{m−1}, 2^m)` (ramp, then plateau), proved by
   induction on `m` from the even/odd splitting rules.
2. The same ramp-and-plateau closed form for every iterate:
   `a^{(k)}(n) = min(n − 2^m + 2^{m−k}, 2^{m+1−k})` for `1 ≤ k ≤ m`,
   plus `a^{(k)}(n) = 1` for `n ≤ 2^k`, and the preceding-block
   plateau `a^{(k)}(x) = 2^{m−k}` on `[(2^k−1)2^{m−k}, 2^m]`.
3. Conjectures (iv) and (iii) by tracking `n`, `n − a(n)`,
   `n − a^{(2)}(n)` through two adjacent dyadic blocks
   (`q = 2^{m−2}` rescaling, four ranges); (i) and (ii) as
   corollaries; (vi) by the preceding-block plateau and four
   ranges relative to `2^m + h, 2^m + 2h, 2^m + 3h`
   (`h = 2^{m−k}`); (v) from (iv) and (vi) at `k = 2`.
4. Sharpness: (vi) fails at `k = 1`, `n = 5`
   (left side `1`, right side `2`), proved by direct computation.

Companion formal proofs live in the repository at
[`ProofGen/A006165/Defs.lean`](../../ProofGen/A006165/Defs.lean)
(definitions and the verbatim statements of (i)–(vi), with Bala's
conjectures dated July 31, 2022 as recorded there) and
[`ProofGen/A006165/Proof.lean`](../../ProofGen/A006165/Proof.lean)
(the formal proof of all six). The paper's proofs are
self-contained and do not depend on them; its final
"Formal verification" note (under 100 words) states only that
those companion files exist.

## Reproduce

Paper:

```bash
cd findings/a006165
tectonic a006165.tex
```

Verified in this worktree: `tectonic` exit 0, 6 pages, no `??` or
undefined references in the extracted PDF text, and the `.log`
(obtained via a second run with `--keep-logs --outdir <tmp>`)
contains no LaTeX warnings (no undefined references, no
overfull/underfull boxes). The only stderr note is tectonic's
own `Fontconfig error: Cannot load default config file` system
message, which does not affect the output.

Formalization (module name verified against the imports at
`ProofGen.lean:31-32`, which import `ProofGen.A006165.Defs` and
`ProofGen.A006165.Proof`):

```bash
lake build ProofGen.A006165.Proof
```

Build test in this worktree (honest status): **not completed**.
`lake build ProofGen.A006165.Proof` was run and exited 1 before
any `A006165` target was reached. The failures were in
dependency targets (`Batteries.*`, `Mathlib.*`,
`ImportGraph.WorkspaceModel.Build`): `permission denied` writing
an `.olean`, failed reads of toolchain `.olean`/`.ir` files,
`std::bad_alloc`, and an initial stale
`LeanSearchClient/.git/index.lock` — consistent with concurrent
builds sharing this worktree's `.lake` directory rather than
errors in the `A006165` sources, none of which were reported.
Re-run the command above in a quiescent checkout to obtain a
clean kernel check; until then, treat the Lean status as
"formal proofs present in source, not re-verified in this
session", and the paper above as the (complete) mathematical
proof.

## Sanity check (evidence only, not part of the proof)

Before writing the paper, the statements and closed forms were
checked numerically for all `n ≤ 2000` and `k ≤ 8` (all six
identities, Lemma 1/3/4 formulas, the small-value lemma, and the
`k = 1`, `n = 5` failure) by direct evaluation of the recurrence.
No discrepancies were found. This computation is only a
transcription check; the proof is the argument in the paper.
