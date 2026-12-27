# Disproof and Complete Resolution of the Gurvich–Naumova Multiplicity Conjecture for 3-Good Partitions

`f(3^t-6)=2` for all `t>=3` (disproving the conjectured `f(n)>2`), with the complete classification `f(n)=1` iff `n` in `N1`, `f(n)=2` iff `n` in `N2`, and `f(n)>=3` otherwise — proved modulo the cited established results B1–B3 (Bhattacharjee–Bhattacharya).

## Artifacts

- [`gurvich_naumova_multiplicity.pdf`](gurvich_naumova_multiplicity.pdf): *Disproof and Complete Resolution of the Gurvich–Naumova Multiplicity Conjecture for 3-Good Partitions* (Rajveersinh Pardeshi and Ayan Asthana, ProofGen Project, December 2026). Source: [`gurvich_naumova_multiplicity.tex`](gurvich_naumova_multiplicity.tex).
- [`../../ProofGen/GurvichNaumova/Main.lean`](../../ProofGen/GurvichNaumova/Main.lean): Lean 4 verified core only —
  - `lemma2_sum_six`, `lemma2_sum_fifteen` (Lemma 2, with positivity hypothesis)
  - `upper_half_part` (Lemma 1(i) upper-half fact)
  - the two explicit partitions and `f_eq_two_sub_six : f(3^t-6)=2` for `t>=3`
  - `f_one`, `f_two`, `f_three`, `f_four` (`f(1)=f(2)=f(3)=f(4)=1`)
  - `not_inN1_and_inN2` (`N1 ∩ N2 = ∅`)

## Honest scope

The Lean formalization does **not** formalize existence for all `n`, Proposition 1 in full, or Lemmas 3–6 / the `f>=3` direction; it must not be cited as proving the full classification. The paper proof is complete modulo B1–B3. Full `lake build`: 19520 jobs, exit 0; axioms `[propext, Classical.choice, Quot.sound]`.

## Reproduce

```bash
tectonic findings/gurvich_naumova/gurvich_naumova_multiplicity.tex
lake build ProofGen.GurvichNaumova.Main
```
