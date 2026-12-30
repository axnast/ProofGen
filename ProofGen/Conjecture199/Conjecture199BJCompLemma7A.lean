import ProofGen.Conjecture199.Conjecture199BJCompLemma7Succ

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 7, `v_1` half: discharged cases (Module #149)

The `v_1` half of Bigalke-Jung (1979) Lemma 7 (target `v_1 = cyc a` in our
notation): given arcs `B0 : u_1 → w_1` and `B1 : u_1 → y0` on a later segment
`L_i` (consecutive attachments `i, jn`, `i ≠ a`), there is no arc from
`C(u_1, w_1]` (`InLeftOpenSeg a b x`) to `v_1`.

This module discharges the two cases that reduce to Lemma 5(8)
(`lemma5_8`, whose target disjunction already includes `y = a`):

1. `y0 = w_i = cyc (cPred jn)`: then `B1` itself is the `Bj` arc of Lemma 5(8).
2. The Lemma 6 arc `w_i → u_a` (the `l = a` case in the proof of
   `lemma7_succ`, Module #75): its symmetric is `Bj`.

The remaining main case (`y0 ≠ w_i` and the Lemma 6 attachment `l ≠ a`) is
the documented open case: it needs the (6)-style spanning chain for target
`a`, whose piece order obstructs on the `u_1` double-cover.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma7A

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 7, `v_1` half via a `u_1 → w_i` arc:** given `Bj : u_1 → w_i`,
there is no arc from `C(u_1, w_1]` to `v_1 = cyc a` (Lemma 5(8), right
disjunct). -/
theorem lemma7_a_of_Bj {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x : Fin L} {t : V}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)))
    (B : Arc G cyc H (cyc x) t)
    (hx : InLeftOpenSeg a b x) (ht : t = cyc a) : False := by
  subst ht
  exact lemma5_8 hmax hconn hdisj hnext hnexti hia halpha B0 Bj B hx (Or.inr rfl)

/-- **Lemma 7, `v_1` half, case `y0 = w_i`:** if `B1 : u_1 → w_i`, there is
no arc from `C(u_1, w_1]` to `v_1`. -/
theorem lemma7_a_of_y0_eq_w {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 : Fin L} {t : V}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (B1 : Arc G cyc H (cyc (cSucc a)) (cyc y0))
    (hy0w : y0 = cPred jn)
    (B : Arc G cyc H (cyc x) t)
    (hx : InLeftOpenSeg a b x) (ht : t = cyc a) : False := by
  have Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)) := by
    rw [← hy0w]
    exact B1
  exact lemma7_a_of_Bj hmax hconn hdisj hnext hnexti hia halpha B0 Bj B hx ht

/-- **Lemma 7, `v_1` half, Lemma 6 `l = a` case:** if the Lemma 6 arc
`w_i → u_a` exists, there is no arc from `C(u_1, w_1]` to `v_1`. -/
theorem lemma7_a_of_lemma6_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x : Fin L} {t : V}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (arc6 : Arc G cyc H (cyc (cPred jn)) (cyc (cSucc a)))
    (B : Arc G cyc H (cyc x) t)
    (hx : InLeftOpenSeg a b x) (ht : t = cyc a) : False :=
  lemma7_a_of_Bj hmax hconn hdisj hnext hnexti hia halpha B0 arc6.symm B hx ht

end ProofGen.Conjecture199.BJCompLemma7A
