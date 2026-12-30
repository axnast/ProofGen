import ProofGen.Conjecture199.Conjecture199BJCompLemma9CaseB2Closed
import ProofGen.Conjecture199.Conjecture199BJCompLemma7A

/-!
# WOWII Conjecture 199 — Lemma 9 Case (II) Discharged Closure (Module #155)

Eliminates the explicit `hno_att_a_adj` and `hno_att_a_arc` hypotheses from
Module #153 (`lemma9B2_closed_false`) in the two cases discharged by Module #149
(`BJCompLemma7A`):

1. **`lemma9B2_closed_false_of_y0_eq_w`**:
   When `y0 = cPred jn` (i.e. `B1` lands at `w_i`), `lemma7_a_of_y0_eq_w`
   discharges both `hno_att_a_adj` and `hno_att_a_arc` directly!
2. **`lemma9B2_closed_false_of_lemma6_arc`**:
   When the Lemma 6 arc `w_i → u_a` exists, `lemma7_a_of_lemma6_arc`
   discharges both `hno_att_a_adj` and `hno_att_a_arc` directly!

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

namespace ProofGen.Conjecture199.BJCompLemma9CaseB2Disch

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma9VPred
open ProofGen.Conjecture199.BJCompLemma7A
open ProofGen.Conjecture199.BJCompLemma9CaseB2Closed
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 9 Case (II) discharged closure (`y0 = w_i` case, Module #155).** -/
theorem lemma9B2_closed_false_of_y0_eq_w {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b a2 i jn z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (ha2 : AttIdx G cyc H a2)
    (hnexti : IsNextAtt G cyc H i jn)
    (h2a : a2 ≠ a) (hia : i ≠ a) (hi2 : i ≠ a2)
    (hjna : jn ≠ a) (hjni : jn ≠ i) (hjn2 : jn ≠ a2)
    (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc (cPred jn)))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hno_att_a2_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc a2))
    (hno_att_a2_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a2), False) :
    False := by
  have hy0 : OnOpen i jn (cPred jn) := by
    have hge : 2 ≤ fdist i jn := IsNextAtt.fdist_ge_two hmax hconn hdisj hnexti
    have hpred := pos_cPred_of_ne (base := i) (a := jn) hnexti.ne
    have h1 : pos i jn = fdist i jn := rfl
    have h2 : pos i (cPred jn) = fdist i (cPred jn) := rfl
    exact ⟨by omega, by omega⟩
  have hB0arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)) := Arc.of_adj hB0
  have hB1arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)) := Arc.of_adj hB1
  exact lemma9B2_closed_false hmax hconn hdisj hHno hG hκ hr hcard_ne_one hHne
    hnext ha2 hnexti h2a hia hi2 hjna hjni hjn2 hjb halpha hB0 hB1 hB2 hy0 hz0 hfdist4
    (fun s hs hadj =>
      lemma7_a_of_y0_eq_w hmax hconn hdisj hnext hnexti hia halpha hB0arc hB1arc
        rfl (Arc.of_adj hadj) (inLeftOpenSeg_of_inInner hs) rfl)
    (fun s hs B =>
      lemma7_a_of_y0_eq_w hmax hconn hdisj hnext hnexti hia halpha hB0arc hB1arc
        rfl B (inLeftOpenSeg_of_inInner hs) rfl)
    hno_att_a2_adj hno_att_a2_arc

/-- **Lemma 9 Case (II) discharged closure (Lemma 6 arc `w_i → u_a` case, Module #155).** -/
theorem lemma9B2_closed_false_of_lemma6_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b a2 i jn y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (ha2 : AttIdx G cyc H a2)
    (hnexti : IsNextAtt G cyc H i jn)
    (h2a : a2 ≠ a) (hia : i ≠ a) (hi2 : i ≠ a2)
    (hjna : jn ≠ a) (hjni : jn ≠ i) (hjn2 : jn ≠ a2)
    (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (B6 : Arc G cyc H (cyc (cPred jn)) (cyc (cSucc a)))
    (hno_att_a2_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc a2))
    (hno_att_a2_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a2), False) :
    False := by
  have hB0arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)) := Arc.of_adj hB0
  exact lemma9B2_closed_false hmax hconn hdisj hHno hG hκ hr hcard_ne_one hHne
    hnext ha2 hnexti h2a hia hi2 hjna hjni hjn2 hjb halpha hB0 hB1 hB2 hy0 hz0 hfdist4
    (fun s hs hadj =>
      lemma7_a_of_lemma6_arc hmax hconn hdisj hnext hnexti hia halpha hB0arc
        B6 (Arc.of_adj hadj) (inLeftOpenSeg_of_inInner hs) rfl)
    (fun s hs B =>
      lemma7_a_of_lemma6_arc hmax hconn hdisj hnext hnexti hia halpha hB0arc
        B6 B (inLeftOpenSeg_of_inInner hs) rfl)
    hno_att_a2_adj hno_att_a2_arc

end ProofGen.Conjecture199.BJCompLemma9CaseB2Disch
