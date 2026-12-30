import ProofGen.Conjecture199.Conjecture199BJCompLemma9V

/-!
# WOWII Conjecture 199 — Dual Segment-Leaving Wrappers for Lemma 8/9 (Module #97)

Adds the mirror (`lemma7_pred`) segment-leaving wrappers complementing
`BJCompLemma9V` (Module #96):
1. `no_edge_rightOpenSeg_to_H`: no vertex of `C[u_1, w_1)` is adjacent to any `h ∈ H`;
2. `no_edge_rightOpenSeg_to_prev_att`: under `w_1 ~ u_1` and `w_1 ~ y0` on `L_i` (`jn ≠ b`),
   no vertex of `C[u_1, w_1)` is adjacent to `v_i = cyc i`;
3. `no_edge_inInner_to_H`: no strict interior vertex of `L_1` is adjacent to any `h ∈ H`;
4. `no_edge_inInner_to_att_pair`: when `u_1 ~ w_1`, `u_1 ~ y0`, and `w_1 ~ z0` on `L_i`
   (with `i ≠ a`, `jn ≠ b`), **neither** `v_i` nor `v_{i+1}` has an edge from the
   strict interior `C(u_1, w_1)`.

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

namespace ProofGen.Conjecture199.BJCompLemma9VPred

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma5Nine
open ProofGen.Conjecture199.BJCompLemma7Pred
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No vertex of `C[u_1, w_1)` (`InRightOpenSeg a b x`) is adjacent to any `h ∈ H`. -/
lemma no_edge_rightOpenSeg_to_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b x : Fin L}
    (hnext : IsNextAtt G cyc H a b) (hx : InRightOpenSeg a b x)
    {h : V} (hh : h ∈ H) : ¬ G.Adj (cyc x) h := by
  intro hadj
  have hx_att : AttIdx G cyc H x := ⟨h, hh, hadj⟩
  have h1 : 0 < fdist a x := hx.1
  have h2 : fdist a x + 1 < fdist a b := hx.2
  have hx_open : OnOpen a b x := ⟨h1, by omega⟩
  exact hnext.not_att_of_onOpen hx_open hx_att

/-- **Lemma 7' wrapper:** under `w_1 ~ u_1` and `w_1 ~ y0` on `L_i = C(v_i, v_{i+1})`
(`jn ≠ b`), no vertex of `C[u_1, w_1)` is adjacent to `v_i = cyc i`. -/
lemma no_edge_rightOpenSeg_to_prev_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cPred b)) (cyc (cSucc a)))
    (hB1 : G.Adj (cyc (cPred b)) (cyc y0))
    (hy0 : OnOpen i jn y0) (hx : InRightOpenSeg a b x) :
    ¬ G.Adj (cyc x) (cyc i) :=
  fun hadj => lemma7_pred hmax hconn hdisj hnext hnexti hjb halpha
    (Arc.of_adj hB0) (Arc.of_adj hB1) hy0 (Arc.of_adj hadj) hx rfl

/-- A strict interior vertex `InInner a b x` lies in `InLeftOpenSeg a b x`. -/
lemma inLeftOpenSeg_of_inInner {L : ℕ} {a b x : Fin L}
    (hx : InInner a b x) : InLeftOpenSeg a b x := by
  have h1 : 2 ≤ fdist a x := hx.2.1
  have h2 : fdist a x + 2 ≤ fdist a b := hx.2.2
  exact ⟨by show 1 < fdist a x; omega, by show fdist a x < fdist a b; omega⟩

/-- A strict interior vertex `InInner a b x` lies in `InRightOpenSeg a b x`. -/
lemma inRightOpenSeg_of_inInner {L : ℕ} {a b x : Fin L}
    (hx : InInner a b x) : InRightOpenSeg a b x := by
  have h1 : 2 ≤ fdist a x := hx.2.1
  have h2 : fdist a x + 2 ≤ fdist a b := hx.2.2
  exact ⟨by show 0 < fdist a x; omega, by show fdist a x + 1 < fdist a b; omega⟩

/-- **Combined Lemma 7 + Lemma 7' barrier:** under `u_1 ~ w_1`, `u_1 ~ y0`, and
`w_1 ~ z0` on `L_i = C(v_i, v_{i+1})` (`i ≠ a`, `jn ≠ b`), no strict interior vertex
of `L_1` is adjacent to `v_i`, to `v_{i+1}`, or to any `h ∈ H`. -/
theorem no_edge_inInner_to_att_pair {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a) (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0) (hx : InInner a b x) :
    ¬ G.Adj (cyc x) (cyc i) ∧
    ¬ G.Adj (cyc x) (cyc jn) ∧
    (∀ h ∈ H, ¬ G.Adj (cyc x) h) := by
  have hxL := inLeftOpenSeg_of_inInner hx
  have hxR := inRightOpenSeg_of_inInner hx
  refine ⟨?_, ?_, ?_⟩
  · exact no_edge_rightOpenSeg_to_prev_att hmax hconn hdisj hnext hnexti hjb
      halpha hB0.symm hB2 hz0 hxR
  · exact no_edge_leftOpenSeg_to_next_att hmax hconn hdisj hnext hnexti hia
      halpha hB0 hB1 hy0 hxL
  · intro h hh
    exact no_edge_leftOpenSeg_to_H hnext hxL hh

end ProofGen.Conjecture199.BJCompLemma9VPred
