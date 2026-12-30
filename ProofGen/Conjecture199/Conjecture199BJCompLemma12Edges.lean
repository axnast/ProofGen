import ProofGen.Conjecture199.Conjecture199BJCompLemma12Prime
import ProofGen.Conjecture199.Conjecture199BJCompSatz3FourWay

/-!
# WOWII Conjecture 199 — Direct-Edge Lemma 12 / 12' Wrappers (Module #101)

Eliminates `Arc` boilerplate at call sites of Bigalke–Jung Lemma 12
(`BJCompLemma12Pack.lemma12_packaged`, Module #81) and Lemma 12'
(`BJCompLemma12Prime.lemma12'_packaged`, Module #82), and connects them
directly to the length-2 segment branch (`fdist a b = 3`) of
`BJCompSatz3FourWay.satz3_global_four_way` (Module #95):

1. `lemma12_of_adj`: direct-edge form of Lemma 12;
2. `lemma12'_of_adj`: direct-edge form of Lemma 12';
3. `no_adj_u1_consec_later_of_len2`: contrapositive — given `w_1 ~ y` on a
   later segment (`y ∉ U ∪ W`, `y^+ ∉ U`), `u_1` cannot be adjacent to two
   consecutive vertices `x, x^+` of a later segment (with Lemma 1/2 distinctness);
4. `no_adj_w1_consec_later_of_len2`: mirror contrapositive for `w_1` and `y, y^-`.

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

namespace ProofGen.Conjecture199.BJCompLemma12Edges

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma12Pack
open ProofGen.Conjecture199.BJCompLemma12Prime
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Direct-edge Lemma 12:** if `u_1` is adjacent to two consecutive vertices
`x, x^+` of a later segment and `w_1` is adjacent to `y` on a later segment
(with `y ∉ U ∪ W`, `y^+ ∉ U`, and Lemma 1/2 distinctness), contradiction. -/
theorem lemma12_of_adj {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (hx_adj : G.Adj (cyc (cSucc a)) (cyc x))
    (hx'_adj : G.Adj (cyc (cSucc a)) (cyc (cSucc x)))
    (hy_adj : G.Adj (cyc (cPred b)) (cyc y))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H)
    (hxy : x ≠ y) (hy_ne : y ≠ cPred a) (hx_ne : x ≠ cPred a)
    (hxl : ∀ l : Fin L, G.Adj (cyc (cSucc y)) (cyc (cSucc l)) → l ≠ x) :
    False :=
  lemma12_packaged hmax hconn hdisj hnext halpha hfdist3
    (Arc.of_adj hx_adj) (Arc.of_adj hx'_adj) (Arc.of_adj hy_adj)
    hx_pos hy_pos hyU_succ hyU hyW hxy hy_ne hx_ne hxl

/-- **Direct-edge Lemma 12':** mirror form for `w_1` adjacent to consecutive
`y, y^-` and `u_1` adjacent to `z` on a later segment. -/
theorem lemma12'_of_adj {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (hy_adj : G.Adj (cyc (cPred b)) (cyc y))
    (hy'_adj : G.Adj (cyc (cPred b)) (cyc (cPred y)))
    (hz_adj : G.Adj (cyc (cSucc a)) (cyc z))
    (hy_pos : 3 < fdist y b) (hz_pos : 3 < fdist z b)
    (hzW_succ : cyc (cPred z) ∉ WPred G cyc H)
    (hzW : cyc z ∉ WPred G cyc H) (hzU : cyc z ∉ USucc G cyc H)
    (hyz : y ≠ z) (hz_ne : z ≠ cSucc b) (hy_ne : y ≠ cSucc b)
    (hyl : ∀ l : Fin L, G.Adj (cyc (cPred z)) (cyc (cPred l)) → l ≠ y) :
    False :=
  lemma12'_packaged hmax hconn hdisj hnext halpha hfdist3
    (Arc.of_adj hy_adj) (Arc.of_adj hy'_adj) (Arc.of_adj hz_adj)
    hy_pos hz_pos hzW_succ hzW hzU hyz hz_ne hy_ne hyl

/-- Contrapositive form of `lemma12_of_adj`: in the length-2 regime, `u_1`
cannot be adjacent to both `x` and `x^+` on a later segment when `w_1 ~ y`
holds on a distinct later segment vertex avoiding `U ∪ W`. -/
theorem no_adj_u1_consec_later_of_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (hx_adj : G.Adj (cyc (cSucc a)) (cyc x))
    (hy_adj : G.Adj (cyc (cPred b)) (cyc y))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H)
    (hxy : x ≠ y) (hy_ne : y ≠ cPred a) (hx_ne : x ≠ cPred a)
    (hxl : ∀ l : Fin L, G.Adj (cyc (cSucc y)) (cyc (cSucc l)) → l ≠ x) :
    ¬ G.Adj (cyc (cSucc a)) (cyc (cSucc x)) :=
  fun hx'_adj => lemma12_of_adj hmax hconn hdisj hnext halpha hfdist3
    hx_adj hx'_adj hy_adj hx_pos hy_pos hyU_succ hyU hyW hxy hy_ne hx_ne hxl

/-- Contrapositive form of `lemma12'_of_adj`: in the length-2 regime, `w_1`
cannot be adjacent to both `y` and `y^-` on a later segment when `u_1 ~ z`
holds on a distinct later segment vertex avoiding `U ∪ W`. -/
theorem no_adj_w1_consec_later_of_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (hy_adj : G.Adj (cyc (cPred b)) (cyc y))
    (hz_adj : G.Adj (cyc (cSucc a)) (cyc z))
    (hy_pos : 3 < fdist y b) (hz_pos : 3 < fdist z b)
    (hzW_succ : cyc (cPred z) ∉ WPred G cyc H)
    (hzW : cyc z ∉ WPred G cyc H) (hzU : cyc z ∉ USucc G cyc H)
    (hyz : y ≠ z) (hz_ne : z ≠ cSucc b) (hy_ne : y ≠ cSucc b)
    (hyl : ∀ l : Fin L, G.Adj (cyc (cPred z)) (cyc (cPred l)) → l ≠ y) :
    ¬ G.Adj (cyc (cPred b)) (cyc (cPred y)) :=
  fun hy'_adj => lemma12'_of_adj hmax hconn hdisj hnext halpha hfdist3
    hy_adj hy'_adj hz_adj hy_pos hz_pos hzW_succ hzW hzU hyz hz_ne hy_ne hyl

end ProofGen.Conjecture199.BJCompLemma12Edges
