import ProofGen.Conjecture199.Conjecture199BJCompLemma12Core

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 12, packaging (Module #81)

Packages the geometric core (`false_of_two_u1_arcs_later_segment`, Module #79)
with the adjacency step (`exists_adj_succ_y_w1`, Module #79): given arcs from
`u_1` to two consecutive vertices `x, x^+` of a later segment and an arc `B''`
from `w_1` to `y` on another later segment (with `y ∉ U ∪ W`, `y^+ ∉ U`, as
supplied by Lemmas 1 and 10 in the paper), obtain the adjacency `y^+ u_l` and
conclude `False`.

The non-identification hypotheses `x ≠ y`, `x ≠ cPred a`, `y ≠ cPred a` and
`x ≠ l` for the obtained `l` are the conclusions of Lemmas 1 and 2 in the
paper; they are kept explicit here.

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

namespace ProofGen.Conjecture199.BJCompLemma12Pack

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma12Core
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 12, packaged form:** two arcs from `u_1` to
consecutive vertices `x, x^+` of a later segment, together with an arc `B''`
from `w_1` to `y` on a later segment (with the Lemma 1/2 non-identifications
as explicit hypotheses), contradict maximality. -/
theorem lemma12_packaged {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x)))
    (B'' : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H)
    (hxy : x ≠ y) (hy_ne : y ≠ cPred a) (hx_ne : x ≠ cPred a)
    (hxl : ∀ l : Fin L, G.Adj (cyc (cSucc y)) (cyc (cSucc l)) → l ≠ x) :
    False := by
  classical
  obtain ⟨l, hl_att, hl_pos1, hl_pos2, hadj⟩ :=
    exists_adj_succ_y_w1 hmax hconn hdisj hnext halpha hfdist3 hy_pos B''
      hyU_succ hyU hyW
  exact false_of_two_u1_arcs_later_segment hmax hconn hdisj hnext hfdist3
    hl_att Bx Bx' B'' hadj hx_pos hy_pos hl_pos1 hl_pos2
    (Ne.symm (hxl l hadj)) hxy hy_ne hx_ne

end ProofGen.Conjecture199.BJCompLemma12Pack
