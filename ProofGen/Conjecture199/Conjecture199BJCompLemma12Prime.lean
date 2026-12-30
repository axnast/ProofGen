import ProofGen.Conjecture199.Conjecture199BJCompLemma12Pack
import ProofGen.Conjecture199.Conjecture199BJCompLemma5Nine
import ProofGen.Conjecture199.Conjecture199BJCompRev
import ProofGen.Conjecture199.Conjecture199BJCompArcSym

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 12' by reversal (Module #82)

The mirror form of Bigalke-Jung (1979) Lemma 12, obtained from the packaged
Lemma 12 (`lemma12_packaged`, Module #81) by applying it to the reversed cycle
`revCyc cyc`.

**Lemma 12':** given arcs from `w_1` to two consecutive vertices `y, y^-` of a
later segment and an arc from `u_1` to `z` on a later segment (with the mirror
non-membership and non-identification hypotheses), maximality is contradicted.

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

namespace ProofGen.Conjecture199.BJCompLemma12Prime

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompArcSym
open ProofGen.Conjecture199.BJCompLemma12Pack
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 12'**: two arcs from `w_1` to consecutive vertices
`y, y^-` of a later segment, together with an arc from `u_1` to `z` on a later
segment (with the mirror Lemma 1/2 non-identifications as explicit hypotheses),
contradict maximality. -/
theorem lemma12'_packaged {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cPred b)) (cyc y))
    (Bx' : Arc G cyc H (cyc (cPred b)) (cyc (cPred y)))
    (B'' : Arc G cyc H (cyc (cSucc a)) (cyc z))
    (hy_pos : 3 < fdist y b) (hz_pos : 3 < fdist z b)
    (hzW_succ : cyc (cPred z) ∉ WPred G cyc H)
    (hzW : cyc z ∉ WPred G cyc H) (hzU : cyc z ∉ USucc G cyc H)
    (hyz : y ≠ z) (hz_ne : z ≠ cSucc b) (hy_ne : y ≠ cSucc b)
    (hyl : ∀ l : Fin L, G.Adj (cyc (cPred z)) (cyc (cPred l)) → l ≠ y) :
    False := by
  classical
  -- transported data over the reversed cycle
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk
    rw [revCyc_apply] at hk
    exact hdisj x hx (revIdx k) hk
  have hnextR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) :=
    isNextAtt_revIdx hnext
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by
    rwa [hcardR]
  have hfdist3R : fdist (revIdx b) (revIdx a) = 3 := by
    rw [fdist_revIdx]
    exact hfdist3
  -- endpoint identifications in the reversed cycle
  have e1 : revCyc cyc (cSucc (revIdx b)) = cyc (cPred b) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have e2 : revCyc cyc (cPred (revIdx a)) = cyc (cSucc a) := by
    rw [revCyc_apply, ← cSucc_revIdx, revIdx_involutive]
  have ey : revCyc cyc (revIdx y) = cyc y := by
    rw [revCyc_apply, revIdx_involutive]
  have eyp : revCyc cyc (cSucc (revIdx y)) = cyc (cPred y) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have ez : revCyc cyc (revIdx z) = cyc z := by
    rw [revCyc_apply, revIdx_involutive]
  have ezp : revCyc cyc (cSucc (revIdx z)) = cyc (cPred z) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have BxR : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (revIdx y)) := by
    rw [e1, ey]
    exact arcRev Bx
  have Bx'R : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (cSucc (revIdx y))) := by
    rw [e1, eyp]
    exact arcRev Bx'
  have B''R : Arc G (revCyc cyc) H (revCyc cyc (cPred (revIdx a)))
      (revCyc cyc (revIdx z)) := by
    rw [e2, ez]
    exact arcRev B''
  have hx_posR : 3 < pos (revIdx b) (revIdx y) := by
    show 3 < fdist (revIdx b) (revIdx y)
    rw [fdist_revIdx]
    exact hy_pos
  have hy_posR : 3 < pos (revIdx b) (revIdx z) := by
    show 3 < fdist (revIdx b) (revIdx z)
    rw [fdist_revIdx]
    exact hz_pos
  have hyU_succR : revCyc cyc (cSucc (revIdx z)) ∉ USucc G (revCyc cyc) H := by
    rw [ezp, USucc_revCyc]
    exact hzW_succ
  have hyUR : revCyc cyc (revIdx z) ∉ USucc G (revCyc cyc) H := by
    rw [ez, USucc_revCyc]
    exact hzW
  have hyWR : revCyc cyc (revIdx z) ∉ WPred G (revCyc cyc) H := by
    rw [ez, WPred_revCyc]
    exact hzU
  have hxyR : revIdx y ≠ revIdx z :=
    fun h => hyz (revIdx_injective h)
  have hy_neR : revIdx z ≠ cPred (revIdx b) := by
    intro h
    apply hz_ne
    apply revIdx_injective
    rw [revIdx_cSucc]
    exact h
  have hx_neR : revIdx y ≠ cPred (revIdx b) := by
    intro h
    apply hy_ne
    apply revIdx_injective
    rw [revIdx_cSucc]
    exact h
  have hxlR : ∀ l : Fin L,
      G.Adj (revCyc cyc (cSucc (revIdx z))) (revCyc cyc (cSucc l)) →
      l ≠ revIdx y := by
    intro l hadj hl
    have e2' : revCyc cyc (cSucc l) = cyc (cPred (revIdx l)) := by
      rw [revCyc_apply, revIdx_cSucc]
    rw [ezp, e2'] at hadj
    have hly : revIdx l = y := by
      rw [hl, revIdx_involutive]
    exact hyl (revIdx l) hadj hly
  exact lemma12_packaged (cyc := revCyc cyc) hmaxR hconn hdisjR hnextR
    halphaR hfdist3R BxR Bx'R B''R hx_posR hy_posR hyU_succR hyUR hyWR
    hxyR hy_neR hx_neR hxlR

end ProofGen.Conjecture199.BJCompLemma12Prime
