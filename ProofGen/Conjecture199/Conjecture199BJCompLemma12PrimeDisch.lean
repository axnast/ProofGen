import ProofGen.Conjecture199.Conjecture199BJCompLemma12Disch

/-!
# WOWII Conjecture 199 — Lemma 12' Full Discharged Mirror (Module #177)

Applies `lemma12_disch` (Module #176) to `revCyc cyc` to eliminate **both**
`hz_ne` AND `hyl` from `lemma12'_packaged` (Module #82)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma12PrimeDisch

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
open ProofGen.Conjecture199.BJCompLemma12Disch
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 12', discharged mirror (Module #177):**
Eliminates both `hz_ne` and `hyl` from `lemma12'_packaged` (#82). -/
theorem lemma12'_disch {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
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
    (hyz : y ≠ z) (hy_ne : y ≠ cSucc b) :
    False := by
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk; rw [revCyc_apply] at hk; exact hdisj x hx (revIdx k) hk
  have hnextR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) :=
    isNextAtt_revIdx hnext
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by rwa [hcardR]
  have hfdist3R : fdist (revIdx b) (revIdx a) = 3 := by
    rw [fdist_revIdx]; exact hfdist3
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
      (revCyc cyc (revIdx y)) := by rw [e1, ey]; exact arcRev Bx
  have Bx'R : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (cSucc (revIdx y))) := by rw [e1, eyp]; exact arcRev Bx'
  have B''R : Arc G (revCyc cyc) H (revCyc cyc (cPred (revIdx a)))
      (revCyc cyc (revIdx z)) := by rw [e2, ez]; exact arcRev B''
  have hx_posR : 3 < pos (revIdx b) (revIdx y) := by
    show 3 < fdist (revIdx b) (revIdx y); rw [fdist_revIdx]; exact hy_pos
  have hy_posR : 3 < pos (revIdx b) (revIdx z) := by
    show 3 < fdist (revIdx b) (revIdx z); rw [fdist_revIdx]; exact hz_pos
  have hyU_succR : revCyc cyc (cSucc (revIdx z)) ∉ USucc G (revCyc cyc) H := by
    rw [ezp, USucc_revCyc]; exact hzW_succ
  have hyUR : revCyc cyc (revIdx z) ∉ USucc G (revCyc cyc) H := by
    rw [ez, USucc_revCyc]; exact hzW
  have hyWR : revCyc cyc (revIdx z) ∉ WPred G (revCyc cyc) H := by
    rw [ez, WPred_revCyc]; exact hzU
  have hxyR : revIdx y ≠ revIdx z := fun h => hyz (revIdx_injective h)
  have hx_neR : revIdx y ≠ cPred (revIdx b) := by
    intro h; apply hy_ne; apply revIdx_injective; rw [revIdx_cSucc]; exact h
  exact lemma12_disch (cyc := revCyc cyc) hmaxR hconn hdisjR hnextR
    halphaR hfdist3R BxR Bx'R B''R hx_posR hy_posR hyU_succR hyUR hyWR
    hxyR hx_neR

end ProofGen.Conjecture199.BJCompLemma12PrimeDisch
