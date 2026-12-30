import ProofGen.Conjecture199.Conjecture199BJCompLemma7Succ
import ProofGen.Conjecture199.Conjecture199BJCompLemma5Nine

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 7' by reversal (Module #80)

The predecessor form of Bigalke-Jung (1979) Lemma 7, obtained from the
successor form `lemma7_succ` (Module #75) by applying it to the reversed cycle
`revCyc cyc`, where successors and predecessors trade places.

**Lemma 7':** given an arc `B0` from `w_1 = cyc (cPred b)` to
`u_1 = cyc (cSucc a)` and an arc `B1` from `w_1` to `y0` on the later segment
`L_i` (consecutive attachments `i, jn`, with `jn ≠ b`), there is no arc from
the half-open segment `C[u_1, w_1)` (`InRightOpenSeg a b x`) to `v_i = cyc i`.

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

namespace ProofGen.Conjecture199.BJCompLemma7Pred

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompArcSym
open ProofGen.Conjecture199.BJCompLemma7Succ
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 7'**: given arcs `B0` from `w_1` to `u_1` and `B1`
from `w_1` to a vertex `y0` on a later segment `L_i`, there is no arc from
`C[u_1, w_1)` to `v_i = cyc i`.  Proved from Lemma 7 (`lemma7_succ`) by cycle
reversal. -/
theorem lemma7_pred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 : Fin L} {t : V}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cPred b)) (cyc (cSucc a)))
    (B1 : Arc G cyc H (cyc (cPred b)) (cyc y0))
    (hy0 : OnOpen i jn y0)
    (B : Arc G cyc H (cyc x) t)
    (hx : InRightOpenSeg a b x) (ht : t = cyc i) : False := by
  classical
  subst ht
  -- transported data over the reversed cycle
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk
    rw [revCyc_apply] at hk
    exact hdisj x hx (revIdx k) hk
  have hnextR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) :=
    isNextAtt_revIdx hnext
  have hnextiR : IsNextAtt G (revCyc cyc) H (revIdx jn) (revIdx i) :=
    isNextAtt_revIdx hnexti
  have hia' : revIdx jn ≠ revIdx b := by
    intro hEq
    exact hjb (revIdx_injective hEq)
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by
    rwa [hcardR]
  -- endpoint identifications in the reversed cycle
  have e1 : revCyc cyc (cSucc (revIdx b)) = cyc (cPred b) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have e2 : revCyc cyc (cPred (revIdx a)) = cyc (cSucc a) := by
    rw [revCyc_apply, ← cSucc_revIdx, revIdx_involutive]
  have e4 : revCyc cyc (revIdx x) = cyc x := by
    rw [revCyc_apply, revIdx_involutive]
  have e5 : revCyc cyc (revIdx y0) = cyc y0 := by
    rw [revCyc_apply, revIdx_involutive]
  have e6 : revCyc cyc (revIdx i) = cyc i := by
    rw [revCyc_apply, revIdx_involutive]
  have B0' : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (cPred (revIdx a))) := by
    rw [e1, e2]
    exact arcRev B0
  have B1' : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (revIdx y0)) := by
    rw [e1, e5]
    exact arcRev B1
  have B' : Arc G (revCyc cyc) H (revCyc cyc (revIdx x))
      (revCyc cyc (revIdx i)) := by
    rw [e4, e6]
    exact arcRev B
  -- the open-segment hypothesis transports through reversal
  have hy0' : OnOpen (revIdx jn) (revIdx i) (revIdx y0) := by
    obtain ⟨hy01, hy02⟩ := hy0
    have hfd : fdist i y0 + fdist y0 jn = fdist i jn := by
      have h := fdist_eq_sub_of_pos_le i y0 jn (le_of_lt hy02)
      have hp1 : pos i jn = fdist i jn := rfl
      have hp2 : pos i y0 = fdist i y0 := rfl
      omega
    refine ⟨?_, ?_⟩
    · show 0 < fdist (revIdx jn) (revIdx y0)
      rw [fdist_revIdx]
      omega
    · show fdist (revIdx jn) (revIdx y0) < fdist (revIdx jn) (revIdx i)
      rw [fdist_revIdx, fdist_revIdx]
      omega
  have hx' : InLeftOpenSeg (revIdx b) (revIdx a) (revIdx x) := by
    have hfxb : fdist x b = pos a b - pos a x := by
      have hle : pos a x ≤ pos a b := by unfold InRightOpenSeg at hx; omega
      have h := fdist_eq_sub_of_pos_le a x b hle
      simpa [pos] using h
    constructor
    · have h1 : pos (revIdx b) (revIdx x) = fdist x b := by
        simp only [pos, fdist_revIdx]
      rw [h1, hfxb]
      unfold InRightOpenSeg at hx
      omega
    · have h1 : pos (revIdx b) (revIdx x) = fdist x b := by
        simp only [pos, fdist_revIdx]
      have h2 : pos (revIdx b) (revIdx a) = pos a b := by
        simp only [pos, fdist_revIdx]
      rw [h1, h2, hfxb]
      unfold InRightOpenSeg at hx
      omega
  exact lemma7_succ (cyc := revCyc cyc) hmaxR hconn hdisjR hnextR hnextiR hia'
    halphaR B0' B1' hy0' B' hx' rfl

end ProofGen.Conjecture199.BJCompLemma7Pred
