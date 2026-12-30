import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompArcSym
import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 5(9) by reversal (Module #74)

Completes Bigalke-Jung (1979) Lemma 5: clause (9) is obtained from clause (8)
(`lemma5_8` in Module #71) by applying it to the reversed cycle `revCyc cyc`,
where successors and predecessors trade places.

**Lemma 5(9):** given arcs `B0` from `u_1 = cyc (cSucc a)` to `w_1 = cyc (cPred b)`
and `Bi` from `u_i = cyc (cSucc i)` to `w_1`, there is no arc from the half-open
segment `C[u_1, w_1)` (`InRightOpenSeg a b x`) to either `v_2 = cyc b` or
`v_i = cyc i`.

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

namespace ProofGen.Conjecture199.BJCompLemma5Nine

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
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 5(9)**: in the case `i > j = 1` there is no arc from
`C[u_1,w_1)` to `{v_2, v_i}`.  Proved from Lemma 5(8) by cycle reversal. -/
theorem lemma5_9 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hi : AttIdx G cyc H i) (hia : a ≠ i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (Bi : Arc G cyc H (cyc (cSucc i)) (cyc (cPred b)))
    (B : Arc G cyc H (cyc x) (cyc y))
    (hx : InRightOpenSeg a b x) (hy : y = b ∨ y = i) : False := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hia' : i ≠ a := Ne.symm hia
  -- the next attachment after `i`, and its properties
  obtain ⟨inext, hnexti⟩ := exists_isNextAtt hi ⟨a, hnext.att_a, hia⟩
  have hpos_b_le_i : pos a b ≤ pos a i := by
    have h := hnext.min hi hia'
    simpa [pos] using h
  have hnexti_min : fdist i inext ≤ fdist i a :=
    hnexti.min hnext.att_a hia
  have hinext_ne_b : inext ≠ b := by
    intro hEq
    rw [hEq] at hnexti_min
    by_cases hbi : b = i
    · exact hnexti.ne (hbi.symm.trans hEq.symm)
    · have h1 : fdist a b ≤ fdist a i := by simpa [pos] using hpos_b_le_i
      have h2 : fdist a i + fdist i a = L := by
        have h := fdist_add_fdist_eq (i := a) (j := i) hia
        simpa using h
      have h3 : fdist b i + fdist i b = L := by
        have h := fdist_add_fdist_eq (i := b) (j := i) hbi
        simpa using h
      have h4 : fdist b i = fdist a i - fdist a b := by
        have h := fdist_eq_sub_of_pos_le a b i (by simpa [pos] using h1)
        simpa [pos] using h
      have h5 : 0 < fdist a b := hnext.fdist_pos
      omega
  -- transported data over the reversed cycle
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk
    rw [revCyc_apply] at hk
    exact hdisj x hx (revIdx k) hk
  have hnextR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) :=
    isNextAtt_revIdx hnext
  have hnextjR : IsNextAtt G (revCyc cyc) H (revIdx inext) (revIdx i) :=
    isNextAtt_revIdx hnexti
  have hja : revIdx inext ≠ revIdx b := by
    intro hEq
    exact hinext_ne_b (revIdx_injective hEq)
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by
    rwa [hcardR]
  -- endpoint identifications in the reversed cycle
  have e1 : revCyc cyc (cSucc (revIdx b)) = cyc (cPred b) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have e2 : revCyc cyc (cPred (revIdx a)) = cyc (cSucc a) := by
    rw [revCyc_apply, ← cSucc_revIdx, revIdx_involutive]
  have e3 : revCyc cyc (cPred (revIdx i)) = cyc (cSucc i) := by
    rw [revCyc_apply, ← cSucc_revIdx, revIdx_involutive]
  have e4 : revCyc cyc (revIdx x) = cyc x := by
    rw [revCyc_apply, revIdx_involutive]
  have e5 : revCyc cyc (revIdx y) = cyc y := by
    rw [revCyc_apply, revIdx_involutive]
  have B0' : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (cPred (revIdx a))) := by
    rw [e1, e2]
    exact arcRev B0.symm
  have Bj' : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b)))
      (revCyc cyc (cPred (revIdx i))) := by
    rw [e1, e3]
    exact arcRev Bi.symm
  have B' : Arc G (revCyc cyc) H (revCyc cyc (revIdx x))
      (revCyc cyc (revIdx y)) := by
    rw [e4, e5]
    exact arcRev B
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
  have hy' : revIdx y = revIdx i ∨ revIdx y = revIdx b := by
    rcases hy with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact lemma5_8 (cyc := revCyc cyc) hmaxR hconn hdisjR hnextR hnextjR hja
    halphaR B0' Bj' B' hx' hy'

end ProofGen.Conjecture199.BJCompLemma5Nine
