import ProofGen.Conjecture199.Conjecture199BJCompLemma11Full
import ProofGen.Conjecture199.Conjecture199BJCompRev
import ProofGen.Conjecture199.Conjecture199BJCompArcSym

/-!
# WOWII Conjecture 199 — Bigalke–Jung Lemma 11' (Mirror via Reversal, Module #175)

The exact cycle-reversal mirror of Module #174 (`BJCompLemma11Full`), obtained
by applying `lemma11_caseI_full` and `lemma11_caseII_full` to `revCyc cyc`:

1. **`lemma11'_caseI_full`**:
   For consecutive attachments `a, b` and `e, f` (`f ≠ b`), an arc
   `B : w_a → b` and a minimal arc `B0 : w_b → y` in `C(e, f)` yield `False`.
2. **`lemma11'_caseII_full`**:
   For consecutive attachments `a, b, c` (`3 ≤ |AttSet|`, `4 ≤ fdist b c`)
   and an arc `B : w_a → x` with `x ∈ C(u_b, c)` minimal (maximizing `fdist x a`)
   among arc targets of `w_a` in `C[b, c)`, yields `False`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma11Prime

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
open ProofGen.Conjecture199.BJCompLemma11Full
open ProofGen.Conjecture199.BJCompLemma11CaseIIFull
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 11', Case I (Module #175):**
Mirror of `lemma11_caseI_full` via `revCyc cyc`. -/
theorem lemma11'_caseI_full {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b e f y : Fin L}
    (hab : IsNextAtt G cyc H a b) (hef : IsNextAtt G cyc H e f) (hfb : f ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen e f y)
    (B : Arc G cyc H (cyc (cPred a)) (cyc b))
    (B0 : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hmin_y : ∀ t : Fin L, OnOpen e f t →
      Nonempty (Arc G cyc H (cyc (cPred b)) (cyc t)) → fdist t f ≤ fdist y f) :
    False := by
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk; rw [revCyc_apply] at hk; exact hdisj x hx (revIdx k) hk
  have habR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) := isNextAtt_revIdx hab
  have hefR : IsNextAtt G (revCyc cyc) H (revIdx f) (revIdx e) := isNextAtt_revIdx hef
  have hfbR : revIdx f ≠ revIdx b := fun h => hfb (revIdx_injective h)
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by rwa [hcardR]
  have hyR : OnOpen (revIdx f) (revIdx e) (revIdx y) := onOpen_revIdx_iff.mpr hy
  have e_a : revCyc cyc (cSucc (revIdx a)) = cyc (cPred a) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have e_b : revCyc cyc (cSucc (revIdx b)) = cyc (cPred b) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have BR : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx a))) (revCyc cyc (revIdx b)) := by
    rw [e_a, revCyc_apply, revIdx_involutive]; exact arcRev B
  have B0R : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx b))) (revCyc cyc (revIdx y)) := by
    rw [e_b, revCyc_apply, revIdx_involutive]; exact arcRev B0
  refine lemma11_caseI_full hmaxR hconn hdisjR habR hefR hfbR halphaR hyR BR B0R ?_
  intro t ht ⟨Bt⟩
  have ht_eq : t = revIdx (revIdx t) := (revIdx_involutive t).symm
  have htO : OnOpen e f (revIdx t) := onOpen_revIdx_iff.mp (ht_eq ▸ ht)
  have Bt' : Arc G cyc H (cyc (cPred b)) (cyc (revIdx t)) :=
    ⟨Bt.p.copy (by rw [e_b]) (by rw [revCyc_apply]),
     (Walk.isPath_copy _ _ _).mpr Bt.isPath,
     fun z hz h1 h2 => by
       rw [Walk.support_copy] at hz
       have hi := Bt.interior z hz (by rwa [e_b]) (by rwa [revCyc_apply])
       exact ⟨fun hc => hi.1 ((BJCompArcSym.Cmem_revCyc_iff cyc z).mpr hc), hi.2⟩⟩
  have hle := hmin_y (revIdx t) htO ⟨Bt'⟩
  have h1 : fdist (revIdx f) t = fdist (revIdx t) f := by
    conv_lhs => rw [ht_eq]
    exact fdist_revIdx f (revIdx t)
  have h2 : fdist (revIdx f) (revIdx y) = fdist y f := fdist_revIdx f y
  omega

/-- **Bigalke–Jung Lemma 11', Case II (Module #175):**
Mirror of `lemma11_caseII_full` via `revCyc cyc`. -/
theorem lemma11'_caseII_full {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard3 : 3 ≤ (AttSet G cyc H).card)
    {a b c x : Fin L}
    (hab : IsNextAtt G cyc H a b) (hbc : IsNextAtt G cyc H b c)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos (revIdx a) (revIdx c) < pos (revIdx a) (revIdx x))
    (hx2 : pos (revIdx a) (revIdx x) < pos (revIdx a) (cPred (revIdx b)))
    (hfdist4 : 4 ≤ fdist b c)
    (hB : Arc G cyc H (cyc (cPred a)) (cyc x))
    (hmax_x : ∀ t : Fin L,
      pos (revIdx a) (revIdx c) < pos (revIdx a) (revIdx t) →
      pos (revIdx a) (revIdx t) ≤ pos (revIdx a) (revIdx b) →
      Nonempty (Arc G cyc H (cyc (cPred a)) (cyc t)) →
      pos (revIdx a) (revIdx t) ≤ pos (revIdx a) (revIdx x)) :
    False := by
  have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ revCyc cyc k := by
    intro x hx k hk; rw [revCyc_apply] at hk; exact hdisj x hx (revIdx k) hk
  have hcardR : (AttSet G (revCyc cyc) H).card = (AttSet G cyc H).card :=
    card_AttSet_revIdx cyc H
  have hcard3R : 3 ≤ (AttSet G (revCyc cyc) H).card := by omega
  have halphaR : AlphaLe G ((AttSet G (revCyc cyc) H).card + 1) := by rwa [hcardR]
  have hbcR : IsNextAtt G (revCyc cyc) H (revIdx c) (revIdx b) := isNextAtt_revIdx hbc
  have habR : IsNextAtt G (revCyc cyc) H (revIdx b) (revIdx a) := isNextAtt_revIdx hab
  have hfdist4R : 4 ≤ fdist (revIdx c) (revIdx b) := by rw [fdist_revIdx]; exact hfdist4
  have e_a : revCyc cyc (cSucc (revIdx a)) = cyc (cPred a) := by
    rw [revCyc_apply, revIdx_cSucc, revIdx_involutive]
  have BR : Arc G (revCyc cyc) H (revCyc cyc (cSucc (revIdx a))) (revCyc cyc (revIdx x)) := by
    rw [e_a, revCyc_apply, revIdx_involutive]; exact arcRev hB
  refine lemma11_caseII_full hmaxR hconn hdisjR hcard3R hbcR habR halphaR hx1 hx2 hfdist4R BR ?_
  intro t ht1 ht2 ⟨Bt⟩
  have ht_eq : t = revIdx (revIdx t) := (revIdx_involutive t).symm
  have Bt' : Arc G cyc H (cyc (cPred a)) (cyc (revIdx t)) :=
    ⟨Bt.p.copy (by rw [e_a]) (by rw [revCyc_apply]),
     (Walk.isPath_copy _ _ _).mpr Bt.isPath,
     fun z hz h1 h2 => by
       rw [Walk.support_copy] at hz
       have hi := Bt.interior z hz (by rwa [e_a]) (by rwa [revCyc_apply])
       exact ⟨fun hc => hi.1 ((BJCompArcSym.Cmem_revCyc_iff cyc z).mpr hc), hi.2⟩⟩
  have hres := hmax_x (revIdx t) (ht_eq ▸ ht1) (ht_eq ▸ ht2) ⟨Bt'⟩
  rwa [revIdx_involutive] at hres

end ProofGen.Conjecture199.BJCompLemma11Prime
