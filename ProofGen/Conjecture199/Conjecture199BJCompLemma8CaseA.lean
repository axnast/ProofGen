import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 - Lemma 8, Case A conclusion (Module #84)

The concluding step of Case A in Bigalke-Jung (1979) Lemma 8: if an arc `B`
from `u_1` ends on the last segment `L_r = C[u_i, w_r]` (consecutive
attachments `i, a`, where `a` is the first attachment of `L_1`), then
`u_1 ≠ w_1` and there is an arc from `u_1` to `w_r = cyc (cPred a)`.  This is
Lemma 6 applied with `c' = a`: the fdist bound forces the obtained attachment
`l` to equal `a`.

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

namespace ProofGen.Conjecture199.BJCompLemma8CaseA

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 8, Case A conclusion:** an arc from `u_1` to the last
segment `L_r` yields `u_1 ≠ w_1` and an arc from `u_1` to `w_r`. -/
theorem lemma8_caseA_conclusion {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i a) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hy : OnOpen i a y0)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc y0)) :
    cyc (cSucc a) ≠ cyc (cPred b) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred a))) := by
  classical
  obtain ⟨hne, l, _hl_att, hle, ⟨Barc⟩⟩ :=
    lemma6 hmax hconn hdisj hnext hnexti hia hy B halpha
  have h0 : fdist (cSucc a) (cSucc a) = 0 := fdist_eq_zero_iff.mpr rfl
  have hfd0 : fdist (cSucc a) (cSucc l) = 0 := by omega
  have hsucc : cSucc a = cSucc l := fdist_eq_zero_iff.mp hfd0
  have hl_eq : l = a := (cSucc_injective hsucc).symm
  subst hl_eq
  exact ⟨hne, ⟨Barc.symm⟩⟩

end ProofGen.Conjecture199.BJCompLemma8CaseA
