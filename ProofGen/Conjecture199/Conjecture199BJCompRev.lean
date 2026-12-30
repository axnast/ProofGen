import ProofGen.Conjecture199.Conjecture199BJCompExc
import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 - cycle reversal dictionary (Module #59)

Reversing the cyclic orientation (`revCyc cyc k = cyc (revIdx k)`) preserves
longest cycles and exchanges the `U`/`W` and `p`/`q` sets:

* `USucc G (revCyc cyc) H = WPred G cyc H`,
* `WPred G (revCyc cyc) H = USucc G cyc H`,
* `PSucc G (revCyc cyc) H = QPred G cyc H`,
* `QPred G (revCyc cyc) H = PSucc G cyc H`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompRev

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma6

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reversed cyclic orientation. -/
noncomputable def revCyc {L : ℕ} (cyc : Fin L → V) : Fin L → V :=
  fun k => cyc (revIdx k)

lemma revCyc_apply {L : ℕ} (cyc : Fin L → V) (k : Fin L) :
    revCyc cyc k = cyc (revIdx k) := rfl

lemma revCyc_revCyc {L : ℕ} (cyc : Fin L → V) : revCyc (revCyc cyc) = cyc := by
  funext k
  simp only [revCyc]
  rw [revIdx_involutive]

lemma revIdx_cPred_apply {L : ℕ} (k : Fin L) :
    revIdx (cPred k) = cSucc (revIdx k) := by
  apply revIdx_injective
  rw [revIdx_involutive, revIdx_cSucc, revIdx_involutive]

lemma isLongestCycle_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) :
    IsLongestCycle G L (revCyc cyc) := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  refine ⟨⟨hL, hinj.comp revIdx_injective, fun k => ?_⟩, hmax.2⟩
  simp only [revCyc]
  rw [revIdx_cSucc]
  have h := hadj (cPred (revIdx k))
  simpa [cSucc_cPred] using h.symm

lemma USucc_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} :
    USucc G (revCyc cyc) H = WPred G cyc H := by
  classical
  ext v
  rw [mem_USucc, mem_WPred]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_⟩
    simp only [revCyc] at hEq
    rw [revIdx_cSucc] at hEq
    exact hEq
  · rintro ⟨b, hb, hEq⟩
    refine ⟨revIdx b, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simp only [revCyc]
      rw [revIdx_cSucc, revIdx_involutive]
      exact hEq

lemma WPred_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} :
    WPred G (revCyc cyc) H = USucc G cyc H := by
  classical
  ext v
  rw [mem_WPred, mem_USucc]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_⟩
    simp only [revCyc] at hEq
    rw [revIdx_cPred_apply] at hEq
    simpa using hEq
  · rintro ⟨b, hb, hEq⟩
    refine ⟨revIdx b, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simp only [revCyc]
      rw [revIdx_cPred_apply, revIdx_involutive]
      exact hEq

lemma PSucc_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} :
    PSucc G (revCyc cyc) H = QPred G cyc H := by
  classical
  ext v
  rw [mem_PSucc, mem_QPred]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_⟩
    simp only [revCyc] at hEq
    rw [revIdx_cSucc, revIdx_cSucc] at hEq
    exact hEq
  · rintro ⟨b, hb, hEq⟩
    refine ⟨revIdx b, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simp only [revCyc]
      rw [revIdx_cSucc, revIdx_cSucc, revIdx_involutive]
      exact hEq

lemma QPred_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} :
    QPred G (revCyc cyc) H = PSucc G cyc H := by
  classical
  ext v
  rw [mem_QPred, mem_PSucc]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_⟩
    simp only [revCyc] at hEq
    rw [revIdx_cPred_apply, revIdx_cPred_apply] at hEq
    exact hEq
  · rintro ⟨b, hb, hEq⟩
    refine ⟨revIdx b, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simp only [revCyc]
      rw [revIdx_cPred_apply, revIdx_cPred_apply, revIdx_involutive]
      exact hEq

end ProofGen.Conjecture199.BJCompRev
