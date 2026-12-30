import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 - consecutive attachment existence (Module #58)

Utility lemmas: when an off-cycle component has at least two attachment indices,
every attachment has a unique next attachment in the cyclic order and a unique
previous attachment.  The backward statement is obtained by reversing the cycle
via `revIdx`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompAttach

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_next_isNextAtt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a : Fin L}
    (ha : a ∈ AttSet G cyc H)
    (hcard : 2 ≤ (AttSet G cyc H).card) :
    ∃ b : Fin L, IsNextAtt G cyc H a b := by
  classical
  have hne : ((AttSet G cyc H).erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := hne
  have hca : c ≠ a := (Finset.mem_erase.mp hc).1
  have hcatt : AttIdx G cyc H c :=
    mem_AttSet.mp (Finset.mem_erase.mp hc).2
  exact exists_isNextAtt (mem_AttSet.mp ha) ⟨c, hcatt, hca⟩

lemma exists_prev_isNextAtt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {b : Fin L}
    (hb : b ∈ AttSet G cyc H)
    (hcard : 2 ≤ (AttSet G cyc H).card) :
    ∃ a : Fin L, IsNextAtt G cyc H a b := by
  classical
  let cycR : Fin L → V := fun k => cyc (revIdx k)
  have hbR : revIdx b ∈ AttSet G cycR H := by
    rw [mem_AttSet, attIdx_revIdx_iff]
    simpa [revIdx_involutive] using mem_AttSet.mp hb
  have hcardR : 2 ≤ (AttSet G cycR H).card := by
    rw [card_AttSet_revIdx]
    exact hcard
  obtain ⟨d, hd⟩ := exists_next_isNextAtt (cyc := cycR) hbR hcardR
  have hrev := isNextAtt_revIdx (cyc := cycR) hd
  have hfun : (fun k => cycR (revIdx k)) = cyc := by
    funext k
    simp only [cycR]
    rw [revIdx_involutive]
  rw [hfun] at hrev
  refine ⟨revIdx d, ?_⟩
  simpa [revIdx_involutive] using hrev

end ProofGen.Conjecture199.BJCompAttach
