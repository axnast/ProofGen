import ProofGen.Conjecture199.Conjecture199BJCompRotate
import ProofGen.Conjecture199.Conjecture199BJCompRev
import ProofGen.Conjecture199.Conjecture199BJArc

/-!
# WOWII Conjecture 199 - invariance of arcs under reversal and rotation (Module #65)

Reversing (`revCyc`) or rotating (`rotCyc`) the cyclic index set does not move
the set of cycle vertices, so `Cmem` is unchanged, and any arc with respect to
one orientation is an arc with respect to the other.  This lets statements
proved for `u_1, w_1` be transported to arbitrary segments (rotation) and to
the dual assertions with `w_1`/`u_1` exchanged (reversal).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompArcSym

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompRotate
open ProofGen.Conjecture199.BJCompSegments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Reversal -/

lemma Cmem_revCyc_iff {L : ℕ} (cyc : Fin L → V) (z : V) :
    Cmem (revCyc cyc) z ↔ Cmem cyc z := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨revIdx i, by simpa [revCyc] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨revIdx i, by simpa [revCyc, revIdx_involutive] using hi⟩

def arcRev {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (a : Arc G cyc H x y) : Arc G (revCyc cyc) H x y where
  p := a.p
  isPath := a.isPath
  interior := fun z hz hzx hzy =>
    let h := a.interior z hz hzx hzy
    ⟨fun hC => h.1 ((Cmem_revCyc_iff cyc z).mp hC), h.2⟩

def arcUnrev {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (a : Arc G (revCyc cyc) H x y) : Arc G cyc H x y where
  p := a.p
  isPath := a.isPath
  interior := fun z hz hzx hzy =>
    let h := a.interior z hz hzx hzy
    ⟨fun hC => h.1 ((Cmem_revCyc_iff cyc z).mpr hC), h.2⟩

lemma arc_revCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} :
    Nonempty (Arc G cyc H x y) ↔ Nonempty (Arc G (revCyc cyc) H x y) :=
  ⟨fun ⟨a⟩ => ⟨arcRev a⟩, fun ⟨a⟩ => ⟨arcUnrev a⟩⟩

/-! ## Rotation -/

lemma Cmem_rotCyc_iff {L : ℕ} (cyc : Fin L → V) (s : Fin L) (z : V) :
    Cmem (rotCyc cyc s) z ↔ Cmem cyc z := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + s, by simpa [rotCyc] using hi⟩
  · rintro ⟨i, hi⟩
    by_cases hL : L = 0
    · subst L
      exact Fin.elim0 i
    · haveI : NeZero L := ⟨hL⟩
      refine ⟨i - s, ?_⟩
      simp only [rotCyc]
      rw [sub_add_cancel]
      exact hi

def arcRot {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (s : Fin L) (a : Arc G cyc H x y) :
    Arc G (rotCyc cyc s) H x y where
  p := a.p
  isPath := a.isPath
  interior := fun z hz hzx hzy =>
    let h := a.interior z hz hzx hzy
    ⟨fun hC => h.1 ((Cmem_rotCyc_iff cyc s z).mp hC), h.2⟩

def arcUnrot {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (s : Fin L) (a : Arc G (rotCyc cyc s) H x y) :
    Arc G cyc H x y where
  p := a.p
  isPath := a.isPath
  interior := fun z hz hzx hzy =>
    let h := a.interior z hz hzx hzy
    ⟨fun hC => h.1 ((Cmem_rotCyc_iff cyc s z).mpr hC), h.2⟩

lemma arc_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x y : V} (s : Fin L) :
    Nonempty (Arc G cyc H x y) ↔ Nonempty (Arc G (rotCyc cyc s) H x y) :=
  ⟨fun ⟨a⟩ => ⟨arcRot s a⟩, fun ⟨a⟩ => ⟨arcUnrot s a⟩⟩

end ProofGen.Conjecture199.BJCompArcSym
