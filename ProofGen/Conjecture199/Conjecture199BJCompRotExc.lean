import ProofGen.Conjecture199.Conjecture199BJCompRotate
import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomy

/-!
# WOWII Conjecture 199 - rotation transport for exceptional paths and dichotomy (Module #68)

Cyclic rotation of the longest cycle preserves exceptional paths, exceptional
vertices, and the sets `Astar`, `Ustar`, `Pstar`.  Consequently the component
final dichotomy can be transported along rotations, allowing Lemmas 8, 9, 12,
13 and the final Satz 3 argument to be applied at an arbitrary segment.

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

namespace ProofGen.Conjecture199.BJCompRotExc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompRotate
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Exceptional paths and vertices -/

lemma isExcPath_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s a b i j : Fin L) :
    IsExcPath G (rotCyc cyc s) H a b i j ↔
      IsExcPath G cyc H (a + s) (b + s) (i + s) (j + s) := by
  unfold IsExcPath
  rw [isNextAtt_rotCyc_iff s a b, isNextAtt_rotCyc_iff s i j]
  constructor
  · rintro ⟨h1, h2, hne, hadj⟩
    refine ⟨h1, h2, fun h => hne (add_right_cancel h), ?_⟩
    simpa only [rotCyc, ← cSucc_add, ← cPred_add] using hadj
  · rintro ⟨h1, h2, hne, hadj⟩
    refine ⟨h1, h2, fun h => hne (by rw [h]), ?_⟩
    simpa only [rotCyc, ← cSucc_add, ← cPred_add] using hadj

lemma isExcVertex_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (x : V) :
    IsExcVertex G (rotCyc cyc s) H x ↔ IsExcVertex G cyc H x := by
  constructor
  · rintro ⟨a, b, i, j, hex, hcase⟩
    refine ⟨a + s, b + s, i + s, j + s,
      (isExcPath_rotCyc_iff s a b i j).mp hex, ?_⟩
    simpa only [rotCyc, ← cSucc_add, ← cPred_add, ← cPred_add] using hcase
  · rintro ⟨a, b, i, j, hex, hcase⟩
    haveI : NeZero L := ⟨by rintro rfl; exact Fin.elim0 a⟩
    refine ⟨a - s, b - s, i - s, j - s, ?_, ?_⟩
    · rw [isExcPath_rotCyc_iff s]
      simpa only [sub_add_cancel] using hex
    · simpa only [rotCyc, ← cSucc_add, ← cPred_add, ← cPred_add,
        sub_add_cancel] using hcase

lemma not_isExcVertex_rotCyc_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (x : V) :
    ¬ IsExcVertex G (rotCyc cyc s) H x ↔ ¬ IsExcVertex G cyc H x := by
  rw [isExcVertex_rotCyc_iff]

/-! ## `Ustar` and `Pstar` are rotation invariant -/

lemma mem_Ustar_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (w u : V) :
    u ∈ Ustar G (rotCyc cyc s) H w ↔ u ∈ Ustar G cyc H w := by
  rw [mem_Ustar, mem_Ustar]
  constructor
  · rintro ⟨a, ha, hadj, hEq⟩
    refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_, ?_⟩
    · simpa only [rotCyc, cSucc_add] using hadj
    · simpa only [rotCyc, cSucc_add] using hEq
  · rintro ⟨a, ha, hadj, hEq⟩
    haveI : NeZero L := ⟨by rintro rfl; exact Fin.elim0 a⟩
    refine ⟨a - s, ?_, ?_, ?_⟩
    · rw [attIdx_rotCyc_iff]
      simpa only [sub_add_cancel] using ha
    · simpa only [rotCyc, ← cSucc_add, sub_add_cancel] using hadj
    · simpa only [rotCyc, ← cSucc_add, sub_add_cancel] using hEq

lemma Ustar_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) (w : V) :
    Ustar G (rotCyc cyc s) H w = Ustar G cyc H w := by
  ext u
  exact mem_Ustar_rotCyc s w u

lemma mem_Pstar_rotCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L) (w p : V) :
    p ∈ Pstar G (rotCyc cyc s) H w ↔ p ∈ Pstar G cyc H w := by
  rw [mem_Pstar, mem_Pstar]
  constructor
  · rintro ⟨a, ha, hadj, hEq⟩
    refine ⟨a + s, (attIdx_rotCyc_iff s a).mp ha, ?_, ?_⟩
    · simpa only [rotCyc, cSucc_add] using hadj
    · simpa only [rotCyc, cSucc_add] using hEq
  · rintro ⟨a, ha, hadj, hEq⟩
    haveI : NeZero L := ⟨by rintro rfl; exact Fin.elim0 a⟩
    refine ⟨a - s, ?_, ?_, ?_⟩
    · rw [attIdx_rotCyc_iff]
      simpa only [sub_add_cancel] using ha
    · simpa only [rotCyc, ← cSucc_add, ← cSucc_add, sub_add_cancel] using hadj
    · simpa only [rotCyc, ← cSucc_add, ← cSucc_add, sub_add_cancel] using hEq

lemma Pstar_rotCyc {G : SimpleGraph V} {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (s : Fin L) (w : V) :
    Pstar G (rotCyc cyc s) H w = Pstar G cyc H w := by
  ext p
  exact mem_Pstar_rotCyc s w p

/-! ## Final dichotomy under rotation -/

theorem comp_final_dichotomy_rot {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (s : Fin L)
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {w h : V} (hhH : h ∈ H) (hwW : w ∈ WPred G cyc H)
    (hnoP : ∀ p ∈ Pstar G cyc H w, ¬ G.Adj h p)
    (hw_notU : w ∉ USucc G cyc H)
    (hw_notP : w ∉ Pstar G cyc H w)
    (hw_noP : ∀ p ∈ Pstar G cyc H w, ¬ G.Adj w p) :
    (∃ p ∈ Pstar G cyc H w,
        ∃ u ∈ USucc G cyc H \ Ustar G cyc H w, G.Adj p u) ∨
      (∃ p1 ∈ Pstar G cyc H w, ∃ p2 ∈ Pstar G cyc H w,
        p1 ≠ p2 ∧ G.Adj p1 p2) := by
  classical
  have hmaxR : IsLongestCycle G L (rotCyc cyc s) := isLongestCycle_rotCyc hmax s
  have halphaR : AlphaLe G ((AttSet G (rotCyc cyc s) H).card + 1) := by
    rw [card_AttSet_rotCyc cyc H s]
    exact halpha
  have hwWR : w ∈ WPred G (rotCyc cyc s) H := (mem_WPred_rotCyc s w).mpr hwW
  have hnoPR : ∀ p ∈ Pstar G (rotCyc cyc s) H w, ¬ G.Adj h p := by
    intro p hp
    exact hnoP p ((mem_Pstar_rotCyc s w p).mp hp)
  have hw_notUR : w ∉ USucc G (rotCyc cyc s) H := by
    rw [mem_USucc_rotCyc s w]
    exact hw_notU
  have hw_notPR : w ∉ Pstar G (rotCyc cyc s) H w := by
    rw [mem_Pstar_rotCyc s w w]
    exact hw_notP
  have hw_noPR : ∀ p ∈ Pstar G (rotCyc cyc s) H w, ¬ G.Adj w p := by
    intro p hp
    exact hw_noP p ((mem_Pstar_rotCyc s w p).mp hp)
  have hdisjR : ∀ x ∈ H, ∀ i : Fin L, x ≠ rotCyc cyc s i := by
    intro x hx i
    simpa only [rotCyc] using hdisj x hx (i + s)
  have h := comp_final_dichotomy hmaxR hconn hdisjR halphaR hhH hwWR
    hnoPR hw_notUR hw_notPR hw_noPR
  rcases h with ⟨p, hpP, u, hu, hadj⟩ | ⟨p1, hp1, p2, hp2, hne, hadj⟩
  · left
    have hpP' : p ∈ Pstar G cyc H w := (mem_Pstar_rotCyc s w p).mp hpP
    obtain ⟨huUSR, huNotR⟩ := Finset.mem_sdiff.mp hu
    have huUS : u ∈ USucc G cyc H := (mem_USucc_rotCyc s u).mp huUSR
    have huNot : u ∉ Ustar G cyc H w := by
      intro hmem
      exact huNotR ((mem_Ustar_rotCyc s w u).mpr hmem)
    exact ⟨p, hpP', u, Finset.mem_sdiff.mpr ⟨huUS, huNot⟩, hadj⟩
  · right
    have hp1' : p1 ∈ Pstar G cyc H w := (mem_Pstar_rotCyc s w p1).mp hp1
    have hp2' : p2 ∈ Pstar G cyc H w := (mem_Pstar_rotCyc s w p2).mp hp2
    exact ⟨p1, hp1', p2, hp2', hne, hadj⟩

theorem comp_final_dichotomy_rot_of_not_exc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} (s : Fin L)
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    {h : V} (hhH : h ∈ H)
    (hnoP : ∀ p ∈ Pstar G cyc H (cyc (cPred b0)), ¬ G.Adj h p)
    (hw_notU : cyc (cPred b0) ∉ USucc G cyc H)
    (hw_notP : cyc (cPred b0) ∉ Pstar G cyc H (cyc (cPred b0)))
    (hw_notUa0 : ¬ G.Adj (cyc (cPred b0)) (cyc (cSucc a0)))
    (hnotExc : ¬ IsExcVertex G cyc H (cyc (cPred b0))) :
    (∃ p ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ u ∈ USucc G cyc H \ Ustar G cyc H (cyc (cPred b0)), G.Adj p u) ∨
      (∃ p1 ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ p2 ∈ Pstar G cyc H (cyc (cPred b0)),
          p1 ≠ p2 ∧ G.Adj p1 p2) :=
  comp_final_dichotomy_rot s hmax hconn hdisj halpha hhH
    (by rw [mem_WPred]; exact ⟨b0, hnext0.att_b, rfl⟩)
    hnoP hw_notU hw_notP
    (fun p hp => not_adj_Pstar_of_not_isExcVertex hnext0 hnextAll hnotExc
      hw_notUa0 hp)

end ProofGen.Conjecture199.BJCompRotExc
