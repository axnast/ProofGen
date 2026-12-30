import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomy

/-!
# WOWII Conjecture 199 - consequences of long consecutive segments (Module #62)

In the final Satz 3 argument all segments satisfy `n(L_i) ≥ 3`, i.e. the cyclic
distance between consecutive attachments is at least `4`.  This module derives
the structural consequences needed to feed the component final dichotomy:

* `cSucc (cSucc a)` and `cSucc (cSucc (cSucc a))` are not attachment indices
  when `a` is followed by an attachment at distance at least `4`;
* hence no vertex of `H` is adjacent to any vertex of `P^*`;
* for a consecutive pair `a0, b0` with `fdist a0 b0 ≥ 4`, the vertex
  `w = cyc (cPred b0)` lies neither in `USucc` nor in `Pstar`.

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

namespace ProofGen.Conjecture199.BJCompSegLen

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma next_iter_two {L : ℕ} (a : Fin L) :
    (next^[2]) a = cSucc (cSucc a) := by
  simp [Function.iterate_succ_apply]
  rfl

lemma next_iter_three {L : ℕ} (a : Fin L) :
    (next^[3]) a = cSucc (cSucc (cSucc a)) := by
  simp [Function.iterate_succ_apply]
  rfl

lemma fdist_two_succ {L : ℕ} (hL : 2 < L) (a : Fin L) :
    fdist a (cSucc (cSucc a)) = 2 := by
  have hnext : (next^[2]) a = cSucc (cSucc a) := next_iter_two a
  have h1 : (next^[fdist a (cSucc (cSucc a))]) a = (next^[2]) a := by
    rw [next_iter_fdist, hnext]
  exact (next_iter_eq_iff (fdist_lt _ _) hL).mp h1

lemma fdist_three_succ {L : ℕ} (hL : 3 < L) (a : Fin L) :
    fdist a (cSucc (cSucc (cSucc a))) = 3 := by
  have hnext : (next^[3]) a = cSucc (cSucc (cSucc a)) := next_iter_three a
  have h1 : (next^[fdist a (cSucc (cSucc (cSucc a)))]) a = (next^[3]) a := by
    rw [next_iter_fdist, hnext]
  exact (next_iter_eq_iff (fdist_lt _ _) hL).mp h1

/-- If the next attachment after `a` is at distance at least `4`, then
`cSucc (cSucc a)` is not another attachment. -/
lemma not_att_two_succ_of_seg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (hnext : IsNextAtt G cyc H a b) (h4 : 4 ≤ fdist a b) :
    ¬ AttIdx G cyc H (cSucc (cSucc a)) := by
  have hL : 2 < L := by
    have := fdist_lt a b
    omega
  have hfd := fdist_two_succ hL a
  exact hnext.not_att_of_pos (by omega) (by omega)

/-- If the next attachment after `a` is at distance at least `4`, then
`cSucc (cSucc (cSucc a))` is not another attachment. -/
lemma not_att_three_succ_of_seg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b : Fin L}
    (hnext : IsNextAtt G cyc H a b) (h4 : 4 ≤ fdist a b) :
    ¬ AttIdx G cyc H (cSucc (cSucc (cSucc a))) := by
  have hL : 3 < L := by
    have := fdist_lt a b
    omega
  have hfd := fdist_three_succ hL a
  exact hnext.not_att_of_pos (by omega) (by omega)

variable {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}

/-- Under the segment-length hypothesis, no vertex of `H` is adjacent to any
vertex of `P^*`. -/
theorem H_no_adj_Pstar_of_seg_len
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hseg : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b)
    {h w : V} (hhH : h ∈ H) :
    ∀ p ∈ Pstar G cyc H w, ¬ G.Adj h p := by
  intro p hp hadj
  obtain ⟨a, ha, _, rfl⟩ := (mem_Pstar).mp hp
  obtain ⟨b, hnextb⟩ := hnextAll a ha
  have hatt : AttIdx G cyc H (cSucc (cSucc a)) :=
    ⟨h, hhH, hadj.symm⟩
  exact not_att_two_succ_of_seg hnextb (hseg a b hnextb) hatt

/-- Under the segment-length hypothesis, `w = cyc (cPred b0)` is not in
`USucc` when `b0` is the next attachment after `a0`. -/
lemma not_mem_USucc_cPred_of_seg
    (hcyc : Function.Injective cyc)
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hseg : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b) :
    cyc (cPred b0) ∉ USucc G cyc H := by
  intro hwU
  rw [mem_USucc] at hwU
  obtain ⟨a, ha, hEq⟩ := hwU
  have hsucc : cSucc (cSucc a) = b0 := by
    rw [show cSucc a = cPred b0 from hcyc hEq, cSucc_cPred]
  have hb_att : AttIdx G cyc H (cSucc (cSucc a)) := by
    rw [hsucc]
    exact hnext0.att_b
  obtain ⟨b, hnextb⟩ := hnextAll a ha
  exact not_att_two_succ_of_seg hnextb (hseg a b hnextb) hb_att

/-- Under the segment-length hypothesis, `w = cyc (cPred b0)` is not in
`Pstar G cyc H w` when `b0` is the next attachment after `a0`. -/
lemma not_mem_Pstar_cPred_of_seg
    (hcyc : Function.Injective cyc)
    {a0 b0 : Fin L} (_hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hseg : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b) :
    cyc (cPred b0) ∉ Pstar G cyc H (cyc (cPred b0)) := by
  intro hwP
  rw [mem_Pstar] at hwP
  obtain ⟨a, ha, _, hEq⟩ := hwP
  have hthree : cSucc (cSucc (cSucc a)) = b0 := by
    have hcp : cSucc (cSucc a) = cPred b0 := hcyc hEq
    have := congrArg cSucc hcp
    simpa [cSucc_cPred] using this
  have hb_att : AttIdx G cyc H (cSucc (cSucc (cSucc a))) := by
    rw [hthree]
    exact _hnext0.att_b
  obtain ⟨b, hnextb⟩ := hnextAll a ha
  exact not_att_three_succ_of_seg hnextb (hseg a b hnextb) hb_att

/-- Packaged final dichotomy under the long-segment hypothesis: the only extra
geometric input is that the endpoints `w = cyc (cPred b0)` and
`u = cyc (cSucc a0)` of the initial segment are non-adjacent (the edge form of
the second clause of Lemma 9). -/
theorem comp_final_dichotomy_of_seg_len
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hseg : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b)
    {h : V} (hhH : h ∈ H)
    (hnotExc : ¬ IsExcVertex G cyc H (cyc (cPred b0)))
    (hnoUW : ¬ G.Adj (cyc (cPred b0)) (cyc (cSucc a0))) :
    (∃ p ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ u ∈ USucc G cyc H \ Ustar G cyc H (cyc (cPred b0)),
          G.Adj p u) ∨
      (∃ p1 ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ p2 ∈ Pstar G cyc H (cyc (cPred b0)),
          p1 ≠ p2 ∧ G.Adj p1 p2) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  exact comp_final_dichotomy_of_not_exc hmax hconn hdisj halpha hnext0 hnextAll
    hhH (H_no_adj_Pstar_of_seg_len hnextAll hseg hhH)
    (not_mem_USucc_cPred_of_seg hcyc hnext0 hnextAll hseg)
    (not_mem_Pstar_cPred_of_seg hcyc hnext0 hnextAll hseg)
    hnoUW hnotExc

end ProofGen.Conjecture199.BJCompSegLen
