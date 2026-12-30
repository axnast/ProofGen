import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomy
import ProofGen.Conjecture199.Conjecture199BJCompRev
import ProofGen.Conjecture199.Conjecture199BJCompAttach

/-!
# WOWII Conjecture 199 - dual final dichotomy at `u in U` (Module #60)

Computes `Ustar` and `Pstar` on the reversed cyclic orientation and derives the
`u`-version of the Bigalke-Jung final dichotomy from `comp_final_dichotomy`:

For `x in U` (non-exceptional), the reversed cycle exchanges `U` and `W` and
`p`/`q`; the resulting star sets consist of the segment predecessors `w_b` and
`q_b = w_b^-` adjacent to `x`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompFinalDichotomyDual

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_Ustar_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x u : V} :
    u ∈ Ustar G (revCyc cyc) H x ↔
      ∃ b : Fin L, AttIdx G cyc H b ∧ G.Adj x (cyc (cPred b)) ∧
        cyc (cPred b) = u := by
  classical
  rw [mem_Ustar]
  constructor
  · rintro ⟨a, ha, hadj, rfl⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_, ?_⟩
    · simpa [revCyc, revIdx_cSucc] using hadj
    · simp only [revCyc]
      rw [revIdx_cSucc]
  · rintro ⟨b, hb, hadj, rfl⟩
    refine ⟨revIdx b, ?_, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simpa [revCyc, revIdx_cSucc, revIdx_involutive] using hadj
    · simp only [revCyc]
      rw [revIdx_cSucc, revIdx_involutive]

lemma mem_Pstar_revCyc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x p : V} :
    p ∈ Pstar G (revCyc cyc) H x ↔
      ∃ b : Fin L, AttIdx G cyc H b ∧ G.Adj x (cyc (cPred b)) ∧
        cyc (cPred (cPred b)) = p := by
  classical
  rw [mem_Pstar]
  constructor
  · rintro ⟨a, ha, hadj, hp⟩
    have ha' : AttIdx G cyc H (revIdx a) := (attIdx_revIdx_iff a).mp ha
    refine ⟨revIdx a, ha', ?_, ?_⟩
    · simpa [revCyc, revIdx_cSucc] using hadj
    · simp only [revCyc] at hp
      rw [revIdx_cSucc, revIdx_cSucc] at hp
      exact hp
  · rintro ⟨b, hb, hadj, hp⟩
    refine ⟨revIdx b, ?_, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx b)).mpr (by simpa [revIdx_involutive] using hb)
    · simpa [revCyc, revIdx_cSucc, revIdx_involutive] using hadj
    · simp only [revCyc]
      rw [revIdx_cSucc, revIdx_cSucc, revIdx_involutive]
      exact hp

/-- **Dual component-level final dichotomy** at a vertex `x in U` (equivalently,
`x in W` of the reversed cycle). -/
theorem comp_final_dichotomy_rev {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {x h : V} (hhH : h ∈ H) (hxU : x ∈ USucc G cyc H)
    (hnoQ : ∀ q ∈ Pstar G (revCyc cyc) H x, ¬ G.Adj h q)
    (hx_notW : x ∉ WPred G cyc H)
    (hx_notQ : x ∉ Pstar G (revCyc cyc) H x)
    (hx_noQ : ∀ q ∈ Pstar G (revCyc cyc) H x, ¬ G.Adj x q) :
    (∃ q ∈ Pstar G (revCyc cyc) H x,
        ∃ w ∈ WPred G cyc H \ Ustar G (revCyc cyc) H x, G.Adj q w) ∨
      (∃ q1 ∈ Pstar G (revCyc cyc) H x,
        ∃ q2 ∈ Pstar G (revCyc cyc) H x, q1 ≠ q2 ∧ G.Adj q1 q2) := by
  classical
  let cycR : Fin L → V := revCyc cyc
  have hmaxR : IsLongestCycle G L cycR := isLongestCycle_revCyc hmax
  have halphaR : AlphaLe G ((AttSet G cycR H).card + 1) := by
    change AlphaLe G ((AttSet G (fun k => cyc (revIdx k)) H).card + 1)
    rw [card_AttSet_revIdx]
    exact halpha
  have hdisjR : ∀ x ∈ H, ∀ i : Fin L, x ≠ cycR i :=
    fun x hx i => hdisj x hx (revIdx i)
  have hwW : x ∈ WPred G cycR H := by
    rw [WPred_revCyc]
    exact hxU
  have hres := comp_final_dichotomy (cyc := cycR) hmaxR hconn hdisjR halphaR
    hhH hwW hnoQ (by rwa [USucc_revCyc]) (by simpa [cycR] using hx_notQ) hx_noQ
  rcases hres with ⟨p, hp, u, hu, hadj⟩ | hcase
  · left
    refine ⟨p, hp, u, ?_, hadj⟩
    rw [← USucc_revCyc]
    exact hu
  · right
    exact hcase

/-- If `x = u_a` is non-adjacent to the head vertex of the following segment,
then non-exceptionality of `x` implies `x` is non-adjacent to every vertex of
`Pstar G (revCyc cyc) H x` (the `q`-set). -/
lemma not_adj_Pstar_revCyc_of_not_isExcVertex {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    {a0 b0 : Fin L} (hb0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hprevAll : ∀ b : Fin L, AttIdx G cyc H b →
      ∃ a : Fin L, IsNextAtt G cyc H a b)
    (hnot : ¬ IsExcVertex G cyc H (cyc (cSucc a0)))
    (hx_not_wb0 : ¬ G.Adj (cyc (cSucc a0)) (cyc (cPred b0)))
    {p : V} (hp : p ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0))) :
    ¬ G.Adj (cyc (cSucc a0)) p := by
  intro hadj
  obtain ⟨b, hb, hxw, rfl⟩ := (mem_Pstar_revCyc).mp hp
  obtain ⟨a', hnext'⟩ := hprevAll b hb
  have hb_ne_b0 : b ≠ b0 := by
    intro hEq
    subst b
    exact hx_not_wb0 hxw
  have ha'_ne : a' ≠ a0 := by
    intro hEq
    subst a'
    exact hb_ne_b0 (IsNextAtt.unique hnext' hb0)
  obtain ⟨b1', hnexta0⟩ := hnextAll a0 (hb0.att_a)
  have hexcpath : IsExcPath G cyc H a' b a0 b1' :=
    ⟨hnext', hnexta0, ha'_ne, hxw.symm⟩
  exact hnot ⟨a', b, a0, b1', hexcpath, Or.inl ⟨rfl, hadj⟩⟩

/-- Non-exceptional `u`-version of the dual component final dichotomy. -/
theorem comp_final_dichotomy_rev_of_not_exc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a0 b0 : Fin L} (hb0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hprevAll : ∀ b : Fin L, AttIdx G cyc H b →
      ∃ a : Fin L, IsNextAtt G cyc H a b)
    {h : V} (hhH : h ∈ H)
    (hnoQ : ∀ q ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0)), ¬ G.Adj h q)
    (hx_notW : cyc (cSucc a0) ∉ WPred G cyc H)
    (hx_notQ : cyc (cSucc a0) ∉ Pstar G (revCyc cyc) H (cyc (cSucc a0)))
    (hx_not_wb0 : ¬ G.Adj (cyc (cSucc a0)) (cyc (cPred b0)))
    (hnotExc : ¬ IsExcVertex G cyc H (cyc (cSucc a0))) :
    (∃ q ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0)),
        ∃ w ∈ WPred G cyc H \ Ustar G (revCyc cyc) H (cyc (cSucc a0)),
          G.Adj q w) ∨
      (∃ q1 ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0)),
        ∃ q2 ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0)),
          q1 ≠ q2 ∧ G.Adj q1 q2) := by
  have hxU : cyc (cSucc a0) ∈ USucc G cyc H :=
    (mem_USucc).mpr ⟨a0, hb0.att_a, rfl⟩
  have hx_noQ : ∀ q ∈ Pstar G (revCyc cyc) H (cyc (cSucc a0)),
      ¬ G.Adj (cyc (cSucc a0)) q :=
    fun q hq => not_adj_Pstar_revCyc_of_not_isExcVertex hb0 hnextAll
      hprevAll hnotExc hx_not_wb0 hq
  exact comp_final_dichotomy_rev hmax hconn hdisj halpha hhH hxU hnoQ
    hx_notW hx_notQ hx_noQ

end ProofGen.Conjecture199.BJCompFinalDichotomyDual
