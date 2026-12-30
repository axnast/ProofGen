import ProofGen.Conjecture199.Conjecture199BJCompSatz3Bridge

/-!
# WOWII Conjecture 199 — Short-Segment Structure (`|L_i| ≤ 2`) (Module #94)

Characterizes the short-segment branch (`fdist a b ≤ 3`) of
`BJCompSatz3Bridge.satz3_global_three_way` (Module #93), corresponding to the
`|L_i| = 1` and `|L_i| = 2` cases of Bigalke–Jung (1979) Lemmas 4, 11, 12, and 13:

1. `fdist_eq_two_or_three_of_le_three`: consecutive attachments always have
   `fdist a b ≥ 2`, so `fdist a b ≤ 3` splits cleanly into `fdist a b = 2` (`|L_1| = 1`)
   or `fdist a b = 3` (`|L_1| = 2`).
2. `len1_eq_and_isolated`: when `fdist a b = 2`, we have `cSucc a = cPred b` (`u_1 = w_1`),
   and `u_1` is non-adjacent to every `h ∈ H`, every `u ∈ U \ {u_1}`, and every `w ∈ W \ {u_1}`.
3. `len2_adj_and_isolated`: when `fdist a b = 3`, we have `cSucc (cSucc a) = cPred b` and
   `G.Adj (cyc (cSucc a)) (cyc (cPred b))`; `u_1` is non-adjacent to `H` and `U \ {u_1}`;
   `w_1` is non-adjacent to `H` and `W \ {w_1}`.
4. `len1_or_len2_of_short`: packages the split for downstream Lemma 11/12/13 assembly.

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

namespace ProofGen.Conjecture199.BJCompShortSeg

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every consecutive attachment pair with `fdist a b ≤ 3` has `fdist a b = 2`
(`|L_1| = 1`) or `fdist a b = 3` (`|L_1| = 2`). -/
lemma fdist_eq_two_or_three_of_le_three {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) (hle : fdist a b ≤ 3) :
    fdist a b = 2 ∨ fdist a b = 3 := by
  have hge : 2 ≤ fdist a b := IsNextAtt.fdist_ge_two hmax hconn hdisj hnext
  omega

/-- For a length-1 segment (`fdist a b = 2`), `cSucc a = cPred b` (`u_1 = w_1`)
and this vertex is non-adjacent to `H`, to `U \ {u_1}`, and to `W \ {w_1}`. -/
theorem len1_eq_and_isolated {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) (h2 : fdist a b = 2) :
    cSucc a = cPred b ∧
    (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
    (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
    (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cSucc a)) w) := by
  have hL : 3 ≤ L := hmax.1.1
  have hEq : cSucc a = cPred b := by
    apply pos_injective a
    have h1 : fdist a (cSucc a) = 1 := pos_cSucc_self hL a
    have h2' : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    show fdist a (cSucc a) = fdist a (cPred b)
    omega
  have hu_mem : cyc (cSucc a) ∈ USucc G cyc H := mem_USucc.mpr ⟨a, hnext.att_a, rfl⟩
  have hw_mem : cyc (cPred b) ∈ WPred G cyc H := mem_WPred.mpr ⟨b, hnext.att_b, rfl⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  refine ⟨hEq, ?_, ?_, ?_⟩
  · intro h hh hadj
    exact false_of_att_consec hmax hconn hdisj hnext.att_a ⟨h, hh, hadj⟩
  · intro u hu hune hadj
    exact hU_indep (Finset.mem_coe.mpr hu_mem) (Finset.mem_coe.mpr hu) hune.symm hadj
  · intro w hw hwne hadj
    rw [hEq] at hadj
    exact hW_indep (Finset.mem_coe.mpr hw_mem) (Finset.mem_coe.mpr hw) hwne.symm hadj

/-- For a length-2 segment (`fdist a b = 3`), `cSucc (cSucc a) = cPred b`,
`u_1` and `w_1` are adjacent along the cycle, `u_1` avoids `H` and `U \ {u_1}`,
and `w_1` avoids `H` and `W \ {w_1}`. -/
theorem len2_adj_and_isolated {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) (h3 : fdist a b = 3) :
    cSucc (cSucc a) = cPred b ∧
    G.Adj (cyc (cSucc a)) (cyc (cPred b)) ∧
    (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
    (∀ h ∈ H, ¬ G.Adj (cyc (cPred b)) h) ∧
    (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
    (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cPred b)) w) := by
  have hL : 3 ≤ L := hmax.1.1
  have hEq : cSucc (cSucc a) = cPred b := by
    apply pos_injective a
    have h1 : fdist a (cSucc a) = 1 := pos_cSucc_self hL a
    have hne : cSucc (cSucc a) ≠ a := by
      intro h0
      have hpred : cSucc a = cPred a := by
        have := congrArg cPred h0
        simpa [cPred_cSucc] using this
      have hp : fdist a (cPred a) = L - 1 :=
        pos_eq_pred_of_cSucc_eq_base hL (cSucc_cPred a)
      rw [← hpred, h1] at hp
      omega
    have h2 : fdist a (cSucc (cSucc a)) = fdist a (cSucc a) + 1 := by
      simpa [pos] using pos_cSucc_of_ne (base := a) (a := cSucc a) hne
    have hpb : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    show fdist a (cSucc (cSucc a)) = fdist a (cPred b)
    omega
  have hadj : G.Adj (cyc (cSucc a)) (cyc (cPred b)) := by
    rw [← hEq]
    exact hmax.1.2.2 (cSucc a)
  have hu_mem : cyc (cSucc a) ∈ USucc G cyc H := mem_USucc.mpr ⟨a, hnext.att_a, rfl⟩
  have hw_mem : cyc (cPred b) ∈ WPred G cyc H := mem_WPred.mpr ⟨b, hnext.att_b, rfl⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  refine ⟨hEq, hadj, ?_, ?_, ?_, ?_⟩
  · intro h hh hxh
    exact false_of_att_consec hmax hconn hdisj hnext.att_a ⟨h, hh, hxh⟩
  · intro h hh hxh
    exact false_of_att_consec hmax hconn hdisj ⟨h, hh, hxh⟩
      (by rw [cSucc_cPred]; exact hnext.att_b)
  · intro u hu hune hxu
    exact hU_indep (Finset.mem_coe.mpr hu_mem) (Finset.mem_coe.mpr hu) hune.symm hxu
  · intro w hw hwne hxw
    exact hW_indep (Finset.mem_coe.mpr hw_mem) (Finset.mem_coe.mpr hw) hwne.symm hxw

/-- Clean dichotomy for any short segment (`fdist a b ≤ 3`). -/
theorem len1_or_len2_of_short {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) (hle : fdist a b ≤ 3) :
    (fdist a b = 2 ∧ cSucc a = cPred b ∧
      (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
      (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
      (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cSucc a)) w)) ∨
    (fdist a b = 3 ∧ cSucc (cSucc a) = cPred b ∧
      G.Adj (cyc (cSucc a)) (cyc (cPred b)) ∧
      (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
      (∀ h ∈ H, ¬ G.Adj (cyc (cPred b)) h) ∧
      (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
      (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cPred b)) w)) := by
  rcases fdist_eq_two_or_three_of_le_three hmax hconn hdisj hnext hle with h2 | h3
  · exact Or.inl ⟨h2, len1_eq_and_isolated hmax hconn hdisj hnext h2⟩
  · exact Or.inr ⟨h3, len2_adj_and_isolated hmax hconn hdisj hnext h3⟩

end ProofGen.Conjecture199.BJCompShortSeg
