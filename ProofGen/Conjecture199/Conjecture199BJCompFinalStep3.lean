import ProofGen.Conjecture199.Conjecture199BJCompFinalStep2

/-!
# WOWII Conjecture 199 — Bigalke–Jung Final Argument Step 3 (Fully Discharged) (Module #91)

Discharges the **final** side condition (`∀ p ∈ P*, ¬ G.Adj x p` / `∀ q ∈ Q*, ¬ G.Adj x q`)
in `BJCompFinalStep2.final_step_symmetric_of_fdist_ge_four` (Module #90) using:
- `BJCompFinalDichotomy.not_adj_Pstar_of_not_isExcVertex`,
- `BJCompFinalDichotomyDual.not_adj_Pstar_revCyc_of_not_isExcVertex`.

Conclusion: under `AlphaLe G (|AttSet| + 1)`, `|AttSet| ≠ 1`, `h ∈ H`, and `fdist ≥ 4`
for every consecutive attachment pair (`|Lᵢ| ≥ 3`), **either** some segment `L_i` has the
Lemma 4 chord `u_i ~ w_i`, **or** there is a non-exceptional vertex `x ∈ U ∪ W` for which
the **entire `(µ)/(φ)` dichotomy holds unconditionally** (zero remaining side-conditions)!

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

namespace ProofGen.Conjecture199.BJCompFinalStep3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalDichotomyDual
open ProofGen.Conjecture199.BJCompFinalStep1
open ProofGen.Conjecture199.BJCompFinalStep2
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every attachment vertex has a unique predecessor attachment when `|AttSet| ≥ 2`. -/
lemma exists_prev_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (i : Fin L) (hi : AttIdx G cyc H i) :
    ∃ j : Fin L, IsNextAtt G cyc H j i := by
  classical
  have hS : (Finset.univ.filter (fun j : Fin L => AttIdx G cyc H j ∧ j ≠ i)).Nonempty := by
    have : ∃ j : Fin L, AttIdx G cyc H j ∧ j ≠ i := by
      by_contra hno
      push_neg at hno
      have hsub : AttSet G cyc H ⊆ {i} := by
        intro z hz
        simp only [Finset.mem_singleton]
        by_contra hne
        exact hne (hno z (mem_AttSet.mp hz))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      have hpos := Finset.card_pos.mpr hAtt
      omega
    obtain ⟨j, hj1, hj2⟩ := this
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ (fun j => fdist j i) hS
  have hj0' := Finset.mem_filter.mp hj0
  refine ⟨j0, hj0'.2.1, hi, hj0'.2.2, ?_⟩
  intro k hk hkj
  by_contra hlt
  push_neg at hlt
  have hki : k ≠ i := by
    intro hE; subst hE; omega
  have hfd_sum : fdist k i = fdist j0 i - fdist j0 k := by
    simpa [pos] using fdist_eq_sub_of_pos_le j0 k i (le_of_lt hlt)
  have hpos_k : 0 < fdist j0 k := fdist_pos_of_ne (Ne.symm hkj)
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin L => AttIdx G cyc H j ∧ j ≠ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hki⟩
  have hle_min := hmin k hk_mem
  omega

/-- **Fully Discharged Bigalke–Jung Final Dichotomy (Module #91):**
Under `AlphaLe G (|AttSet| + 1)`, `|AttSet| ≠ 1`, `h ∈ H`, and `|Lᵢ| ≥ 3` (`fdist ≥ 4`):
- **Either** some segment has the Lemma 4 chord `u_i ~ w_i`,
- **Or** there is a non-exceptional `x ∈ U ∪ W` satisfying the full `(µ)/(φ)` edge
  dichotomy with **zero** remaining side-conditions! -/
theorem final_dichotomy_fully_discharged {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    {h : V} (hhH : h ∈ H)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hfd4 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b) :
    (∃ a0 b0 : Fin L, IsNextAtt G cyc H a0 b0 ∧
      G.Adj (cyc (cSucc a0)) (cyc (cPred b0))) ∨
    (∃ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H ∧ ¬ IsExcVertex G cyc H x ∧
      ((x ∈ WPred G cyc H ∧
          ((∃ p ∈ Pstar G cyc H x,
              ∃ u ∈ USucc G cyc H \ Ustar G cyc H x, G.Adj p u) ∨
           (∃ p1 ∈ Pstar G cyc H x,
              ∃ p2 ∈ Pstar G cyc H x, p1 ≠ p2 ∧ G.Adj p1 p2))) ∨
       (x ∈ USucc G cyc H ∧
          ((∃ q ∈ Pstar G (revCyc cyc) H x,
              ∃ w ∈ WPred G cyc H \ Ustar G (revCyc cyc) H x, G.Adj q w) ∨
           (∃ q1 ∈ Pstar G (revCyc cyc) H x,
              ∃ q2 ∈ Pstar G (revCyc cyc) H x, q1 ≠ q2 ∧ G.Adj q1 q2))))) := by
  have hprevAll : ∀ b : Fin L, AttIdx G cyc H b →
      ∃ a : Fin L, IsNextAtt G cyc H a b :=
    fun b hb => exists_prev_att hcard_ne_one hAtt b hb
  obtain ⟨x, hxUW, hnotExc, hbranch⟩ :=
    final_step_symmetric_of_fdist_ge_four hmax hconn hdisj halpha hcard_ne_one
      hhH hAtt hnextAll hfd4
  rcases hbranch with ⟨hxW, hxW_imp⟩ | ⟨hxU, hxU_imp⟩
  · rw [mem_WPred] at hxW
    obtain ⟨b0, hb0, rfl⟩ := hxW
    obtain ⟨a0, hnext0⟩ := hprevAll b0 hb0
    by_cases hadj : G.Adj (cyc (cSucc a0)) (cyc (cPred b0))
    · exact Or.inl ⟨a0, b0, hnext0, hadj⟩
    · right
      refine ⟨cyc (cPred b0), hxUW, hnotExc, Or.inl ⟨(mem_WPred).mpr ⟨b0, hb0, rfl⟩, ?_⟩⟩
      exact hxW_imp (fun p hp =>
        not_adj_Pstar_of_not_isExcVertex hnext0 hnextAll hnotExc (fun he => hadj he.symm) hp)
  · rw [mem_USucc] at hxU
    obtain ⟨a0, ha0, rfl⟩ := hxU
    obtain ⟨b0, hnext0⟩ := hnextAll a0 ha0
    by_cases hadj : G.Adj (cyc (cSucc a0)) (cyc (cPred b0))
    · exact Or.inl ⟨a0, b0, hnext0, hadj⟩
    · right
      refine ⟨cyc (cSucc a0), hxUW, hnotExc, Or.inr ⟨(mem_USucc).mpr ⟨a0, ha0, rfl⟩, ?_⟩⟩
      exact hxU_imp (fun q hq =>
        not_adj_Pstar_revCyc_of_not_isExcVertex hnext0 hnextAll hprevAll hnotExc hadj hq)

end ProofGen.Conjecture199.BJCompFinalStep3