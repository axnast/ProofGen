import ProofGen.Conjecture199.Conjecture199BJCompLemma14
import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomy
import ProofGen.Conjecture199.Conjecture199BJCompFinalDichotomyDual

/-!
# WOWII Conjecture 199 — Bigalke–Jung Final Argument Step 1 (`Lemma 14` → `(µ)/(φ)`) (Module #89)

Glues together:
- `BJCompLemma14.lemma14` (existence of a non-exceptional vertex `x ∈ U ∪ W`),
- `BJCompFinalDichotomy.comp_final_dichotomy_of_not_exc` (`x ∈ W` case),
- `BJCompFinalDichotomyDual.comp_final_dichotomy_rev_of_not_exc` (`x ∈ U` case).

Discharges `hnoP : ∀ p ∈ Pstar G cyc H w, ¬ G.Adj h p` automatically from the
segment-length hypothesis `∀ a b, IsNextAtt G cyc H a b → 3 ≤ fdist a b`
(which holds whenever `|Lᵢ| ≥ 2` for all segments; `|Lᵢ| ≤ 2` is the Petersen case
handled by Lemma 13).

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

namespace ProofGen.Conjecture199.BJCompFinalStep1

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalDichotomyDual
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every consecutive attachment pair has cyclic distance `≥ 3` (i.e. `|Lᵢ| ≥ 2`),
then no vertex `h ∈ H` is adjacent to any `p ∈ Pstar G cyc H w`. -/
lemma no_adj_H_Pstar_of_fdist_ge_three {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {h w : V}
    (hhH : h ∈ H)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hfd3 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 3 ≤ fdist a b)
    {p : V} (hp : p ∈ Pstar G cyc H w) :
    ¬ G.Adj h p := by
  intro hadj
  obtain ⟨a, ha, _, rfl⟩ := (mem_Pstar).mp hp
  obtain ⟨b, hnext⟩ := hnextAll a ha
  have hge3 : 3 ≤ fdist a b := hfd3 a b hnext
  have hatt : AttIdx G cyc H (cSucc (cSucc a)) := ⟨h, hhH, hadj.symm⟩
  have hfd2 : fdist a (cSucc (cSucc a)) = 2 := by
    have hL : 3 ≤ L := by
      have := fdist_lt a b
      omega
    have h1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hne : cSucc (cSucc a) ≠ a := by
      intro hEq
      have hval : (a.val + 2) % L = a.val := by
        have := congrArg Fin.val hEq
        change ((a.val + 1) % L + 1) % L = a.val at this
        rwa [Nat.mod_add_mod] at this
      have haL := a.isLt
      by_cases hlt : a.val + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h2 : pos a (cSucc (cSucc a)) = pos a (cSucc a) + 1 :=
      pos_cSucc_of_ne (base := a) (a := cSucc a) hne
    change pos a (cSucc (cSucc a)) = 2
    omega
  have hne_a : cSucc (cSucc a) ≠ a := by
    intro hEq
    rw [hEq, fdist_eq_zero_iff.mpr rfl] at hfd2
    omega
  have hmin := hnext.min hatt hne_a
  omega

/-- **Bigalke–Jung Final Argument, Step 1 (`Lemma 14` → `(µ)/(φ)` dichotomy):**
Under `AlphaLe G (|AttSet| + 1)`, `|AttSet| ≠ 1`, `H.Nonempty`, and `fdist ≥ 3`
for every consecutive attachment pair, `lemma14` yields a non-exceptional vertex
`x ∈ U ∪ W` satisfying the `(µ)/(φ)` edge conclusion (in either the forward
`W`-form or the reversed `U`-form). -/
theorem final_step1_from_lemma14 {G : SimpleGraph V} {L : ℕ}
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
    (hfd3 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 3 ≤ fdist a b) :
    ∃ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H ∧ ¬ IsExcVertex G cyc H x ∧
      ((x ∈ WPred G cyc H ∧
          (x ∉ USucc G cyc H → x ∉ Pstar G cyc H x →
            (∀ p ∈ Pstar G cyc H x, ¬ G.Adj x p) →
            (∃ p ∈ Pstar G cyc H x,
              ∃ u ∈ USucc G cyc H \ Ustar G cyc H x, G.Adj p u) ∨
            (∃ p1 ∈ Pstar G cyc H x,
              ∃ p2 ∈ Pstar G cyc H x, p1 ≠ p2 ∧ G.Adj p1 p2))) ∨
       (x ∈ USucc G cyc H ∧
          True)) := by
  obtain ⟨x, hxUW, hnotExc⟩ :=
    lemma14 hmax hconn hdisj halpha hcard_ne_one hAtt
  refine ⟨x, hxUW, hnotExc, ?_⟩
  rcases Finset.mem_union.mp hxUW with hxU | hxW
  · exact Or.inr ⟨hxU, trivial⟩
  · refine Or.inl ⟨hxW, fun hx_notU hx_notP hx_noP => ?_⟩
    exact comp_final_dichotomy hmax hconn hdisj halpha hhH hxW
      (fun p hp => no_adj_H_Pstar_of_fdist_ge_three hhH hnextAll hfd3 hp)
      hx_notU hx_notP hx_noP

end ProofGen.Conjecture199.BJCompFinalStep1