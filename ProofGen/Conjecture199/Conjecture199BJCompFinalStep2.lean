import ProofGen.Conjecture199.Conjecture199BJCompFinalStep1
import ProofGen.Conjecture199.Conjecture199BJCompLemma5Nine

/-!
# WOWII Conjecture 199 — Bigalke–Jung Final Argument Step 2 (Symmetric `U`/`W` Dichotomy) (Module #90)

Completes `BJCompFinalStep1.final_step1_from_lemma14` (Module #89) symmetrically
for both branches of `BJCompLemma14.lemma14`:
- Discharges `hnoP` (for `x ∈ W`) and `hnoQ` (for `x ∈ U`) from `fdist ≥ 3`.
- Discharges `x ∉ U` (for `x ∈ W`) and `x ∉ W` (for `x ∈ U`) from `fdist ≥ 3`.
- Discharges `x ∉ Pstar` (for `x ∈ W`) and `x ∉ Pstar (revCyc cyc)` (for `x ∈ U`)
  from `fdist ≥ 4` (i.e. `|Lᵢ| ≥ 3`, which is the output of Lemma 13!).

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

namespace ProofGen.Conjecture199.BJCompFinalStep2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalDichotomyDual
open ProofGen.Conjecture199.BJCompFinalStep1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every consecutive attachment pair has `fdist ≥ 3`, then `U` and `W` are disjoint. -/
lemma not_mem_USucc_of_mem_WPred_of_fdist_ge_three {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hfd3 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 3 ≤ fdist a b)
    {x : V} (hxW : x ∈ WPred G cyc H) :
    x ∉ USucc G cyc H := by
  intro hxU
  rw [mem_WPred] at hxW
  rw [mem_USucc] at hxU
  obtain ⟨b, hb, rfl⟩ := hxW
  obtain ⟨a, ha, hEq⟩ := hxU
  have hcb : cSucc a = cPred b := hmax.1.2.1 hEq
  have hL : 3 ≤ L := hmax.1.1
  obtain ⟨b', hnext⟩ := hnextAll a ha
  have hfd2 : fdist a b = 2 := by
    have h1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hne : cSucc (cSucc a) ≠ a := by
      intro hE
      have hval : (a.val + 2) % L = a.val := by
        have := congrArg Fin.val hE
        change ((a.val + 1) % L + 1) % L = a.val at this
        rwa [Nat.mod_add_mod] at this
      have haL := a.isLt
      by_cases hlt : a.val + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h2 : pos a (cSucc (cSucc a)) = pos a (cSucc a) + 1 :=
      pos_cSucc_of_ne (base := a) (a := cSucc a) hne
    have hcb' : cSucc (cSucc a) = b := by
      rw [hcb, cSucc_cPred]
    rw [← hcb']
    change pos a (cSucc (cSucc a)) = 2
    omega
  have hne_ab : b ≠ a := by
    intro hE; rw [hE, fdist_eq_zero_iff.mpr rfl] at hfd2; omega
  have hle := hnext.min hb hne_ab
  have hge3 := hfd3 a b' hnext
  omega

/-- If every consecutive attachment pair has `fdist ≥ 4` (i.e. `|Lᵢ| ≥ 3`),
then no `w ∈ W` lies in `Pstar G cyc H w`. -/
lemma not_mem_Pstar_of_mem_WPred_of_fdist_ge_four {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hfd4 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 4 ≤ fdist a b)
    {w : V} (hwW : w ∈ WPred G cyc H) :
    w ∉ Pstar G cyc H w := by
  intro hwP
  rw [mem_WPred] at hwW
  rw [mem_Pstar] at hwP
  obtain ⟨b, hb, rfl⟩ := hwW
  obtain ⟨a, ha, _, hEq⟩ := hwP
  have hcb : cSucc (cSucc a) = cPred b := hmax.1.2.1 hEq
  have hL : 3 ≤ L := hmax.1.1
  obtain ⟨b', hnext⟩ := hnextAll a ha
  have hge4 : 4 ≤ fdist a b' := hfd4 a b' hnext
  have hL4 : 4 ≤ L := by have := fdist_lt a b'; omega
  have hfd3 : fdist a b = 3 := by
    have h1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
    have hne2 : cSucc (cSucc a) ≠ a := by
      intro hE
      have hval : (a.val + 2) % L = a.val := by
        have := congrArg Fin.val hE
        change ((a.val + 1) % L + 1) % L = a.val at this
        rwa [Nat.mod_add_mod] at this
      have haL := a.isLt
      by_cases hlt : a.val + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h2 : pos a (cSucc (cSucc a)) = 2 := by
      have := pos_cSucc_of_ne (base := a) (a := cSucc a) hne2; omega
    have hne3 : cSucc (cSucc (cSucc a)) ≠ a := by
      intro hE
      have hval : (a.val + 3) % L = a.val := by
        have := congrArg Fin.val hE
        change (((a.val + 1) % L + 1) % L + 1) % L = a.val at this
        rw [Nat.mod_add_mod, show (a.val + 1) % L + 1 + 1 = (a.val + 1) % L + 2 by omega,
            Nat.mod_add_mod, show a.val + 1 + 2 = a.val + 3 by omega] at this
        exact this
      have haL := a.isLt
      by_cases hlt : a.val + 3 < L
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h3 : pos a (cSucc (cSucc (cSucc a))) = 3 := by
      have := pos_cSucc_of_ne (base := a) (a := cSucc (cSucc a)) hne3; omega
    have hcb' : cSucc (cSucc (cSucc a)) = b := by
      rw [hcb, cSucc_cPred]
    rw [← hcb']
    exact h3
  have hne_ab : b ≠ a := by
    intro hE; rw [hE, fdist_eq_zero_iff.mpr rfl] at hfd3; omega
  have hle := hnext.min hb hne_ab
  omega

/-- **Full Symmetric Bigalke–Jung Final Step (`Lemma 14` → `(µ)/(φ)` on both `U` and `W`):**
Under `|Lᵢ| ≥ 3` (`∀ a b, IsNextAtt G cyc H a b → 4 ≤ fdist a b`), `lemma14` yields a
non-exceptional vertex `x ∈ U ∪ W` for which **both** the forward `W`-branch and the
dual `U`-branch immediately deliver the `(µ)/(φ)` edge conclusion (zero placeholder
hypotheses for `hnoP`, `hnoQ`, `x ∉ U/W`, or `x ∉ P*/Q*`!). -/
theorem final_step_symmetric_of_fdist_ge_four {G : SimpleGraph V} {L : ℕ}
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
    ∃ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H ∧ ¬ IsExcVertex G cyc H x ∧
      ((x ∈ WPred G cyc H ∧
          ((∀ p ∈ Pstar G cyc H x, ¬ G.Adj x p) →
            (∃ p ∈ Pstar G cyc H x,
              ∃ u ∈ USucc G cyc H \ Ustar G cyc H x, G.Adj p u) ∨
            (∃ p1 ∈ Pstar G cyc H x,
              ∃ p2 ∈ Pstar G cyc H x, p1 ≠ p2 ∧ G.Adj p1 p2))) ∨
       (x ∈ USucc G cyc H ∧
          ((∀ q ∈ Pstar G (revCyc cyc) H x, ¬ G.Adj x q) →
            (∃ q ∈ Pstar G (revCyc cyc) H x,
              ∃ w ∈ WPred G cyc H \ Ustar G (revCyc cyc) H x, G.Adj q w) ∨
            (∃ q1 ∈ Pstar G (revCyc cyc) H x,
              ∃ q2 ∈ Pstar G (revCyc cyc) H x, q1 ≠ q2 ∧ G.Adj q1 q2)))) := by
  classical
  have hfd3 : ∀ a b : Fin L, IsNextAtt G cyc H a b → 3 ≤ fdist a b :=
    fun a b hn => le_trans (by decide) (hfd4 a b hn)
  obtain ⟨x, hxUW, hnotExc⟩ :=
    lemma14 hmax hconn hdisj halpha hcard_ne_one hAtt
  refine ⟨x, hxUW, hnotExc, ?_⟩
  rcases Finset.mem_union.mp hxUW with hxU | hxW
  · right
    refine ⟨hxU, fun hx_noQ => ?_⟩
    have hmaxR : IsLongestCycle G L (revCyc cyc) := isLongestCycle_revCyc hmax
    have hnextAllR : ∀ a : Fin L, AttIdx G (revCyc cyc) H a →
        ∃ b : Fin L, IsNextAtt G (revCyc cyc) H a b := by
      intro a ha
      have hfd_att : ∀ i : Fin L, AttIdx G cyc H i →
          ∃ j : Fin L, IsNextAtt G cyc H j i := by
        intro i hi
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
        -- Since `fdist j0 i ≤ fdist k i` for all `k ≠ i`:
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
      obtain ⟨b, hnb⟩ := hfd_att (revIdx a) ((attIdx_revIdx_iff a).mp ha)
      exact ⟨revIdx b, by
        change IsNextAtt G (fun k => cyc (revIdx k)) H a (revIdx b)
        simpa [revIdx_involutive] using isNextAtt_revIdx hnb⟩
    have hfd4R : ∀ a b : Fin L, IsNextAtt G (revCyc cyc) H a b → 4 ≤ fdist a b := by
      intro a b hnb
      have hnb' : IsNextAtt G cyc H (revIdx b) (revIdx a) := by
        simpa [revCyc, revIdx_involutive] using isNextAtt_revIdx hnb
      have h := hfd4 (revIdx b) (revIdx a) hnb'
      rwa [fdist_revIdx] at h
    have hfd3R : ∀ a b : Fin L, IsNextAtt G (revCyc cyc) H a b → 3 ≤ fdist a b :=
      fun a b hn => le_trans (by decide) (hfd4R a b hn)
    have hnoQ : ∀ q ∈ Pstar G (revCyc cyc) H x, ¬ G.Adj h q :=
      fun q hq => no_adj_H_Pstar_of_fdist_ge_three hhH hnextAllR hfd3R hq
    have hxWR : x ∈ WPred G (revCyc cyc) H := by rwa [WPred_revCyc]
    have hx_notUR : x ∉ USucc G (revCyc cyc) H :=
      not_mem_USucc_of_mem_WPred_of_fdist_ge_three hmaxR hnextAllR hfd3R hxWR
    have hx_notW : x ∉ WPred G cyc H := by rwa [← USucc_revCyc]
    have hx_notQ : x ∉ Pstar G (revCyc cyc) H x :=
      not_mem_Pstar_of_mem_WPred_of_fdist_ge_four hmaxR hnextAllR hfd4R hxWR
    exact comp_final_dichotomy_rev hmax hconn hdisj halpha hhH hxU
      hnoQ hx_notW hx_notQ hx_noQ
  · left
    refine ⟨hxW, fun hx_noP => ?_⟩
    have hnoP : ∀ p ∈ Pstar G cyc H x, ¬ G.Adj h p :=
      fun p hp => no_adj_H_Pstar_of_fdist_ge_three hhH hnextAll hfd3 hp
    have hx_notU : x ∉ USucc G cyc H :=
      not_mem_USucc_of_mem_WPred_of_fdist_ge_three hmax hnextAll hfd3 hxW
    have hx_notP : x ∉ Pstar G cyc H x :=
      not_mem_Pstar_of_mem_WPred_of_fdist_ge_four hmax hnextAll hfd4 hxW
    exact comp_final_dichotomy hmax hconn hdisj halpha hhH hxW
      hnoP hx_notU hx_notP hx_noP

end ProofGen.Conjecture199.BJCompFinalStep2