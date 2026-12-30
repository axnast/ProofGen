import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WLast

/-!
# WOWII Conjecture 199 — All-`r` Isolation of `u0` in `Cone G` (Module #126)

Glues Modules #123 (`cone_no_u0_adj_wj_of_len2`) and #125
(`cone_no_u0_adj_w_last`) into a **single all-`r`, all-`L` structural theorem**
for `Cone G` in the all-length-2 regime (`∀ a b, IsNextAtt a b → fdist a b = 3`):

1. **`cone_u0_no_other_W_of_all_len2`**:
   For **ALL `r ≥ 3`** and **ALL `L = 3r`** (arbitrary off-cycle components,
   no `hsingle`, no `NotInK`, no `α` bound!):
   `cyc (cSucc i0)` has **NO edge** to ANY `cyc (cPred b)` with `b ∈ AttSet`
   other than its own segment mate `w0 = cSucc (cSucc i0)`!

2. **`cone_u0_nbrs_in_Vatt_or_w0`**:
   Consequently (under `hsingle`), every neighbor of `cyc (cSucc i0)` in `G`
   lies in `insert (cyc (cSucc (cSucc i0))) (Vatt G cyc H)`!
   (i.e. `u0` has **zero** cross-edges in `G - Vatt` to any other segment!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeU0Iso

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompFinalStep3
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJLemmaVConeU0W
open ProofGen.Conjecture199.BJLemmaVConeU0WLast
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` `u0`-to-other-`W` elimination in `Cone G` (Module #126):**
When `cyc i0` is universal, `|AttSet| ≥ 3`, and every consecutive attachment
pair has `fdist = 3` (all segments length 2), `cyc (cSucc i0)` is non-adjacent
to `cyc (cPred b)` for every `b ∈ AttSet` whose predecessor is not `w0`. -/
theorem cone_u0_no_other_W_of_all_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    {i0 b : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (hbA : b ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    (hw_ne : cPred b ≠ cSucc (cSucc i0)) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred b)) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hcard_ne_one : (AttSet G cyc H).card ≠ 1 := by omega
  have hnext0_ex : ∃ a1 : Fin L, IsNextAtt G cyc H i0 a1 := by
    let S := (AttSet G cyc H).erase i0
    have hSne : S.Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi0A]; omega
    obtain ⟨a1, ha1S, ha1_min⟩ := Finset.exists_min_image S (fun x => fdist i0 x) hSne
    refine ⟨a1, mem_AttSet.mp hi0A, mem_AttSet.mp (Finset.mem_of_mem_erase ha1S),
            (Finset.ne_of_mem_erase ha1S).symm, ?_⟩
    intro k hk hki0
    exact ha1_min k (Finset.mem_erase.mpr ⟨hki0, mem_AttSet.mpr hk⟩)
  obtain ⟨a1, hnext0⟩ := hnext0_ex
  have hfd0 : fdist i0 a1 = 3 := hall3 i0 a1 hnext0
  have hpos_a1 : pos i0 a1 = 3 := hfd0
  by_cases hbi0 : b = i0
  · subst hbi0
    -- Need a third attachment `c` with `3 < pos b c < L`.
    have hrem : (AttSet G cyc H \ {b, a1}).Nonempty := by
      apply Finset.card_pos.mp
      have hsub : ({b, a1} : Finset (Fin L)) ⊆ AttSet G cyc H := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hi0A
        · exact mem_AttSet.mpr hnext0.att_b
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hnext0.ne]; omega
    obtain ⟨c, hc_mem⟩ := hrem
    have hcA : c ∈ AttSet G cyc H := (Finset.mem_sdiff.mp hc_mem).1
    have hc_ne : c ≠ b ∧ c ≠ a1 := by
      have := (Finset.mem_sdiff.mp hc_mem).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using this
    have hpos_c_gt : 3 < pos b c := by
      have hge := hnext0.min (mem_AttSet.mp hcA) hc_ne.1
      have hne3 : pos b c ≠ 3 := fun he => hc_ne.2 (pos_injective b (by omega))
      change fdist b a1 ≤ pos b c at hge
      omega
    exact cone_no_u0_adj_w_last hmax hconn hdisj huniv
      (a := a1) (b := c)
      hnext0.att_b (mem_AttSet.mp hcA) hpos_a1 hpos_c_gt
  · -- `b ≠ i0` and `cPred b ≠ w0` ⇒ `b ≠ a1` ⇒ `pos i0 b > 3`.
    obtain ⟨a, hnext_ab⟩ := exists_prev_att hcard_ne_one hAtt b (mem_AttSet.mp hbA)
    have hfd_ab : fdist a b = 3 := hall3 a b hnext_ab
    have hb_ne_a1 : b ≠ a1 := by
      intro he; subst he
      apply hw_ne
      apply pos_injective i0
      have h1 : pos i0 (cPred b) = pos i0 b - 1 :=
        pos_cPred_of_ne (base := i0) hnext0.ne
      have hL_ge4 : 4 ≤ L := by have := pos_lt i0 b; omega
      have hu_succ_ne : cSucc (cSucc i0) ≠ i0 := by
        intro h2
        have hpe : cSucc i0 = cPred i0 := by rw [← cPred_cSucc (cSucc i0), h2]
        have hne_pred : cPred i0 ≠ i0 := by
          intro h3; have := congrArg cSucc h3; rw [cSucc_cPred] at this
          exact ProofGen.Conjecture199.BJArc.cSucc_ne_self hL i0 this.symm
        have hgt : pos i0 (cPred i0) > pos i0 i0 := by
          rw [pos_self]; by_contra h0
          exact hne_pred (pos_injective i0 (by rw [pos_self]; omega))
        have hw := fdist_eq_wrap_of_pos_gt i0 (cPred i0) i0 hgt
        have h1' : fdist (cPred i0) i0 = 1 := by
          have := pos_cSucc_self hL (cPred i0); rwa [cSucc_cPred] at this
        rw [pos_self] at hw
        have := congrArg (pos i0) hpe
        rw [pos_cSucc_self hL i0] at this
        omega
      have h2 : pos i0 (cSucc (cSucc i0)) = 2 := by
        rw [pos_cSucc_of_ne (base := i0) hu_succ_ne, pos_cSucc_self hL i0]
      omega
    have ha_ne_i0 : a ≠ i0 := by
      intro he; subst he
      have h1 := hnext0.min hnext_ab.att_b hbi0
      have h2 := hnext_ab.min hnext0.att_b hnext0.ne.symm
      exact hb_ne_a1 (pos_injective a (by
        have ha1_eq : pos a a1 = 3 := hfd0
        have hb_eq : pos a b = 3 := hfd_ab
        change fdist a a1 ≤ pos a b at h1
        change fdist a b ≤ pos a a1 at h2
        omega))
    have hpos_a_ge : 3 ≤ pos i0 a := by
      have := hnext0.min hnext_ab.att_a ha_ne_i0
      change fdist i0 a1 ≤ pos i0 a at this; omega
    have hpos_b_gt_a : pos i0 a < pos i0 b := by
      by_contra hle
      have hlt : pos i0 b < pos i0 a := by
        have := pos_lt i0 a; have := pos_lt i0 b
        have hne_ab : pos i0 a ≠ pos i0 b := fun he => hnext_ab.ne (pos_injective i0 he)
        omega
      have hge := hnext_ab.min (mem_AttSet.mp hi0A) ha_ne_i0.symm
      have hw := fdist_eq_wrap_of_pos_gt i0 a b hlt
      have hw0 := fdist_eq_wrap_of_pos_gt i0 a i0 (by rw [pos_self]; omega)
      rw [pos_self] at hw0
      change fdist a b ≤ fdist a i0 at hge
      have hb_pos : 0 < pos i0 b := by
        by_contra h0
        exact hbi0 (pos_injective i0 (by rw [pos_self]; omega))
      omega
    exact cone_no_u0_adj_wj_of_len2 hmax hconn hdisj huniv
      hnext_ab.att_a hnext_ab.att_b ha_ne_i0 hbi0 hfd_ab hpos_b_gt_a (by omega)

/-- **All-`r` neighbor containment for `u0 = cSucc i0` in `Cone G` (Module #126):**
Under `hsingle`, every neighbor of `cyc (cSucc i0)` lies in
`insert (cyc (cSucc (cSucc i0))) (Vatt G cyc H)` (zero cross-edges to any other
segment in `G - Vatt`!). -/
theorem cone_u0_nbrs_in_Vatt_or_w0 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    {i0 : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cSucc (cSucc i0)) ∨ y ∈ Vatt G cyc H := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi0A) ⟨y, hyH, hadj⟩) id
  · obtain ⟨t, rfl⟩ := hsingle y hyH
    rcases cycle_vertex_classify hmax (by omega) hAtt t with
      htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Or.inr (mem_Vatt.mpr ⟨t, htA, rfl⟩)
    · exfalso
      have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
      have h2 : cyc (cSucc c) ∈ USucc G cyc H := mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩
      exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
    · by_cases hw : cPred c' = cSucc (cSucc i0)
      · exact Or.inl (congrArg cyc hw)
      · exact absurd hadj (cone_u0_no_other_W_of_all_len2 hmax hconn hdisj hr3 hi0A
          (mem_AttSet.mpr hnext.att_b) huniv hall3 hw)
    · have h4 := hkin.1
      have h3 := hall3 c c' hnext
      omega

end ProofGen.Conjecture199.BJLemmaVConeU0Iso