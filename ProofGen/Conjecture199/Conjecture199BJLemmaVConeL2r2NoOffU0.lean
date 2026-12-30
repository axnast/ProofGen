import ProofGen.Conjecture199.Conjecture199BJCompArcIndep
import ProofGen.Conjecture199.Conjecture199BJLemmaVConePairObsArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: `u0` & `w_last` Off-Cycle Isolation (Module #201)

Combines **Module #198** (`cone_no_u0_arc_wj_of_len2`, `cone_no_w0_arc_uj_of_len2`),
**Module #199** (`cone_L2r2_adj_seg0_not_u0_a1_multi`),
**Module #200** (`no_arc_between_succs_of_component`, `off_cycle_has_unique_W_nbr`,
`no_arc_between_preds_of_component`, `off_cycle_has_unique_U_nbr`),
and `false_of_insert_adj_cSucc` (#186) to eliminate ALL off-cycle neighbors of
`u0 = cyc (cSucc i0)` (when segment 0 has length 2) and `w_last = cyc (cPred i0)`
(when the last segment has length 2) — with **ZERO `hsingle` assumption**!

1. **`cone_L2r2_seg0_u0_no_off_nbr`**:
   For ALL `r ≥ 3`, `L = 2r + 2`, arbitrary off-cycle components of `G - (C ∪ H)`,
   if segment 0 is `(i0, u0, w0, a1)` and the other length-2 segment `(a_j, u_j, w_j, b_j)`
   avoids `i0`, then for every `y ∉ C ∪ H`, **`¬ G.Adj (cyc (cSucc i0)) y`**!
2. **`cone_L2r2_adj_seg0_u0_nbrs_multi`**:
   Zero-`hsingle` upgrade of Module #134: EVERY neighbor of `cyc (cSucc i0)` lies in
   `{cyc (cSucc (cSucc i0))} ∪ (Vatt \ {cyc a1})`!
3. **`cone_L2r2_adj_seg0_exists_other_att_multi`**:
   Zero-`hsingle` upgrade of Module #134: if `cyc (cSucc i0)` has at least 3 neighbors,
   there exists `k ∈ AttSet` with `k ≠ i0`, `k ≠ a1`, and `G.Adj (cyc (cSucc i0)) (cyc k)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoOffU0

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConePairObsArc
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private def arc_len2_of_off {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : Fin L}
    (huv : u ≠ v) (hcyc : Function.Injective cyc)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (huy : G.Adj (cyc u) y) (hyv : G.Adj y (cyc v)) :
    Arc G cyc H (cyc u) (cyc v) :=
  { p := Walk.cons huy (Walk.cons hyv Walk.nil)
    isPath := by
      rw [Walk.isPath_def]
      change ([cyc u, y, cyc v] : List V).Nodup
      simp [show cyc u ≠ y from fun h => hyC ⟨u, h⟩,
            show y ≠ cyc v from fun h => hyC ⟨v, h.symm⟩,
            hcyc.ne huv]
    interior := fun z hz hzu hzv => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact ⟨hyC, hyH⟩
      · exact absurd rfl hzv }

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`:**
When segment 0 is `(i0, u0, w0, a1)` and the other length-2 segment `(aj, uj, wj, bj)`
avoids `i0`, `cyc u0` has **NO off-cycle neighbor** `y ∉ C ∪ H` (Module #201)! -/
theorem cone_L2r2_seg0_u0_no_off_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    {i0 aj bj : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0A : i0 ∈ AttSet G cyc H)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hpos_u0 : 1 < pos i0 aj)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred bj)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc (cSucc i0)) y := by
  classical
  intro hadj
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this; omega
  have hCB_eq : C \ B = {cSucc (cSucc i0), cPred bj} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw0
      · rw [Finset.mem_singleton.mp hx']; exact hwj
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  -- By Module #200, `y` has a neighbor `cyc (cPred k) ∈ WPred G cyc H`
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨k, hk_att, rfl⟩ := mem_WPred.mp hwW
  have htC : cPred k ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hk_att)
  by_cases htB : cPred k ∈ B
  · obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp htB
    have hji : j ≠ i0 := by
      intro he; subst he
      exact (Finset.mem_sdiff.mp hu0).2 (hEq ▸ htC)
    have harc := arc_len2_of_off (fun he => hji (cSucc_injective he).symm) hcyc hyC hyH
      hadj (by rwa [← hEq] at hyw)
    exact (no_arc_between_succs_of_component hmax hconn hdisj hji.symm
      (mem_AttSet.mp hi0A) (mem_AttSet.mp hjA)).false harc
  · have hmem : cPred k ∈ ({cSucc (cSucc i0), cPred bj} : Finset (Fin L)) :=
      hCB_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB⟩
    rcases Finset.mem_insert.mp hmem with he | he
    · exact false_of_insert_adj_cSucc hmax hyC hadj (by rwa [← he])
    · have he' : cPred k = cPred bj := Finset.mem_singleton.mp he
      have hne_uw : cSucc i0 ≠ cPred bj := by
        intro heq; exact (Finset.mem_sdiff.mp hu0).2 (heq ▸ (Finset.mem_sdiff.mp hwj).1)
      have harc := arc_len2_of_off hne_uw hcyc hyC hyH hadj (by rwa [← he'])
      exact (cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv haj_att hbj_att haj_ne hbj_ne
        hf3 hord hpos_u0).false harc

/-- **Zero-`hsingle` upgrade of Module #134 (`cone_L2r2_adj_seg0_u0_nbrs`, Module #201):**
Every neighbor of `cyc (cSucc i0)` lies in `{cyc (cSucc (cSucc i0))} ∪ (Vatt \ {cyc a1})`. -/
theorem cone_L2r2_adj_seg0_u0_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred b1)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cSucc (cSucc i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc a1) := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpred_a1 : cPred a1 = cSucc (cSucc i0) := by
    apply pos_injective i0
    have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
      intro x hlt; apply pos_cSucc_of_ne; intro he
      have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
      have := BJCompLemma5.pos_cPred_self hL i0; omega
    have h1 := pos_cSucc_self hL i0
    have h2 := hsucc_lt (cSucc i0) (by omega)
    have h3 := pos_cPred_of_ne (base := i0) ha1_ne.symm
    omega
  have hno_a1 : ¬ G.Adj (cyc (cSucc i0)) (cyc a1) :=
    cone_L2r2_adj_seg0_not_u0_a1_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
      hhH h0h ha1h huniv ha1_att hb1_att ha1_ne hb1_ne hpos_a1 hf3 hord
      hu0 hu1 hu_ne (hpred_a1 ▸ hw0) hw1 (hpred_a1 ▸ hw_ne)
  have hno_w1 : ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred b1)) := fun hadj' => by
    have hne : cSucc i0 ≠ cPred b1 := fun he =>
      (Finset.mem_sdiff.mp hu0).2 (he ▸ (Finset.mem_sdiff.mp hw1).1)
    let B : Arc G cyc H (cyc (cSucc i0)) (cyc (cPred b1)) :=
      { p := Walk.cons hadj' Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hcyc.ne hne])
        interior := fun z hz h1 h2 => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> [exact absurd rfl h1; exact absurd rfl h2] }
    exact (cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv ha1_att hb1_att ha1_ne hb1_ne
      hf3 hord (by omega)).false B
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this; omega
  have hCB_eq : C \ B = {cSucc (cSucc i0), cPred b1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw0
      · rw [Finset.mem_singleton.mp hx']; exact hw1
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi0A) ⟨y, hyH, hadj⟩) id
  · by_cases hyC : Cmem cyc y
    · obtain ⟨t, rfl⟩ := hyC
      rcases cycle_vertex_classify hmax (by omega) hAtt t with
        htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
      · refine Or.inr ⟨mem_Vatt.mpr ⟨t, htA, rfl⟩, ?_⟩
        intro he; exact hno_a1 (he ▸ hadj)
      · exfalso
        have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
        have h2 : cyc (cSucc c) ∈ USucc G cyc H := mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩
        exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
      · have htC : cPred c' ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)
        by_cases htB : cPred c' ∈ B
        · exfalso
          obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp htB
          have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
          have h2 : cyc (cPred c') ∈ USucc G cyc H :=
            mem_USucc.mpr ⟨j, mem_AttSet.mp hj, congrArg cyc hEq⟩
          exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
        · have hmem : cPred c' ∈ ({cSucc (cSucc i0), cPred b1} : Finset (Fin L)) :=
            hCB_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB⟩
          rcases Finset.mem_insert.mp hmem with he | he
          · exact Or.inl (congrArg cyc he)
          · exact absurd ((Finset.mem_singleton.mp he) ▸ hadj) hno_w1
      · have h4 := hkin.1
        have h3 := hshort c c' hnext
        omega
    · exact absurd hadj (cone_L2r2_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne
        hr3 halpha hshort hL2r2 huniv hi0A ha1_att hb1_att ha1_ne hb1_ne
        hf3 hord (by omega) hu0 hw0 hw1 hw_ne hyC hyH)

/-- **Zero-`hsingle` upgrade of Module #134 (`cone_L2r2_adj_seg0_exists_other_att`, Module #201):**
If `cyc (cSucc i0)` has at least `3` neighbors, it is adjacent to some `k ∈ AttSet`
distinct from both `i0` and `a1`. -/
theorem cone_L2r2_adj_seg0_exists_other_att_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cSucc (cSucc i0) ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cSucc (cSucc i0) ≠ cPred b1)
    (hdeg3 : ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc (cSucc i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ a1 ∧ G.Adj (cyc (cSucc i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg3
  have hlt : ({cyc (cSucc (cSucc i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cSucc (cSucc i0))) (b := cyc i0)
    omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_w0 : y ≠ cyc (cSucc (cSucc i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  have hadj := hS y hyS
  rcases cone_L2r2_adj_seg0_u0_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
    hhH h0h ha1h hi0A huniv ha1_att hb1_att ha1_ne hb1_ne hpos_a1 hf3 hord
    hu0 hu1 hu_ne hw0 hw1 hw_ne hadj with hw | ⟨hV, hne_a1⟩
  · exact absurd hw hy_ne_w0
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_a1 (congrArg cyc he), hadj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoOffU0
