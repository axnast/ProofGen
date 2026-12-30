import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoOffU0

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: `w_last` Off-Cycle Isolation (Module #202)

Exact mirror of **Module #201** (`BJLemmaVConeL2r2NoOffU0`) for the last segment
ending at `i0`, with **ZERO `hsingle` assumption**:

1. **`cone_L2r2_segLast_wlast_no_off_nbr`**:
   For ALL `r ≥ 3`, `L = 2r + 2`, arbitrary off-cycle components of `G - (C ∪ H)`,
   if the last segment is `(a_last, u_last, w_last, i0)` and the other length-2
   segment `(a_j, u_j, w_j, b_j)` avoids `i0`, then for every `y ∉ C ∪ H`,
   **`¬ G.Adj (cyc (cPred i0)) y`**!
2. **`cone_L2r2_adj_segLast_wlast_nbrs_multi`**:
   Zero-`hsingle` upgrade of Module #135: EVERY neighbor of `cyc (cPred i0)` lies in
   `{cyc (cPred (cPred i0))} ∪ (Vatt \ {cyc a_last})`!
3. **`cone_L2r2_adj_segLast_exists_other_att_multi`**:
   Zero-`hsingle` upgrade of Module #135: if `cyc (cPred i0)` has at least 3 neighbors,
   there exists `k ∈ AttSet` with `k ≠ i0`, `k ≠ a_last`, and `G.Adj (cyc (cPred i0)) (cyc k)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoOffWLast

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
open ProofGen.Conjecture199.BJCompLemma6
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

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` mirror:**
When the last segment is `(alast, ulast, wlast, i0)` and the other length-2 segment
`(aj, uj, wj, bj)` avoids `i0`, `cyc wlast` has **NO off-cycle neighbor** `y ∉ C ∪ H` (Module #202)! -/
theorem cone_L2r2_segLast_wlast_no_off_nbr {G : SimpleGraph V} {L : ℕ}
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
    (hpos_bj : pos i0 bj + 1 < L)
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cPred (cPred i0))
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc (cPred i0)) y := by
  classical
  intro hadj
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hBC_sdiff_card : (B \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B C; omega
  have hBC_eq : B \ C = {cSucc aj, cPred (cPred i0)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huj
      · rw [Finset.mem_singleton.mp hx']; exact hulast
    · rw [Finset.card_pair hu_ne, hBC_sdiff_card]
  obtain ⟨u, ⟨huU, hyu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨k, hk_att, rfl⟩ := mem_USucc.mp huU
  have htB : cSucc k ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr hk_att)
  by_cases htC : cSucc k ∈ C
  · obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp htC
    have hji : j ≠ i0 := by
      intro he; subst he
      exact (Finset.mem_sdiff.mp hwlast).2 (hEq ▸ htB)
    have harc := arc_len2_of_off (fun he => hji (BJCompLemma4.cPred_injective' he).symm) hcyc hyC hyH
      hadj (by rwa [← hEq] at hyu)
    exact (no_arc_between_preds_of_component hmax hconn hdisj hji.symm
      (mem_AttSet.mp hi0A) (mem_AttSet.mp hjA)).false harc
  · have hmem : cSucc k ∈ ({cSucc aj, cPred (cPred i0)} : Finset (Fin L)) :=
      hBC_eq ▸ Finset.mem_sdiff.mpr ⟨htB, htC⟩
    rcases Finset.mem_insert.mp hmem with he | he
    · have he' : cSucc k = cSucc aj := he
      have hne_wu : cPred i0 ≠ cSucc aj := fun heq =>
        (Finset.mem_sdiff.mp hwlast).2 (heq ▸ (Finset.mem_sdiff.mp huj).1)
      have harc := arc_len2_of_off hne_wu hcyc hyC hyH hadj (by rwa [← he'])
      exact (cone_no_w0_arc_uj_of_len2 hmax hconn hdisj huniv haj_att hbj_att haj_ne hbj_ne
        hf3 hord (by omega)).false harc
    · have he' : cSucc k = cPred (cPred i0) := Finset.mem_singleton.mp he
      have hc : cSucc (cPred (cPred i0)) = cPred i0 := cSucc_cPred (cPred i0)
      exact false_of_insert_adj_cSucc hmax hyC (u := cPred (cPred i0))
        (by rw [← he']; exact hyu.symm) (by rw [hc]; exact hadj.symm)

/-- **Zero-`hsingle` upgrade of Module #135 (`cone_L2r2_adj_segLast_wlast_nbrs`, Module #202):**
Every neighbor of `cyc (cPred i0)` lies in `{cyc (cPred (cPred i0))} ∪ (Vatt \ {cyc alast})`. -/
theorem cone_L2r2_adj_segLast_wlast_nbrs_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 bprev alast : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hbp_att : AttIdx G cyc H bprev) (hal_att : AttIdx G cyc H alast)
    (hbp_ne : bprev ≠ i0) (hal_ne : alast ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hf3 : fdist bprev alast = 3)
    (hord : pos i0 bprev < pos i0 alast)
    (huprev : cSucc bprev ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc bprev ≠ cPred (cPred i0))
    (hwprev : cPred alast ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred alast ≠ cPred i0)
    {y : V} (hadj : G.Adj (cyc (cPred i0)) y) :
    y = cyc (cPred (cPred i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc alast) := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hno_al : ¬ G.Adj (cyc (cPred i0)) (cyc alast) := by
    have hL : 3 ≤ L := hmax.1.1
    have hsucc_al : cSucc alast = cPred (cPred i0) := by
      apply pos_injective i0
      have h1 : pos i0 (cPred i0) = L - 1 := BJCompLemma5.pos_cPred_self hL i0
      have h2 : pos i0 (cPred (cPred i0)) = L - 2 := by
        have hne : i0 ≠ cPred i0 := fun he => by
          have := congrArg (pos i0) he; rw [pos_self, h1] at this; omega
        have := pos_cPred_of_ne (base := i0) (a := cPred i0) hne
        change pos i0 (cPred (cPred i0)) = L - 2; omega
      have hne_s : cSucc alast ≠ i0 := fun he => by
        have : alast = cPred i0 := by rw [← cPred_cSucc alast, he]
        have := congrArg (pos i0) this; omega
      rw [pos_cSucc_of_ne (base := i0) hne_s]; omega
    obtain ⟨B⟩ := cone_L2r2_forces_u1_w2_arc_of_segLast hmax hconn hdisj hHno hHne
      (by omega) hshort hL2r2 htough huniv hbp_att hal_att hbp_ne hal_ne
      hf3 hord (by omega) huprev hulast hu_ne hwprev hwlast hw_ne
    exact cone_not_adj_wlast_alast_of_ulast_wprev_arc hmax hdisj hhH h0h halh (by omega) hpos_al
      (hsucc_al ▸ B)
  have hno_uprev : ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc bprev)) := fun hadj' => by
    have hne : cPred i0 ≠ cSucc bprev := fun he =>
      (Finset.mem_sdiff.mp hwlast).2 (he ▸ (Finset.mem_sdiff.mp huprev).1)
    let B : Arc G cyc H (cyc (cPred i0)) (cyc (cSucc bprev)) :=
      { p := Walk.cons hadj' Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hcyc.ne hne])
        interior := fun z hz h1 h2 => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> [exact absurd rfl h1; exact absurd rfl h2] }
    exact (cone_no_w0_arc_uj_of_len2 hmax hconn hdisj huniv hbp_att hal_att hbp_ne hal_ne
      hf3 hord (by omega)).false B
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hBC_sdiff_card : (B \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B C; omega
  have hBC_eq : B \ C = {cSucc bprev, cPred (cPred i0)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huprev
      · rw [Finset.mem_singleton.mp hx']; exact hulast
    · rw [Finset.card_pair hu_ne, hBC_sdiff_card]
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · have hpred : AttIdx G cyc H (cPred i0) := ⟨y, hyH, hadj⟩
    exact absurd (false_of_att_consec hmax hconn hdisj hpred
      (by rw [cSucc_cPred]; exact mem_AttSet.mp hi0A)) id
  · by_cases hyC : Cmem cyc y
    · obtain ⟨t, rfl⟩ := hyC
      rcases cycle_vertex_classify hmax (by omega) hAtt t with
        htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
      · refine Or.inr ⟨mem_Vatt.mpr ⟨t, htA, rfl⟩, ?_⟩
        intro he; exact hno_al (he ▸ hadj)
      · have htB : cSucc c ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)
        by_cases htC : cSucc c ∈ C
        · exfalso
          obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp htC
          have h1 : cyc (cPred i0) ∈ WPred G cyc H := mem_WPred.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
          have h2 : cyc (cSucc c) ∈ WPred G cyc H :=
            mem_WPred.mpr ⟨j, mem_AttSet.mp hj, congrArg cyc hEq⟩
          exact hW_indep h1 h2 (G.ne_of_adj hadj) hadj
        · have hmem : cSucc c ∈ ({cSucc bprev, cPred (cPred i0)} : Finset (Fin L)) :=
            hBC_eq ▸ Finset.mem_sdiff.mpr ⟨htB, htC⟩
          rcases Finset.mem_insert.mp hmem with he | he
          · exact absurd (he ▸ hadj) hno_uprev
          · exact Or.inl (congrArg cyc (Finset.mem_singleton.mp he))
      · exfalso
        have h1 : cyc (cPred i0) ∈ WPred G cyc H := mem_WPred.mpr ⟨i0, mem_AttSet.mp hi0A, rfl⟩
        have h2 : cyc (cPred c') ∈ WPred G cyc H := mem_WPred.mpr ⟨c', hnext.att_b, rfl⟩
        exact hW_indep h1 h2 (G.ne_of_adj hadj) hadj
      · have h4 := hkin.1
        have h3 := hshort c c' hnext
        omega
    · exact absurd hadj (cone_L2r2_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne
        hr3 halpha hshort hL2r2 huniv hi0A hbp_att hal_att hbp_ne hal_ne
        hf3 hord (by omega) hwlast hulast huprev hu_ne hyC hyH)

/-- **Zero-`hsingle` upgrade of Module #135 (`cone_L2r2_adj_segLast_exists_other_att`, Module #202):**
If `cyc (cPred i0)` has at least `3` neighbors, it is adjacent to some `k ∈ AttSet`
distinct from both `i0` and `alast`. -/
theorem cone_L2r2_adj_segLast_exists_other_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 bprev alast : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hbp_att : AttIdx G cyc H bprev) (hal_att : AttIdx G cyc H alast)
    (hbp_ne : bprev ≠ i0) (hal_ne : alast ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hf3 : fdist bprev alast = 3)
    (hord : pos i0 bprev < pos i0 alast)
    (huprev : cSucc bprev ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc bprev ≠ cPred (cPred i0))
    (hwprev : cPred alast ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred alast ≠ cPred i0)
    (hdeg3 : ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc (cPred i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ alast ∧ G.Adj (cyc (cPred i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg3
  have hlt : ({cyc (cPred (cPred i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cPred (cPred i0))) (b := cyc i0)
    omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_u : y ≠ cyc (cPred (cPred i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  have hadj := hS y hyS
  rcases cone_L2r2_adj_segLast_wlast_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
    hhH h0h halh hi0A huniv hbp_att hal_att hbp_ne hal_ne hpos_al hf3 hord
    huprev hulast hu_ne hwprev hwlast hw_ne hadj with hu | ⟨hV, hne_al⟩
  · exact absurd hu hy_ne_u
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_al (congrArg cyc he), hadj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoOffWLast
