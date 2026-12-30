import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2Adj

/-!
# WOWII Conjecture 199 — Mirror All-`r` `L = 2r + 2` Adjacent-Segment `w_last` Isolation (Module #135)

Exact mirror of Module #134 (`BJLemmaVConeL2r2Adj`) for the last segment at
`i0`, gluing Module #127 (`cone_L2r2_forces_u1_w2_of_segLast`), Module #124
(`cone_no_w0_adj_uj_of_len2`), and Module #131
(`cone_not_adj_wlast_alast_of_ulast_wprev`) for **ALL `r ≥ 3`** in `Cone G`,
`L = 2r + 2`:

Suppose the two length-2 segments are adjacent ending at `i0`:
- Segment prev: `(b_prev, u_prev, w_prev, a_last)` (`fdist b_prev a_last = 3`),
- Segment last: `(a_last, u_last, w_last, i0)` (`pos i0 a_last = L - 3`).

Then:
1. **`cone_L2r2_adj_segLast_not_wlast_alast`**: `u_last ~ w_prev` is forced by
   #127, so **`¬ G.Adj (cyc w_last) (cyc a_last)`** is forced by #131!
2. **`cone_L2r2_adj_segLast_wlast_nbrs`**: under `hsingle`, EVERY neighbor of
   `cyc w_last` lies in `{cyc u_last} ∪ (Vatt \ {cyc a_last})`!
3. **`cone_L2r2_adj_segLast_exists_other_att`**: if `cyc w_last` has degree
   `≥ 3`, then there exists `k ∈ AttSet` with `k ≠ i0`, `k ≠ a_last`, and
   `G.Adj (cyc w_last) (cyc k)`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2AdjMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJLemmaVConeW0U
open ProofGen.Conjecture199.BJLemmaVConeL2r2Force
open ProofGen.Conjecture199.BJLemmaVConePairMirror
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Mirror all-`r` `L = 2r + 2` adjacent-segment obstruction (Module #135):**
`¬ G.Adj (cyc (cPred i0)) (cyc a_last)`. -/
theorem cone_L2r2_adj_segLast_not_wlast_alast {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 bprev alast : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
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
    (hw_ne : cPred alast ≠ cPred i0) :
    ¬ G.Adj (cyc (cPred i0)) (cyc alast) := by
  have hulast_wp : G.Adj (cyc (cPred (cPred i0))) (cyc (cPred alast)) :=
    cone_L2r2_forces_u1_w2_of_segLast hmax hconn hdisj hHne (by omega) hshort hL2r2
      hsingle htough huniv hbp_att hal_att hbp_ne hal_ne hf3 hord (by omega)
      huprev hulast hu_ne hwprev hwlast hw_ne
  exact cone_not_adj_wlast_alast_of_ulast_wprev hmax hdisj (by omega) hhH h0h halh hpos_al hulast_wp

/-- **Mirror all-`r` `L = 2r + 2` adjacent-segment `w_last` neighbor containment (Module #135):**
Every neighbor of `cyc (cPred i0)` lies in `{cyc (cPred (cPred i0))} ∪ (Vatt \ {cyc a_last})`. -/
theorem cone_L2r2_adj_segLast_wlast_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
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
  have hno_al : ¬ G.Adj (cyc (cPred i0)) (cyc alast) :=
    cone_L2r2_adj_segLast_not_wlast_alast hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle htough
      hhH h0h halh huniv hbp_att hal_att hbp_ne hal_ne hpos_al hf3 hord
      huprev hulast hu_ne hwprev hwlast hw_ne
  have hno_uprev : ¬ G.Adj (cyc (cPred i0)) (cyc (cSucc bprev)) :=
    cone_no_w0_adj_uj_of_len2 hmax hconn hdisj huniv hbp_att hal_att hbp_ne hal_ne
      hf3 hord (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hid := ProofGen.Conjecture199.BJCompLemma13Cards.short_cycle_len_eq
    hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hBC_sdiff_card : (B \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B C
    omega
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
  · obtain ⟨t, rfl⟩ := hsingle y hyH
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

/-- **Mirror all-`r` `L = 2r + 2` forced attachment edge for `w_last` (Module #135):**
If `cyc (cPred i0)` has at least `3` neighbors, it must be adjacent to some
attachment `k ∈ AttSet` distinct from both `i0` and `a_last`. -/
theorem cone_L2r2_adj_segLast_exists_other_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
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
  rcases cone_L2r2_adj_segLast_wlast_nbrs hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle htough
    hhH h0h halh hi0A huniv hbp_att hal_att hbp_ne hal_ne hpos_al hf3 hord
    huprev hulast hu_ne hwprev hwlast hw_ne hadj with hu | ⟨hV, hne_al⟩
  · exact absurd hu hy_ne_u
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_al (congrArg cyc he), hadj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2AdjMirror
