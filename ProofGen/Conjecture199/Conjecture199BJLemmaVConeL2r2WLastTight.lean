import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2U0Tight
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMirror

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Unified `w_last` Tight Bounds (Module #213)

Exact mirror of **Module #212** (`BJLemmaVConeL2r2U0Tight`) for the last segment
`(alast, ulast, wlast, i0)` and ANY other length-2 segment `(aj, uj, wj, bj)`
(**BOTH** adjacent and non-adjacent, **ALL `r ≥ 3`**, **ZERO `hsingle`**):

1. **`cone_L2r2_not_wlast_bj_multi`**:
   Pairs Module #198 (`cone_L2r2_forces_u1_w2_arc_of_segLast`) with Module #212
   (`cone_not_adj_wlast_bj_of_ulast_wj_arc`) ⇒ **`¬ G.Adj (cyc (cPred i0)) (cyc bj)`**!
2. **`cone_L2r2_wlast_nbrs_tight_multi`**:
   Every neighbor of `cyc (cPred i0)` lies in
   `{cyc (cPred (cPred i0))} ∪ (Vatt \ {cyc bj})`!
3. **`cone_L2r2_wlast_exists_other_att_multi`**:
   If `cyc (cPred i0)` has at least `3` neighbors, there exists `k ∈ AttSet`
   with `k ≠ i0`, `k ≠ bj`, and `G.Adj (cyc (cPred i0)) (cyc k)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2WLastTight

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (adjacent OR non-adjacent!):**
`¬ G.Adj (cyc (cPred i0)) (cyc bj)` (Module #213). -/
theorem cone_L2r2_not_wlast_bj_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 alast aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cPred (cPred i0))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred bj ≠ cPred i0) :
    ¬ G.Adj (cyc (cPred i0)) (cyc bj) := by
  have hL : 3 ≤ L := hmax.1.1
  have hfd_eq := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord)
  have hpos_aj_ge1 : 1 ≤ pos i0 aj := by
    by_contra h0; exact haj_ne (pos_injective i0 (by rw [pos_self]; omega))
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
    (by omega) hshort hL2r2 htough huniv haj_att hbj_att haj_ne hbj_ne
    hf3 hord (by omega) huj hulast hu_ne hwj hwlast hw_ne
  exact cone_not_adj_wlast_bj_of_ulast_wj_arc hmax hdisj hhH h0h halh
    (by omega) hpos_al (by omega) hpos_bj_hi (hsucc_al ▸ B.symm)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (adjacent OR non-adjacent!):**
Every neighbor of `cyc (cPred i0)` lies in `{cyc (cPred (cPred i0))} ∪ (Vatt \ {cyc bj})`
(Module #213). -/
theorem cone_L2r2_wlast_nbrs_tight_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cPred (cPred i0))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred bj ≠ cPred i0)
    {y : V} (hadj : G.Adj (cyc (cPred i0)) y) :
    y = cyc (cPred (cPred i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc bj) := by
  have hno_bj : ¬ G.Adj (cyc (cPred i0)) (cyc bj) :=
    cone_L2r2_not_wlast_bj_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
      hhH h0h halh huniv haj_att hbj_att haj_ne hbj_ne hpos_al hpos_bj_hi hf3 hord
      huj hulast hu_ne hwj hwlast hw_ne
  have hsegLast : fdist alast i0 = 3 := by
    have hsum := fdist_add_fdist_eq (i := i0) (j := alast)
      (fun he => by rw [he, pos_self] at hpos_al; omega)
    change fdist i0 alast = L - 3 at hpos_al; omega
  rcases cone_short_segLast_wlast_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hlast_next hsegLast hadj with hu | hV
  · exact Or.inl hu
  · exact Or.inr ⟨hV, fun he => hno_bj (he ▸ hadj)⟩

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (adjacent OR non-adjacent!):**
If `cyc (cPred i0)` has at least `3` neighbors, it is adjacent to some
`k ∈ AttSet` distinct from both `i0` and `bj` (Module #213). -/
theorem cone_L2r2_wlast_exists_other_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cPred (cPred i0))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred bj ≠ cPred i0)
    (hdeg3 : ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc (cPred i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ bj ∧ G.Adj (cyc (cPred i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg3
  have hlt : ({cyc (cPred (cPred i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cPred (cPred i0))) (b := cyc i0)
    omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_u : y ≠ cyc (cPred (cPred i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  have hadj := hS y hyS
  rcases cone_L2r2_wlast_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
    hhH h0h halh huniv hlast_next haj_att hbj_att haj_ne hbj_ne hpos_al hpos_bj_hi hf3 hord
    huj hulast hu_ne hwj hwlast hw_ne hadj with hu | ⟨hV, hne_bj⟩
  · exact absurd hu hy_ne_u
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_bj (congrArg cyc he), hadj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2WLastTight
