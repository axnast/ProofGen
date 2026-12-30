import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoUjBjGen
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoUjWlastGen
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2WLastTight
import ProofGen.Conjecture199.Conjecture199BJCompArcIndep
import ProofGen.Conjecture199.Conjecture199BJCompLemma13RangeMulti

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: General `segLast` `w_last` Master Package (Module #243)

Exact mirror of **Module #242** (`BJLemmaVConeL2r2Seg0GenPack`), generalizing
**Module #227** (`BJLemmaVConeL2r2SegLastAdjPack`) from **adjacent** `segPrev`
to **EVERY** length-2 segment `segj = (aj, uj, wj, bj)` (**adjacent OR non-adjacent**,
`pos i0 bj ≤ L - 3`, `fdist aj bj = 3`, `pos i0 aj < pos i0 bj`, **ALL `r ≥ 3`**,
`L = 2r + 2`, **ZERO `hsingle` assumption**):

- **`cone_L2r2_gen_segLast_wlast_complete_pack_multi`**:
  Single master theorem bundling:
  1. `∀ y, G.Adj (cyc wlast) y → y = cyc ulast ∨ (y ∈ Vatt ∧ y ≠ cyc bj)` (#213),
  2. `∀ y, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc wlast) y` (#204),
  3. `¬ G.Adj (cyc uj) (cyc wlast)` (**#241**, adjacent OR non-adjacent!),
  4. `IsEmpty (Arc wj → wlast)` (#200),
  5. `G.Adj (cyc wlast) (cyc aj) → ¬ G.Adj (cyc uj) (cyc bj)` (**#239**, ALL `r ≥ 3`, adjacent OR non-adjacent!)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SegLastGenPack

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeL2r2WLastTight
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoUjBjGen
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoUjWlastGen
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` `w_last` exclusion package for ANY length-2 segment `segj` (adjacent OR non-adjacent) in `L = 2r + 2`, ALL `r ≥ 3` (Module #243).** -/
theorem cone_L2r2_gen_segLast_wlast_complete_pack_multi {G : SimpleGraph V} {L : ℕ}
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
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (haj_ne : aj ≠ i0)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cSucc alast)
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred bj ≠ cPred i0) :
    (∀ y : V, G.Adj (cyc (cPred i0)) y →
      y = cyc (cPred (cPred i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc bj)) ∧
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y) ∧
    (¬ G.Adj (cyc (cSucc aj)) (cyc (cPred i0))) ∧
    IsEmpty (Arc G cyc H (cyc (cPred bj)) (cyc (cPred i0))) ∧
    (G.Adj (cyc (cPred i0)) (cyc aj) → ¬ G.Adj (cyc (cSucc aj)) (cyc bj)) := by
  have hL : 3 ≤ L := hmax.1.1
  have hal_ne : alast ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hbj_ne : bj ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this
    have := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord); omega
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
  have hforced := BJLemmaVConeU0WArc.cone_no_w0_arc_uj_of_len2 hmax hconn hdisj
    huniv haj_att hbj_att haj_ne hbj_ne hf3 hord (by omega)
  have hB_ne : Nonempty (Arc G cyc H (cyc (cSucc alast)) (cyc (cPred bj))) := by
    have hcross := BJCompLemma13RangeMulti.short_len_2r_add_2_cross_arc_multi
      hmax hconn hdisj hHno hHne (by omega) hshort hL2r2 htough huj hulast hu_ne hwj hwlast hw_ne
    rcases hcross with A | B
    · exact False.elim (A.elim fun a => hforced.false a.symm)
    · exact B
  obtain ⟨B⟩ := hB_ne
  refine ⟨fun y hy =>
      cone_L2r2_wlast_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
        hhH h0h halh huniv hlast_next haj_att hbj_att haj_ne hbj_ne hpos_al hpos_bj_hi hf3
        hord huj (hsucc_al ▸ hulast) (hsucc_al ▸ hu_ne) hwj hwlast hw_ne hy,
    fun y hyC hyH =>
      cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next (by
          have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := alast) hal_ne.symm
          change pos i0 alast + fdist alast i0 = L at hsum; omega) hyC hyH,
    cone_not_adj_uj_wlast_of_ulast_wj_arc hmax hdisj hhH h0h halh (by omega) hpos_al hpos_bj_hi
      hf3 hord haj_ne B,
    no_arc_between_preds_of_component hmax hconn hdisj hbj_ne hbj_att hlast_next.att_b,
    fun hwaj =>
      cone_not_adj_uj_bj_of_wlast_aj_and_ulast_wj_arc hmax hdisj hhH h0h halh (by omega) hpos_al
        hpos_bj_hi hf3 hord haj_ne B hwaj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2SegLastGenPack
