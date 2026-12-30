import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoU0W1
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2U0Tight
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2AdjW1A1
import ProofGen.Conjecture199.Conjecture199BJCompArcIndep

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Complete Adjacent `seg0` `u0` Package (Module #226)

Packages **ALL** zero-`hsingle` exclusions for `u0 = cSucc i0` in the adjacent
`L = 2r + 2` case (`seg0 = (i0, u0, w0, a1)`, `seg1 = (a1, u1, w1, b1)`,
**ALL `r ≥ 3`**):

1. **`cone_L2r2_adj_seg0_no_u0_w1_edge_multi`**: `¬ G.Adj (cyc u0) (cyc w1)` (from #225).
2. **`cone_L2r2_adj_segLast_no_uprev_wlast_edge_multi`**: `¬ G.Adj (cyc uprev) (cyc wlast)` (from #225).
3. **`cone_L2r2_adj_seg0_u0_complete_pack_multi`**:
   Single master theorem bundling:
   - `∀ y, G.Adj (cyc u0) y → y = cyc w0 ∨ (y ∈ Vatt ∧ y ≠ cyc a1)` (#212),
   - `∀ y, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc u0) y` (#203),
   - `¬ G.Adj (cyc u0) (cyc w1)` (#225),
   - `IsEmpty (Arc u0 → u1)` (#200),
   - `IsEmpty (Arc u0 → w1)` (#225),
   - `G.Adj (cyc u0) (cyc b1) → ¬ G.Adj (cyc w1) (cyc a1)` (#210, for `r ≥ 4`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Seg0AdjPack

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
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoU0W1
open ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight
open ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Edge corollary of Module #225:** `¬ G.Adj (cyc (cSucc i0)) (cyc (cSucc (cSucc a1)))`. -/
theorem cone_L2r2_adj_seg0_no_u0_w1_edge_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 b1 : Fin L} {h : V}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_att : AttIdx G cyc H i0)
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred b1) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cSucc (cSucc a1))) := fun hadj =>
  (cone_L2r2_adj_seg0_no_u0w1_arc_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
    huniv hi0_att ha1_att hb1_att hpos_a1 hf3 hord hhH h0h ha1h
    hu0 hu1 hu_ne hw0 hw1 hw_ne).false (Arc.of_adj hadj)

/-- **Mirror edge corollary of Module #225:** `¬ G.Adj (cyc (cPred (cPred alast))) (cyc (cPred i0))`. -/
theorem cone_L2r2_adj_segLast_no_uprev_wlast_edge_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 bprev alast : Fin L} {h : V}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_att : AttIdx G cyc H i0)
    (hbprev_att : AttIdx G cyc H bprev)
    (halast_att : AttIdx G cyc H alast)
    (hpos_al : pos i0 alast = L - 3)
    (hf3 : fdist bprev alast = 3)
    (hord : pos i0 bprev < pos i0 alast)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huprev : cSucc bprev ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cSucc alast ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc bprev ≠ cSucc alast)
    (hwprev : cPred alast ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred alast ≠ cPred i0) :
    ¬ G.Adj (cyc (cPred (cPred alast))) (cyc (cPred i0)) := fun hadj =>
  (cone_L2r2_adj_segLast_no_uprev_wlast_arc_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
    huniv hi0_att hbprev_att halast_att hpos_al hf3 hord hhH h0h halh
    huprev hulast hu_ne hwprev hwlast hw_ne).false (Arc.of_adj hadj)

/-- **Master zero-`hsingle` `u0` exclusion package for adjacent `seg0` in `L = 2r + 2` (Module #226).** -/
theorem cone_L2r2_adj_seg0_u0_complete_pack_multi {G : SimpleGraph V} {L : ℕ}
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
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hb1_att : AttIdx G cyc H b1)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred b1) :
    (∀ y : V, G.Adj (cyc (cSucc i0)) y →
      y = cyc (cSucc (cSucc i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc a1)) ∧
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y) ∧
    (¬ G.Adj (cyc (cSucc i0)) (cyc (cSucc (cSucc a1)))) ∧
    IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc a1))) ∧
    IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1)))) ∧
    (4 ≤ (AttSet G cyc H).card →
      G.Adj (cyc (cSucc i0)) (cyc b1) →
      ¬ G.Adj (cyc (cPred b1)) (cyc a1)) := by
  have ha1_ne : a1 ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hb1_ne : b1 ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hno_arc := cone_L2r2_adj_seg0_no_u0w1_arc_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2
    htough huniv hi0_next.att_a hi0_next.att_b hb1_att hpos_a1 hf3 hord hhH h0h ha1h
    hu0 hu1 hu_ne hw0 hw1 hw_ne
  refine ⟨fun y hy =>
      cone_L2r2_u0_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
        hhH h0h ha1h huniv hi0_next hi0_next.att_b hb1_att ha1_ne hb1_ne hpos_a1 (by omega) hf3
        hord hu0 hu1 hu_ne hw0 hw1 hw_ne hy,
    fun y hyC hyH =>
      cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next hpos_a1 hyC hyH,
    fun hadj => hno_arc.false (Arc.of_adj hadj),
    no_arc_between_succs_of_component hmax hconn hdisj ha1_ne.symm hi0_next.att_a hi0_next.att_b,
    hno_arc,
    fun hr4 hub1 =>
      have hp_b1 : pos i0 b1 = 6 := by
        have := fdist_eq_sub_of_pos_le i0 a1 b1 (le_of_lt hord); omega
      cone_L2r2_adj_seg0_not_w1_a1_of_u0_b1_multi hmax hconn hdisj hHno hHne hr4 hshort hL2r2
        htough hhH h0h ha1h huniv hi0_next.att_b hb1_att ha1_ne hb1_ne hpos_a1 hp_b1 hf3 hu0 hu1
        hu_ne hw0 hw1 hw_ne hub1⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2Seg0AdjPack
