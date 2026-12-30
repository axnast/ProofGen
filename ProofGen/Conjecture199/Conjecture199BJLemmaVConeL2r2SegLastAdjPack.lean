import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoU0W1
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2WLastTight
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2AdjW1A1Mirror
import ProofGen.Conjecture199.Conjecture199BJCompArcIndep

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Complete Adjacent `segLast` `w_last` Package (Module #227)

Exact mirror of **Module #226** (`BJLemmaVConeL2r2Seg0AdjPack`), packaging ALL
zero-`hsingle` exclusions for `w_last = cPred i0` in the adjacent `L = 2r + 2`
case (`segPrev = (bprev, uprev, wprev, alast)`, `segLast = (alast, ulast, wlast, i0)`,
**ALL `r ≥ 3`**):

- **`cone_L2r2_adj_segLast_wlast_complete_pack_multi`**:
  Single master theorem bundling:
  - `∀ y, G.Adj (cyc wlast) y → y = cyc ulast ∨ (y ∈ Vatt ∧ y ≠ cyc alast)` (#213),
  - `∀ y, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc wlast) y` (#204),
  - `¬ G.Adj (cyc uprev) (cyc wlast)` (#225),
  - `IsEmpty (Arc wprev → wlast)` (#200),
  - `IsEmpty (Arc uprev → wlast)` (#225),
  - `G.Adj (cyc wlast) (cyc bprev) → ¬ G.Adj (cyc uprev) (cyc alast)` (#214, for `r ≥ 4`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SegLastAdjPack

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
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoU0W1
open ProofGen.Conjecture199.BJLemmaVConeL2r2WLastTight
open ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1Mirror
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` `w_last` exclusion package for adjacent `segLast` in `L = 2r + 2` (Module #227).** -/
theorem cone_L2r2_adj_segLast_wlast_complete_pack_multi {G : SimpleGraph V} {L : ℕ}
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
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hbp_att : AttIdx G cyc H bprev)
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
    (∀ y : V, G.Adj (cyc (cPred i0)) y →
      y = cyc (cPred (cPred i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc alast)) ∧
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y) ∧
    (¬ G.Adj (cyc (cPred (cPred alast))) (cyc (cPred i0))) ∧
    IsEmpty (Arc G cyc H (cyc (cPred alast)) (cyc (cPred i0))) ∧
    IsEmpty (Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0))) ∧
    (4 ≤ (AttSet G cyc H).card →
      G.Adj (cyc (cPred i0)) (cyc bprev) →
      ¬ G.Adj (cyc (cSucc bprev)) (cyc alast)) := by
  have hL : 3 ≤ L := hmax.1.1
  have hal_ne : alast ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hbp_ne : bprev ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this
    have := fdist_eq_sub_of_pos_le i0 bprev alast (le_of_lt hord); omega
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
  have hno_arc := cone_L2r2_adj_segLast_no_uprev_wlast_arc_multi hmax hconn hdisj hHno hHne
    hr3 hshort hL2r2 htough huniv hlast_next.att_b hbp_att hlast_next.att_a hpos_al hf3 hord
    hhH h0h halh huprev hulast hu_ne hwprev hwlast hw_ne
  refine ⟨fun y hy =>
      cone_L2r2_wlast_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
        hhH h0h halh huniv hlast_next hbp_att hlast_next.att_a hbp_ne hal_ne hpos_al (by omega) hf3
        hord huprev (hsucc_al ▸ hulast) (hsucc_al ▸ hu_ne) hwprev hwlast hw_ne hy,
    fun y hyC hyH =>
      cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next (by
          have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := alast) hal_ne.symm
          change pos i0 alast + fdist alast i0 = L at hsum; omega) hyC hyH,
    fun hadj => hno_arc.false (Arc.of_adj hadj),
    no_arc_between_preds_of_component hmax hconn hdisj hal_ne hlast_next.att_a hlast_next.att_b,
    hno_arc,
    fun hr4 hwbp =>
      have hp_bp : pos i0 bprev = L - 6 := by
        have := fdist_eq_sub_of_pos_le i0 bprev alast (le_of_lt hord); omega
      cone_L2r2_adj_segLast_not_uprev_alast_of_wlast_bprev_multi hmax hconn hdisj hHno hHne hr4
        hshort hL2r2 htough hhH h0h halh huniv hbp_att hlast_next.att_a hbp_ne hal_ne hpos_al
        hp_bp hf3 huprev (hsucc_al ▸ hulast) (hsucc_al ▸ hu_ne) hwprev hwlast hw_ne hwbp⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2SegLastAdjPack
