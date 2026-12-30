import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLTwoArc
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLTwoArcMirror
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Complete Exclusion of `Arc u0 → w1` and `Arc u_prev → w_last` (Module #225)

Pairs **Module #198** (`cone_L2r2_forces_u2_w1_arc_of_seg0` /
`cone_L2r2_forces_u1_w2_arc_of_segLast`) with **Modules #223 and #224**
(`cone_false_of_u0w1_and_u1w0_arc` / `cone_false_of_uprev_wlast_and_ulast_wprev_arc`):

1. **`cone_L2r2_adj_seg0_no_u0w1_arc_multi`**:
   In `L = 2r + 2`, ALL `r ≥ 3`, adjacent length-2 segments `(i0, u0, w0, a1)` and
   `(a1, u1, w1, b1)`, **ZERO `hsingle`**: **`IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1))))`**.
2. **`cone_L2r2_adj_segLast_no_uprev_wlast_arc_multi`**:
   Exact mirror for adjacent length-2 segments `(bprev, uprev, wprev, alast)` and
   `(alast, ulast, wlast, i0)`: **`IsEmpty (Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0)))`**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoU0W1

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeAllLTwoArc
open ProofGen.Conjecture199.BJLemmaVConeAllLTwoArcMirror
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`:**
`IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1))))` (Module #225). -/
theorem cone_L2r2_adj_seg0_no_u0w1_arc_multi {G : SimpleGraph V} {L : ℕ}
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
    IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc (cSucc a1)))) := by
  refine ⟨fun A => ?_⟩
  have hL7 : 7 ≤ L := by omega
  have ha1_ne : a1 ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hb1_ne : b1 ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  obtain ⟨B⟩ := cone_L2r2_forces_u2_w1_arc_of_seg0 hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv ha1_att hb1_att ha1_ne hb1_ne
    hf3 hord (by omega) hu0 hu1 hu_ne hw0 hw1 hw_ne
  exact cone_false_of_u0w1_and_u1w0_arc hmax hconn hdisj hi0_att ha1_att
    hL7 hpos_a1 hhH h0h ha1h A B

/-- **Exact mirror of `cone_L2r2_adj_seg0_no_u0w1_arc_multi` (Module #225):**
`IsEmpty (Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0)))`. -/
theorem cone_L2r2_adj_segLast_no_uprev_wlast_arc_multi {G : SimpleGraph V} {L : ℕ}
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
    IsEmpty (Arc G cyc H (cyc (cPred (cPred alast))) (cyc (cPred i0))) := by
  refine ⟨fun A => ?_⟩
  have hL7 : 7 ≤ L := by omega
  have hb_ne : bprev ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this
    have := fdist_eq_sub_of_pos_le i0 bprev alast (le_of_lt hord)
    have hL3 : 3 ≤ L := hmax.1.1
    omega
  have hal_ne : alast ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  obtain ⟨B⟩ := cone_L2r2_forces_u1_w2_arc_of_segLast hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv hbprev_att halast_att hb_ne hal_ne
    hf3 hord (by omega) huprev hulast hu_ne hwprev hwlast hw_ne
  exact cone_false_of_uprev_wlast_and_ulast_wprev_arc hmax hconn hdisj hi0_att halast_att
    hL7 hpos_al hhH h0h halh A B

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoU0W1
