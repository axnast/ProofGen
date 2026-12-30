import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0Iso

/-!
# WOWII Conjecture 199 — All-`r` Forced Cross-Edge Direction in `Cone G`, `L = 2r + 2` (Module #127)

Combines Module #118 (`short_len_2r_add_2_cross_edge`), Module #123
(`cone_no_u0_adj_wj_of_len2`), and Module #124 (`cone_no_w0_adj_uj_of_len2`)
for **ALL `r ≥ 3`** in `Cone G`:

1. **`cone_L2r2_forces_u2_w1_of_seg0`**:
   In `L = 2r + 2` (`r ≥ 3`, short-segment regime, single component `H`,
   `NotInK G`, universal `cyc i0`), if `u1 = cSucc i0` and the other length-2
   segment `(a, u2, w2, b)` avoids `i0` (`1 < pos i0 a < pos i0 b < L`), then
   `u1 ~ w2` is forbidden by #123, so **`G.Adj (cyc u2) (cyc w1)` is forced!**

2. **`cone_L2r2_forces_u1_w2_of_segLast`**:
   Symmetrically, if `w2 = cPred i0` and the other length-2 segment
   `(a, u1, w1, b)` avoids `i0` (`pos i0 a < pos i0 b < L - 1`), then
   `w2 ~ u1` is forbidden by #124, so **`G.Adj (cyc u1) (cyc w2)` is forced!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Force

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13CrossEdge
open ProofGen.Conjecture199.BJLemmaVConeU0W
open ProofGen.Conjecture199.BJLemmaVConeW0U
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` forced cross-edge in `Cone G`, `L = 2r + 2` (seg 0 case, Module #127):**
If `u1 = cSucc i0` and the other length-2 segment `(a, u2, w2, b)` avoids `i0`,
then **`G.Adj (cyc u2) (cyc w1)`** is forced unconditionally! -/
theorem cone_L2r2_forces_u2_w1_of_seg0 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 a b u2 w1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a) (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_u0 : 1 < pos i0 a)
    (hu1 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ cPred b) :
    G.Adj (cyc u2) (cyc w1) := by
  have hcross := short_len_2r_add_2_cross_edge hmax hconn hdisj hHne hr2 hshort hL2r2
    hsingle htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hno := cone_no_u0_adj_wj_of_len2 hmax hconn hdisj huniv ha_att hb_att ha_ne hb_ne
    hf3 hord hpos_u0
  exact hcross.resolve_left hno

/-- **All-`r` forced cross-edge in `Cone G`, `L = 2r + 2` (last-seg case, Module #127):**
If `w2 = cPred i0` and the other length-2 segment `(a, u1, w1, b)` avoids `i0`,
then **`G.Adj (cyc u1) (cyc w2)`** is forced unconditionally! -/
theorem cone_L2r2_forces_u1_w2_of_segLast {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {i0 a b u2 w1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a) (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_w0 : pos i0 b < L - 1)
    (hu1 : cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ cPred i0) :
    G.Adj (cyc u2) (cyc w1) := by
  have hcross := short_len_2r_add_2_cross_edge hmax hconn hdisj hHne hr2 hshort hL2r2
    hsingle htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hno := cone_no_w0_adj_uj_of_len2 hmax hconn hdisj huniv ha_att hb_att ha_ne hb_ne
    hf3 hord hpos_w0
  exact hcross.resolve_left (fun h => hno h.symm)

end ProofGen.Conjecture199.BJLemmaVConeL2r2Force