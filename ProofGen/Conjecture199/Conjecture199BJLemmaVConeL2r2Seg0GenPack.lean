import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoWjAjGen
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoU0WjGen
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2U0Tight
import ProofGen.Conjecture199.Conjecture199BJCompArcIndep

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: General `seg0` `u0` Master Package (Module #242)

Generalizes **Module #226** (`BJLemmaVConeL2r2Seg0AdjPack`) from **adjacent**
`seg1` (`pos i0 aj = 3`) to **EVERY** length-2 segment `segj = (aj, uj, wj, bj)`
(**adjacent OR non-adjacent**, `3 ≤ pos i0 aj`, `fdist aj bj = 3`, `pos i0 aj < pos i0 bj`,
**ALL `r ≥ 3`**, `L = 2r + 2`, **ZERO `hsingle` assumption**):

- **`cone_L2r2_gen_seg0_u0_complete_pack_multi`**:
  Single master theorem bundling:
  1. `∀ y, G.Adj (cyc u0) y → y = cyc w0 ∨ (y ∈ Vatt ∧ y ≠ cyc aj)` (#212),
  2. `∀ y, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc u0) y` (#203),
  3. `¬ G.Adj (cyc u0) (cyc wj)` (**#240**, adjacent OR non-adjacent!),
  4. `IsEmpty (Arc u0 → uj)` (#200),
  5. `G.Adj (cyc u0) (cyc bj) → ¬ G.Adj (cyc wj) (cyc aj)` (**#238**, ALL `r ≥ 3`, adjacent OR non-adjacent!)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Seg0GenPack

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
open ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoWjAjGen
open ProofGen.Conjecture199.BJLemmaVConeL2r2NoU0WjGen
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` `u0` exclusion package for ANY length-2 segment `segj` (adjacent OR non-adjacent) in `L = 2r + 2`, ALL `r ≥ 3` (Module #242).** -/
theorem cone_L2r2_gen_seg0_u0_complete_pack_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 aj bj : Fin L} {h : V}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_aj_lo : 3 ≤ pos i0 aj)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc aj)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred bj) :
    (∀ y : V, G.Adj (cyc (cSucc i0)) y →
      y = cyc (cSucc (cSucc i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc aj)) ∧
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y) ∧
    (¬ G.Adj (cyc (cSucc i0)) (cyc (cPred bj))) ∧
    IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cSucc aj))) ∧
    (G.Adj (cyc (cSucc i0)) (cyc bj) → ¬ G.Adj (cyc (cPred bj)) (cyc aj)) := by
  have haj_ne : aj ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hbj_ne : bj ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  exact ⟨fun y hy =>
      cone_L2r2_u0_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
        hhH h0h ha1h huniv hi0_next haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3
        hord hu0 huj hu_ne hw0 hwj hw_ne hy,
    fun y hyC hyH =>
      cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next hpos_a1 hyC hyH,
    cone_L2r2_seg0_not_u0_wj_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
      hhH h0h ha1h huniv haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3 hord
      hu0 huj hu_ne hw0 hwj hw_ne,
    no_arc_between_succs_of_component hmax hconn hdisj haj_ne.symm hi0_next.att_a haj_att,
    fun hubj =>
      cone_L2r2_seg0_not_wj_aj_of_u0_bj_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
        hhH h0h ha1h huniv haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3 hord
        hu0 huj hu_ne hw0 hwj hw_ne hubj⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2Seg0GenPack
