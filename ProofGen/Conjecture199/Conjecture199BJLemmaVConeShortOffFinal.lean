import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortOffComp

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`: Unconditional Short-Segment Off-Cycle Component Structure (Module #222)

Discharges BOTH `hseg0_no_off` (via **Module #203**, `cone_short_seg0_u0_no_off_nbr`)
and `hsegLast_no_off` (via **Module #204**, `cone_short_segLast_wlast_no_off_nbr`)
in **Module #221** (`BJLemmaVConeShortOffComp`), yielding the final self-contained
zero-`hsingle` off-cycle component structure theorem for the **entire** short-segment
regime (`∀ x z, IsNextAtt G cyc H x z → fdist x z ≤ 3`, ALL `r ≥ 3`,
ALL `L ∈ [2r + 2, 3r]`):

1. **`cone_short_off_vertex_dichotomy_uncond`**
2. **`cone_short_off_walk_dichotomy_uncond`**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortOffFinal

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeShortOffComp
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Self-contained zero-`hsingle` short-segment off-cycle vertex dichotomy (Module #222):**
No manual `hseg0_no_off` / `hsegLast_no_off` hypotheses needed — discharged by #203 and #204. -/
theorem cone_short_off_vertex_dichotomy_uncond {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y (cyc t)) ∨
    (∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      fdist a c = 3 ∧ fdist c' b = 3 ∧
      cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L) ∧
      cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L) ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y (cyc (cSucc a)) ∧ G.Adj y (cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))) :=
  cone_short_off_vertex_dichotomy hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hlast_next
    (fun hfd y hyC hyH =>
      cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next hfd hyC hyH)
    (fun hfd y hyC hyH =>
      cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next hfd hyC hyH)
    hyC hyH

/-- **Self-contained zero-`hsingle` short-segment off-cycle component dichotomy (Module #222):**
No manual `hseg0_no_off` / `hsegLast_no_off` hypotheses needed — discharged by #203 and #204. -/
theorem cone_short_off_walk_dichotomy_uncond {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3)
    {i0 a1 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y1 (cyc t) ∧ G.Adj y2 (cyc t) ∧
      (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc t) ∧
      (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc t)) ∨
    (∃ a b c c' : Fin L,
      IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
      fdist a c = 3 ∧ fdist c' b = 3 ∧
      cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L) ∧
      cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L) ∧
      a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
      G.Adj y1 (cyc (cSucc a)) ∧ G.Adj y1 (cyc (cPred b)) ∧
      G.Adj y2 (cyc (cSucc a)) ∧ G.Adj y2 (cyc (cPred b)) ∧
      (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc (cSucc a)) ∧
      (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc (cPred b)) ∧
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))) :=
  cone_short_off_walk_dichotomy hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hlast_next
    (fun hfd y hyC hyH =>
      cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next hfd hyC hyH)
    (fun hfd y hyC hyH =>
      cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next hfd hyC hyH)
    p hoff

end ProofGen.Conjecture199.BJLemmaVConeShortOffFinal
