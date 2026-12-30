import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2CaseSplit
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortOffFinal

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, `L = 2r + 2` Case 4 Master Pack (Module #250)

Combines **Module #228** (`cone_L2r2_case4_cross_arc_multi`) and **Module #222**
(`cone_short_off_walk_dichotomy_uncond`) into a single self-contained
zero-`hsingle` master pack for **Case 4** (`i0` between two length-1 segments:
`fdist i0 a1 = 2 ∧ fdist alast i0 = 2`, `L = 2r + 2`, forcing `r ≥ 4`, `L ≥ 10`):

- **`cone_L2r2_case4_master_pack_multi`**:
  1. `4 ≤ r ∧ 10 ≤ L`,
  2. `cSucc i0 ∈ B ∩ C ∧ cPred i0 ∈ B ∩ C` (with `cSucc i0 ≠ cPred i0`),
  3. `Nonempty (Arc u1 → w2) ∨ Nonempty (Arc u2 → w1)` (#228),
  4. Uniform off-cycle component Type I / Type II dichotomy (#222)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2Case4Pack

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeL2r2CaseSplit
open ProofGen.Conjecture199.BJLemmaVConeShortOffFinal
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` pack for `L = 2r + 2` Case 4 (`i0` between two length-1 segments) (Module #250).** -/
theorem cone_L2r2_case4_master_pack_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 alast u1 u2 w1 w2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hfd_r : fdist i0 a1 = 2)
    (hfd_l : fdist alast i0 = 2)
    (hu1 : u1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : u1 ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : w2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ w2) :
    4 ≤ (AttSet G cyc H).card ∧ 10 ≤ L ∧
    cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
    cPred i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
    (Nonempty (Arc G cyc H (cyc u1) (cyc w2)) ∨
     Nonempty (Arc G cyc H (cyc u2) (cyc w1))) ∧
    (∀ {y1 y2 : V} (p : G.Walk y1 y2),
      (∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) →
      (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
        G.Adj y1 (cyc t) ∧ G.Adj y2 (cyc t) ∧
        ∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc t) ∨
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
        Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b))))) := by
  obtain ⟨hr4, hL10, hs, hp, hcross⟩ :=
    cone_L2r2_case4_cross_arc_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
      hi0_next hlast_next hfd_r hfd_l hu1 hu2 hu_ne hw1 hw2 hw_ne
  refine ⟨hr4, hL10, hs, hp, hcross, fun p hoff => ?_⟩
  rcases cone_short_off_walk_dichotomy_uncond hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hlast_next p hoff with h1 | h2
  · obtain ⟨t, ht, h1t, h2t, hU, _⟩ := h1
    exact Or.inl ⟨t, ht, h1t, h2t, hU⟩
  · exact Or.inr h2

end ProofGen.Conjecture199.BJLemmaVConeL2r2Case4Pack
