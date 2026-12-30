import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortRGe4
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2CompleteSplit
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortOffFinal
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLen2Pack

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Master Theorem for the ENTIRE `Cone G` Short-Segment Regime (Module #252)

Unites **ALL** zero-`hsingle` short-segment closures (**#222, #230, #231, #232,
#248, #251**) into a single master theorem covering **ALL `r ≥ 3`**, **ALL `κ ≥ 3`**,
and **ALL `L ∈ [2r + 2, 3r]`**:

- **`cone_short_regime_master`**:
  1. Unconditionally eliminates `r = 3` (`L = 6, 7, 8, 9`) via **#230**, forcing
     **`4 ≤ |AttSet|`**, **`10 ≤ L`**, and **`2r + 2 ≤ L ≤ 3r`** (#231).
  2. Uniform off-cycle component dichotomy across ALL `L ∈ [2r + 2, 3r]` (#222).
  3. **Exact split**:
     - **Either `L = 2r + 2`** and one of the 3 surviving cases of **#251** holds
       (`seg0` only + forced `u0 ~ k`, `segLast` only + forced `w_last ~ k`, or
       Case 4 with `cSucc i0, cPred i0 ∈ B ∩ C`),
     - **Or `2r + 2 < L < 3r`** (mixed length-1 and length-2 segments with `r ≥ 4`),
     - **Or `L = 3r`** (all segments length 2, covered by **#248**)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeShortRGe4
open ProofGen.Conjecture199.BJLemmaVConeL2r2CompleteSplit
open ProofGen.Conjecture199.BJLemmaVConeShortOffFinal
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` theorem for the ENTIRE `Cone G` short-segment regime (Module #252).** -/
theorem cone_short_regime_master {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected)
    (hκ : 3 ≤ vertexConnectivity G)
    (hκ_eq : (AttSet G cyc H).card = 3 → vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G)
    {i0 a1 alast : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv0 : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc i0) h)
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hdeg2 : ∀ i : Fin L, i ≠ i0 →
      ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc i) y)
    (hconn_m : ∀ i : Fin L, i ≠ i0 →
      (G.induce (({cyc i0, cyc i} : Finset V) : Set V)ᶜ).Connected) :
    4 ≤ (AttSet G cyc H).card ∧
    10 ≤ L ∧
    2 * (AttSet G cyc H).card + 2 ≤ L ∧
    L ≤ 3 * (AttSet G cyc H).card ∧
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
        Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b))))) ∧
    ((L = 2 * (AttSet G cyc H).card + 2 ∧
      ((fdist alast i0 = 2 ∧ fdist i0 a1 = 3 ∧
          (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y) ∧
          ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cSucc i0)) (cyc k)) ∨
       (fdist alast i0 = 3 ∧ fdist i0 a1 = 2 ∧
          (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y) ∧
          ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cPred i0)) (cyc k)) ∨
       (fdist alast i0 = 2 ∧ fdist i0 a1 = 2 ∧
          cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
          cPred i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L)))) ∨
     (2 * (AttSet G cyc H).card + 2 < L ∧ L < 3 * (AttSet G cyc H).card) ∨
     L = 3 * (AttSet G cyc H).card) := by
  obtain ⟨hr4, hL10, hlo, hhi, hsplit⟩ :=
    cone_short_forces_r_ge_4_L_ge_10_multi hmax hconn hdisj hHno hG hκ hκ_eq hHne
      hr3 halpha hshort htough hi0A huniv0 hunivH hi0_next hlast_next hdeg2 hconn_m
  refine ⟨hr4, hL10, hlo, hhi, ?_, ?_⟩
  · intro y1 y2 p hoff
    rcases cone_short_off_walk_dichotomy_uncond hmax hconn hdisj hHno hHne hr3 halpha hshort
      huniv0 hi0_next hlast_next p hoff with h1 | h2
    · obtain ⟨t, ht, h1t, h2t, hU, _⟩ := h1
      exact Or.inl ⟨t, ht, h1t, h2t, hU⟩
    · exact Or.inr h2
  · by_cases hL2r2 : L = 2 * (AttSet G cyc H).card + 2
    · left; refine ⟨hL2r2, ?_⟩
      rcases cone_L2r2_complete_three_way_master hG hκ hmax hconn hdisj hHno hHne
        hr3 halpha hshort hL2r2 htough huniv0 hi0_next hlast_next with h1 | h2 | ⟨hl, hr, _, _, hs, hp⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hl, hr, hs, hp⟩)
    · by_cases hL3r : L = 3 * (AttSet G cyc H).card
      · exact Or.inr (Or.inr hL3r)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

end ProofGen.Conjecture199.BJLemmaVConeShortMaster
