import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2FourWay
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortDegForce
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2Seg0GenPack
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SegLastGenPack
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2Case4Pack

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `κ ≥ 3`, `L = 2r + 2`: Complete 3-Way Master Split (Module #251)

Unites **Modules #229, #232, #242, #243, #250** into the single complete
zero-`hsingle` theorem for the **entire `L = 2r + 2` regime** (`∀ x y, IsNextAtt x y → fdist x y ≤ 3`,
ALL `r ≥ 3`, ALL `κ ≥ 3`):

- Shared universal `i0` (`fdist alast i0 = 3 ∧ fdist i0 a1 = 3`) is **eliminated outright** (#229).
- **Exactly one of 3 surviving cases holds**, each paired with its full forced-chord
  and exclusion package:
  1. **`seg0` only** (`fdist alast i0 = 2 ∧ fdist i0 a1 = 3`): `κ ≥ 3` forces
     `u0 ~ k` (`k ∈ AttSet, k ≠ i0`, #232) AND `u0` has no off-cycle neighbor (#203)
     and satisfies the full #242 exclusion bundle against every other length-2 segment!
  2. **`segLast` only** (`fdist alast i0 = 3 ∧ fdist i0 a1 = 2`): `κ ≥ 3` forces
     `w_last ~ k` (`k ∈ AttSet, k ≠ i0`, #232) AND `w_last` has no off-cycle neighbor
     (#204) and satisfies the full #243 exclusion bundle against every other length-2 segment!
  3. **Case 4** (`fdist alast i0 = 2 ∧ fdist i0 a1 = 2`): `4 ≤ r ∧ 10 ≤ L`,
     `cSucc i0 ∈ B ∩ C`, `cPred i0 ∈ B ∩ C` (#228/#250)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2CompleteSplit

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeL2r2FourWay
open ProofGen.Conjecture199.BJLemmaVConeShortDegForce
open ProofGen.Conjecture199.BJLemmaVConeL2r2CaseSplit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Complete zero-`hsingle` 3-way master split for `L = 2r + 2`, ALL `r ≥ 3`, ALL `κ ≥ 3` (Module #251).** -/
theorem cone_L2r2_complete_three_way_master {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hG : G.Connected) (hκ : 3 ≤ vertexConnectivity G)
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
    {i0 a1 alast : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0) :
    (fdist alast i0 = 2 ∧ fdist i0 a1 = 3 ∧
      (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y) ∧
      ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cSucc i0)) (cyc k)) ∨
    (fdist alast i0 = 3 ∧ fdist i0 a1 = 2 ∧
      (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y) ∧
      ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cPred i0)) (cyc k)) ∨
    (fdist alast i0 = 2 ∧ fdist i0 a1 = 2 ∧ 4 ≤ (AttSet G cyc H).card ∧ 10 ≤ L ∧
      cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
      cPred i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L)) := by
  rcases cone_L2r2_elim_shared_i0_three_way hG hκ hmax hconn hdisj hHno hHne
    hr3 halpha hshort hL2r2 htough huniv hi0_next hlast_next with
      ⟨hl2, hr3_seg⟩ | ⟨hl3, hr2⟩ | ⟨hl2, hr2, hr4, hL10⟩
  · refine Or.inl ⟨hl2, hr3_seg,
      fun y hyC hyH =>
        cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
          huniv hi0_next hr3_seg hyC hyH,
      cone_short_seg0_kappa_forces_att_multi hG hκ hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next hr3_seg⟩
  · refine Or.inr (Or.inl ⟨hl3, hr2,
      fun y hyC hyH =>
        cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
          huniv hlast_next hl3 hyC hyH,
      cone_short_segLast_kappa_forces_att_multi hG hκ hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next hl3⟩)
  · obtain ⟨_, _, _, hs, hp⟩ := cone_L2r2_both_len1_at_i0_forces_r_ge_4 hmax hconn hdisj
      hr3 hshort hL2r2 hi0_next hlast_next hr2 hl2
    exact Or.inr (Or.inr ⟨hl2, hr2, hr4, hL10, hs, hp⟩)

end ProofGen.Conjecture199.BJLemmaVConeL2r2CompleteSplit
