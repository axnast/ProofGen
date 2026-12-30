import ProofGen.Conjecture199.Conjecture199BJLemmaVConeAllLen2OffComp
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortDegForce
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeSeg0Swap
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeSegLastSwap

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 3r`: Master Structural Pack (Module #248)

Combines **Modules #203, #204, #220, #232, #244, #245** into a single
self-contained zero-`hsingle` master pack for the **`L = 3r` (all segments length 2)**
regime (`∀ a b, IsNextAtt a b → fdist a b = 3`, ALL `r ≥ 3`, ALL `κ ≥ 3`):

- **`cone_all_len2_master_pack_multi`**:
  1. `u0` has **no** off-cycle neighbor (`#203`) and every neighbor lies in `{w0} ∪ Vatt` (`#203`),
  2. `w_last` has **no** off-cycle neighbor (`#204`) and every neighbor lies in `{u_last} ∪ Vatt` (`#204`),
  3. `κ(G) ≥ 3` forces `k1 ∈ AttSet, k1 ≠ i0` with `u0 ~ k1`, AND `w0 ≁ cSucc k1`, `w0 ≁ cPred k1` (whenever `3 ≤ pos i0 k1 ≤ L - 2` / `4 ≤ pos i0 k1`, `#232 + #244`),
  4. `κ(G) ≥ 3` forces `k2 ∈ AttSet, k2 ≠ i0` with `w_last ~ k2`, AND `u_last ≁ cPred k2`, `u_last ≁ cSucc k2` (whenever `1 ≤ pos i0 k2 ≤ L - 3` / `pos i0 k2 + 4 ≤ L`, `#232 + #245`),
  5. Every connected component of `G - (C ∪ H)` attaches uniformly to a single fixed pair `(u_a, w_b)` of distinct non-`i0` length-2 segments with `Nonempty (Arc u_a → w_b)` (`#220`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllLen2Pack

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeAllLen2OffComp
open ProofGen.Conjecture199.BJLemmaVConeShortDegForce
open ProofGen.Conjecture199.BJLemmaVConeSeg0Swap
open ProofGen.Conjecture199.BJLemmaVConeSegLastSwap
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` structural pack for `L = 3r` (all segments length 2), ALL `r ≥ 3`, ALL `κ ≥ 3` (Module #248).** -/
theorem cone_all_len2_master_pack_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hG : G.Connected) (hκ : 3 ≤ vertexConnectivity G)
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {i0 a1 alast : Fin L} {h1 h2 : V}
    (hh1H : h1 ∈ H) (h0h1 : G.Adj (cyc i0) h1) (ha1h1 : G.Adj (cyc a1) h1)
    (hh2H : h2 ∈ H) (h0h2 : G.Adj (cyc i0) h2) (halh2 : G.Adj (cyc alast) h2)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hall3 : ∀ a c : Fin L, IsNextAtt G cyc H a c → fdist a c = 3) :
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cSucc i0)) y) ∧
    (∀ y : V, G.Adj (cyc (cSucc i0)) y → y = cyc (cSucc (cSucc i0)) ∨ y ∈ Vatt G cyc H) ∧
    (∀ y : V, ¬ Cmem cyc y → y ∉ H → ¬ G.Adj (cyc (cPred i0)) y) ∧
    (∀ y : V, G.Adj (cyc (cPred i0)) y → y = cyc (cPred (cPred i0)) ∨ y ∈ Vatt G cyc H) ∧
    (∃ k1 ∈ AttSet G cyc H, k1 ≠ i0 ∧ G.Adj (cyc (cSucc i0)) (cyc k1) ∧
      (3 ≤ pos i0 k1 → pos i0 k1 + 1 < L → ¬ G.Adj (cyc (cPred a1)) (cyc (cSucc k1))) ∧
      (4 ≤ pos i0 k1 → ¬ G.Adj (cyc (cPred a1)) (cyc (cPred k1)))) ∧
    (∃ k2 ∈ AttSet G cyc H, k2 ≠ i0 ∧ G.Adj (cyc (cPred i0)) (cyc k2) ∧
      (2 ≤ pos i0 k2 → pos i0 k2 + 3 ≤ L → ¬ G.Adj (cyc (cSucc alast)) (cyc (cPred k2))) ∧
      (1 ≤ pos i0 k2 → pos i0 k2 + 4 ≤ L → ¬ G.Adj (cyc (cSucc alast)) (cyc (cSucc k2)))) ∧
    (∀ {y1 y2 : V} (p : G.Walk y1 y2),
      (∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) →
      ∃ a b c c' : Fin L,
        IsNextAtt G cyc H a c ∧ IsNextAtt G cyc H c' b ∧
        a ≠ i0 ∧ b ≠ i0 ∧ a ≠ c' ∧
        G.Adj y1 (cyc (cSucc a)) ∧ G.Adj y1 (cyc (cPred b)) ∧
        G.Adj y2 (cyc (cSucc a)) ∧ G.Adj y2 (cyc (cPred b)) ∧
        (∀ u ∈ USucc G cyc H, G.Adj y2 u → u = cyc (cSucc a)) ∧
        (∀ w ∈ WPred G cyc H, G.Adj y2 w → w = cyc (cPred b)) ∧
        Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))) := by
  have hshort : ∀ x z : Fin L, IsNextAtt G cyc H x z → fdist x z ≤ 3 :=
    fun x z hxz => le_of_eq (hall3 x z hxz)
  have hpos_a1 : pos i0 a1 = 3 := hall3 i0 a1 hi0_next
  have hpos_al : pos i0 alast = L - 3 := by
    have hfd : fdist alast i0 = 3 := hall3 alast i0 hlast_next
    have hsum := BJCompLemma6.fdist_add_fdist_eq (i := i0) (j := alast) hlast_next.ne.symm
    change pos i0 alast + fdist alast i0 = L at hsum; omega
  obtain ⟨k1, hk1A, hk1ne, hk1adj⟩ :=
    cone_short_seg0_kappa_forces_att_multi hG hκ hmax hconn hdisj hHno hHne
      hr3 halpha hshort huniv hi0_next (hall3 i0 a1 hi0_next)
  obtain ⟨k2, hk2A, hk2ne, hk2adj⟩ :=
    cone_short_segLast_kappa_forces_att_multi hG hκ hmax hconn hdisj hHno hHne
      hr3 halpha hshort huniv hlast_next (hall3 alast i0 hlast_next)
  refine ⟨fun y hyC hyH =>
      cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next (hall3 i0 a1 hi0_next) hyC hyH,
    fun y hy =>
      cone_short_seg0_u0_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hi0_next (hall3 i0 a1 hi0_next) hy,
    fun y hyC hyH =>
      cone_short_segLast_wlast_no_off_nbr hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next (hall3 alast i0 hlast_next) hyC hyH,
    fun y hy =>
      cone_short_segLast_wlast_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
        huniv hlast_next (hall3 alast i0 hlast_next) hy,
    ⟨k1, hk1A, hk1ne, hk1adj,
      fun hlo hhi => cone_seg0_not_u0_k_and_w0_cSucc_k hmax hdisj hh1H h0h1 ha1h1 hpos_a1 hlo hhi hk1adj,
      fun hlo => cone_seg0_not_u0_k_and_w0_cPred_k hmax hdisj hh1H h0h1 ha1h1 hpos_a1 hlo hk1adj⟩,
    ⟨k2, hk2A, hk2ne, hk2adj,
      fun hlo hhi => cone_segLast_not_wlast_k_and_ulast_cPred_k hmax hdisj hh2H h0h2 halh2 hpos_al hlo hhi hk2adj,
      fun hlo hhi => cone_segLast_not_wlast_k_and_ulast_cSucc_k hmax hdisj hh2H h0h2 halh2 hpos_al hlo hhi hk2adj⟩,
    fun p hoff =>
      cone_all_len2_walk_same_UW_pair hmax hconn hdisj hHno hHne hr3 halpha
        huniv hi0_next hlast_next hall3 p hoff⟩

end ProofGen.Conjecture199.BJLemmaVConeAllLen2Pack
