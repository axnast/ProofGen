import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMulti
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMirror
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2U0Tight
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2WLastTight

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`: `κ ≥ 3` Forces `u0 ~ k` and `w_last ~ k'` (Module #232)

Discharges degree-3 hypotheses directly from `G.Connected` and `3 ≤ vertexConnectivity G`
(using `exists_three_nbrs_of_kappa_ge_3`), giving downstream `r ≥ 4` proofs forced
attachment chords on `u0 = cSucc i0` and `w_last = cPred i0` for free:

1. **`cone_short_seg0_kappa_forces_att_multi`**:
   In the **entire** short-segment regime (`fdist ≤ 3`, ALL `r ≥ 3`, ALL `L ∈ [2r + 2, 3r]`,
   zero `hsingle`), `κ(G) ≥ 3` forces some `k ∈ AttSet` with `k ≠ i0` and
   `G.Adj (cyc (cSucc i0)) (cyc k)`!
2. **`cone_short_segLast_kappa_forces_att_multi`**:
   Exact mirror forcing `k ∈ AttSet` with `k ≠ i0` and `G.Adj (cyc (cPred i0)) (cyc k)`!
3. **`cone_L2r2_seg0_kappa_forces_other_att_multi`**:
   In `L = 2r + 2` (`seg0` + any other length-2 segment `(aj, uj, wj, bj)` avoiding `i0`),
   `κ(G) ≥ 3` forces `k ∈ AttSet` with `k ≠ i0`, `k ≠ aj`, and `G.Adj (cyc (cSucc i0)) (cyc k)`!
4. **`cone_L2r2_segLast_kappa_forces_other_att_multi`**:
   Exact mirror forcing `k ∈ AttSet` with `k ≠ i0`, `k ≠ bj`, and `G.Adj (cyc (cPred i0)) (cyc k)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortDegForce

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMirror
open ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight
open ProofGen.Conjecture199.BJLemmaVConeL2r2WLastTight
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_three_nbrs_of_kappa_ge_3 {G : SimpleGraph V}
    (hG : G.Connected) (hκ : 3 ≤ vertexConnectivity G)
    (hcard4 : 4 ≤ Fintype.card V)
    (v : V) :
    ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj v y := by
  classical
  have hsep : ∀ T : Finset V, T.card < 3 → (G.induce ((T : Set V)ᶜ)).Connected :=
    fun T hT => by
      by_contra hnc
      have hle : vertexConnectivity G ≤ T.card := by
        by_contra hgt; push Not at hgt
        exact hnc (sepGe_of_vertexConnectivity hG rfl T (by omega))
      omega
  have hfind : ∀ T : Finset V, T.card < 3 → v ∉ T →
      ∃ y : V, y ∉ T ∧ G.Adj v y := by
    intro T hT hvT
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ insert v T := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ _)
      have hle3 : (insert v T).card ≤ 3 := (Finset.card_insert_le v T).trans (by omega)
      rw [Finset.card_univ] at hle; omega
    simp only [Finset.mem_insert, not_or] at hx
    obtain ⟨p⟩ := (hsep T hT).preconnected ⟨v, hvT⟩ ⟨x, hx.2⟩
    cases p with
    | nil => exact absurd rfl hx.1
    | @cons _ w _ hadj _ => exact ⟨w.val, w.property, hadj⟩
  obtain ⟨y1, _, h1⟩ := hfind ∅ (by simp) (by simp)
  obtain ⟨y2, hy2, h2⟩ := hfind {y1} (by simp) (by simp [G.ne_of_adj h1])
  simp only [Finset.mem_singleton] at hy2
  obtain ⟨y3, hy3, h3⟩ := hfind {y1, y2}
    (by rw [Finset.card_pair (Ne.symm hy2)]; omega)
    (by simp [G.ne_of_adj h1, G.ne_of_adj h2])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy3
  refine ⟨{y1, y2, y3}, ?_, fun y hy => ?_⟩
  · have h12 : y1 ≠ y2 := Ne.symm hy2
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy3.1, h12]),
        Finset.card_pair (Ne.symm hy3.2)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-- **Short-segment `κ ≥ 3` forces `u0 ~ k` (`k ∈ AttSet, k ≠ i0`) (Module #232).** -/
theorem cone_short_seg0_kappa_forces_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hf3 : fdist i0 a1 = 3) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cSucc i0)) (cyc k) := by
  classical
  have hcard4 : 4 ≤ Fintype.card V := by
    have hL : 3 ≤ L := hmax.1.1
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hmax.1.2.1
    obtain ⟨h0, hh0⟩ := hHne
    have hlt : L < Fintype.card V := by
      have himg : (Finset.univ.image cyc).card = L := by
        rw [Finset.card_image_of_injective _ hmax.1.2.1, Finset.card_univ, Fintype.card_fin]
      have hss : Finset.univ.image cyc ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun he => by
          have : h0 ∈ Finset.univ.image cyc := by rw [he]; exact Finset.mem_univ h0
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
          exact hdisj h0 hh0 i hi.symm⟩
      have := Finset.card_lt_card hss
      rw [himg, Finset.card_univ] at this; exact this
    omega
  obtain ⟨S, hScard, hS⟩ := exists_three_nbrs_of_kappa_ge_3 hG hκ hcard4 (cyc (cSucc i0))
  have hlt : ({cyc (cSucc (cSucc i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cSucc (cSucc i0))) (b := cyc i0); omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_w0 : y ≠ cyc (cSucc (cSucc i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  rcases cone_short_seg0_u0_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hf3 (hS y hyS) with hw | hV
  · exact absurd hw hy_ne_w0
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he), hS _ hyS⟩

/-- **Mirror short-segment `κ ≥ 3` forces `w_last ~ k` (`k ∈ AttSet, k ≠ i0`) (Module #232).** -/
theorem cone_short_segLast_kappa_forces_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hf3 : fdist alast i0 = 3) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ G.Adj (cyc (cPred i0)) (cyc k) := by
  classical
  have hcard4 : 4 ≤ Fintype.card V := by
    have hL : 3 ≤ L := hmax.1.1
    obtain ⟨h0, hh0⟩ := hHne
    have hlt : L < Fintype.card V := by
      have himg : (Finset.univ.image cyc).card = L := by
        rw [Finset.card_image_of_injective _ hmax.1.2.1, Finset.card_univ, Fintype.card_fin]
      have hss : Finset.univ.image cyc ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun he => by
          have : h0 ∈ Finset.univ.image cyc := by rw [he]; exact Finset.mem_univ h0
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
          exact hdisj h0 hh0 i hi.symm⟩
      have := Finset.card_lt_card hss
      rw [himg, Finset.card_univ] at this; exact this
    omega
  obtain ⟨S, hScard, hS⟩ := exists_three_nbrs_of_kappa_ge_3 hG hκ hcard4 (cyc (cPred i0))
  have hlt : ({cyc (cPred (cPred i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cPred (cPred i0))) (b := cyc i0); omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_ul : y ≠ cyc (cPred (cPred i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  rcases cone_short_segLast_wlast_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hlast_next hf3 (hS y hyS) with hu | hV
  · exact absurd hu hy_ne_ul
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he), hS _ hyS⟩

/-- **`L = 2r + 2` `seg0` + `κ ≥ 3` forces `u0 ~ k` (`k ∈ AttSet, k ≠ i0, k ≠ aj`) (Module #232).** -/
theorem cone_L2r2_seg0_kappa_forces_other_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_aj_lo : 3 ≤ pos i0 aj)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc aj)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred bj) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ aj ∧ G.Adj (cyc (cSucc i0)) (cyc k) := by
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hmax.1.2.1
    omega
  exact cone_L2r2_u0_exists_other_att_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2
    htough hhH h0h ha1h huniv hi0_next haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3 hord
    hu0 huj hu_ne hw0 hwj hw_ne
    (exists_three_nbrs_of_kappa_ge_3 hG hκ hcard4 (cyc (cSucc i0)))

/-- **`L = 2r + 2` `segLast` + `κ ≥ 3` forces `w_last ~ k` (`k ∈ AttSet, k ≠ i0, k ≠ bj`) (Module #232).** -/
theorem cone_L2r2_segLast_kappa_forces_other_att_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 alast aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hlast_next : IsNextAtt G cyc H alast i0)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hulast : cPred (cPred i0) ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc aj ≠ cPred (cPred i0))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwlast : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred bj ≠ cPred i0) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ bj ∧ G.Adj (cyc (cPred i0)) (cyc k) := by
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hmax.1.2.1
    omega
  exact cone_L2r2_wlast_exists_other_att_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2
    htough hhH h0h halh huniv hlast_next haj_att hbj_att haj_ne hbj_ne hpos_al hpos_bj_hi hf3 hord
    huj hulast hu_ne hwj hwlast hw_ne
    (exists_three_nbrs_of_kappa_ge_3 hG hκ hcard4 (cyc (cPred i0)))

end ProofGen.Conjecture199.BJLemmaVConeShortDegForce
