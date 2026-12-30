import ProofGen.Conjecture199.Conjecture199BJLemmaVConePairObsGen
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortIsoMulti

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Unified `u0` Tight Bounds (Module #212)

Combines **Module #203** (`cone_short_seg0_u0_nbrs_multi`) and **Module #211**
(`cone_L2r2_not_u0_aj_multi`) into a **unified zero-`hsingle` neighbor exclusion**
for **BOTH** adjacent AND non-adjacent length-2 segments in `Cone G`, `L = 2r + 2`,
**ALL `r ≥ 3`**:

1. **`cone_L2r2_u0_nbrs_tight_multi`**:
   Every neighbor of `cyc (cSucc i0)` lies in
   `{cyc (cSucc (cSucc i0))} ∪ (Vatt \ {cyc aj})`!
2. **`cone_L2r2_u0_exists_other_att_multi`**:
   If `cyc (cSucc i0)` has at least `3` neighbors, there exists `k ∈ AttSet`
   with `k ≠ i0`, `k ≠ aj`, and `G.Adj (cyc (cSucc i0)) (cyc k)`!
3. **`cone_not_adj_wlast_bj_of_ulast_wj_arc`**:
   Exact mirror of Module #211 under `cyc' t := cyc (-t)` for the last segment
   `(alast, ulast, wlast, i0)` and ANY other length-2 segment `(aj, uj, wj, bj)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
open ProofGen.Conjecture199.BJLemmaVConePairObsGen
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (adjacent OR non-adjacent!):**
Every neighbor of `cyc (cSucc i0)` lies in `{cyc (cSucc (cSucc i0))} ∪ (Vatt \ {cyc aj})`
(Module #212). -/
theorem cone_L2r2_u0_nbrs_tight_multi {G : SimpleGraph V} {L : ℕ}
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
    (hw_ne : cPred a1 ≠ cPred bj)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cSucc (cSucc i0)) ∨ (y ∈ Vatt G cyc H ∧ y ≠ cyc aj) := by
  have hno_aj : ¬ G.Adj (cyc (cSucc i0)) (cyc aj) :=
    cone_L2r2_not_u0_aj_multi hmax hconn hdisj hHno hHne hr3 hshort hL2r2 htough
      hhH h0h ha1h huniv haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3 hord
      hu0 huj hu_ne hw0 hwj hw_ne
  rcases cone_short_seg0_u0_nbrs_multi hmax hconn hdisj hHno hHne hr3 halpha hshort
    huniv hi0_next hpos_a1 hadj with hw | hV
  · exact Or.inl hw
  · exact Or.inr ⟨hV, fun he => hno_aj (he ▸ hadj)⟩

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (adjacent OR non-adjacent!):**
If `cyc (cSucc i0)` has at least `3` neighbors, it is adjacent to some
`k ∈ AttSet` distinct from both `i0` and `aj` (Module #212). -/
theorem cone_L2r2_u0_exists_other_att_multi {G : SimpleGraph V} {L : ℕ}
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
    (hw_ne : cPred a1 ≠ cPred bj)
    (hdeg3 : ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc (cSucc i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ aj ∧ G.Adj (cyc (cSucc i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg3
  have hlt : ({cyc (cSucc (cSucc i0)), cyc i0} : Finset V).card < S.card := by
    have := Finset.card_le_two (a := cyc (cSucc (cSucc i0))) (b := cyc i0)
    omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_w0 : y ≠ cyc (cSucc (cSucc i0)) := fun he => hy_not (by simp [he])
  have hy_ne_i0 : y ≠ cyc i0 := fun he => hy_not (by simp [he])
  have hadj := hS y hyS
  rcases cone_L2r2_u0_nbrs_tight_multi hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2 htough
    hhH h0h ha1h huniv hi0_next haj_att hbj_att haj_ne hbj_ne hpos_a1 hpos_aj_lo hf3 hord
    hu0 huj hu_ne hw0 hwj hw_ne hadj with hw | ⟨hV, hne_aj⟩
  · exact absurd hw hy_ne_w0
  · obtain ⟨k, hk, rfl⟩ := mem_Vatt.mp hV
    exact ⟨k, mem_AttSet.mpr hk, fun he => hy_ne_i0 (congrArg cyc he),
      fun he => hne_aj (congrArg cyc he), hadj⟩

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6` mirror of Module #211:**
`i0 ~ h`, `alast ~ h`, `pos i0 alast = L - 3`, `1 < pos i0 bj`, `pos i0 bj ≤ L - 3`,
`B : Arc (cPred bj) → (cSucc alast)` ⇒ **`¬ G.Adj (cyc (cPred i0)) (cyc bj)`** (Module #212). -/
theorem cone_not_adj_wlast_bj_of_ulast_wj_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 alast bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (halh : G.Adj (cyc alast) h)
    (hL6 : 6 ≤ L)
    (hpos_al : pos i0 alast = L - 3)
    (hpos_bj_lo : 1 < pos i0 bj)
    (hpos_bj_hi : pos i0 bj ≤ L - 3)
    (B : Arc G cyc H (cyc (cPred bj)) (cyc (cSucc alast))) :
    ¬ G.Adj (cyc (cPred i0)) (cyc bj) := by
  let cyc' : Fin L → V := fun j => cyc (-j)
  have hL : 3 ≤ L := hmax.1.1
  have hneg_cSucc : ∀ x : Fin L, cSucc (-x) = -cPred x := by
    intro x; apply Fin.ext
    simp only [cSucc, cPred, Fin.val_neg']
    by_cases hx0 : x.val = 0
    · simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      rw [show L - (L - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < L)]
    · by_cases hx1 : x.val = 1
      · simp only [hx1, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          show 1 + L - 1 = L by omega, Nat.mod_self, Nat.sub_zero]
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
            Nat.mod_eq_of_lt (by omega : L - x.val + 1 < L),
            show x.val + L - 1 = (x.val - 1) + L by omega,
            Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < L),
            Nat.mod_eq_of_lt (by omega : L - (x.val - 1) < L)]; omega
  have hneg_cPred : ∀ x : Fin L, cPred (-x) = -cSucc x := by
    intro x; have := congrArg Neg.neg (hneg_cSucc (-x))
    simpa [neg_neg] using this.symm
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hL, fun x y h => neg_injective (hmax.1.2.1 h), fun j => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc j) = -j := by rw [hneg_cSucc, cPred_cSucc]
    exact (hc ▸ hmax.1.2.2 (-cSucc j)).symm
  have hpos_neg : ∀ x y : Fin L, pos (-x) (-y) = fdist y x := by
    intro x y; rw [pos, fdist, fdist, Fin.val_neg', Fin.val_neg']
    by_cases hx0 : x.val = 0
    · by_cases hy0 : y.val = 0
      · simp [hx0, hy0]
      · simp only [hx0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega
    · by_cases hy0 : y.val = 0
      · simp only [hy0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L - x.val < L)]; split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
            Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega
  have hpos_al' : pos (-i0) (-alast) = 3 := by
    rw [hpos_neg]
    have hsum := fdist_add_fdist_eq (i := i0) (j := alast)
      (fun he => by rw [he, pos_self] at hpos_al; omega)
    change fdist i0 alast = L - 3 at hpos_al; omega
  have hpos_bj' : pos (-i0) (-bj) = L - pos i0 bj := by
    rw [hpos_neg]
    have hsum := fdist_add_fdist_eq (i := i0) (j := bj)
      (fun he => by rw [he, pos_self] at hpos_bj_lo; omega)
    change pos i0 bj + fdist bj i0 = L at hsum; omega
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨j, hj⟩ => ⟨-j, by simpa [cyc'] using hj⟩⟩
  let B' : Arc G cyc' H (cyc' (cSucc (-bj))) (cyc' (cPred (-alast))) :=
    { p := B.p.copy (by simp [cyc', hneg_cSucc, neg_neg]) (by simp [cyc', hneg_cPred, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.interior z hz (by simpa [cyc', hneg_cSucc, neg_neg] using h1)
                                  (by simpa [cyc', hneg_cPred, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  intro hadj
  exact cone_not_adj_u0_aj_of_w0_uj_arc hmax' (fun x hx j => hdisj x hx (-j)) hhH
    (by simpa [cyc', neg_neg] using h0h)
    (by simpa [cyc', neg_neg] using halh)
    hL6 hpos_al' (by omega) (by omega) B'
    (by simpa [cyc', hneg_cSucc, neg_neg] using hadj)

end ProofGen.Conjecture199.BJLemmaVConeL2r2U0Tight
