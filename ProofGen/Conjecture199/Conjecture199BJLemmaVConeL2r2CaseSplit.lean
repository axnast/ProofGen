import ProofGen.Conjecture199.Conjecture199BJCompLemma13RangeMulti

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Case 4 (`i0` in Two Length-1 Segments) Reduction (Module #228)

In `Cone G`, `L = 2r + 2` (`∀ x y, IsNextAtt x y → fdist x y ≤ 3`), there are
exactly `r - 2` length-1 vertices in `B ∩ C`. When `i0` is the endpoint of two
distinct length-1 segments (`fdist i0 a1 = 2`, `fdist alast i0 = 2`):

1. **`cone_L2r2_both_len1_at_i0_forces_r_ge_4`**:
   `cSucc i0 ≠ cPred i0` are two distinct elements of `B ∩ C`, so
   `2 ≤ |B ∩ C| = r - 2`, hence **`4 ≤ r` and `10 ≤ L`**!
2. **`cone_L2r2_r3_not_both_len1_at_i0`**:
   Immediate `r = 3, L = 8` corollary — `i0` **must** belong to at least one
   length-2 segment (eliminating Case 4 outright for `r = 3`).
3. **`cone_L2r2_case4_off_and_cross_arc_multi`**:
   For ANY `r ≥ 4` (`L = 2r + 2`, zero `hsingle`), bundles:
   - `4 ≤ r` and `10 ≤ L`,
   - `cSucc i0 ∈ B ∩ C` and `cPred i0 ∈ B ∩ C` (with `cSucc i0 ≠ cPred i0`),
   - `Nonempty (Arc u1 → w2) ∨ Nonempty (Arc u2 → w1)` (from `short_len_2r_add_2_cross_arc_multi`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2CaseSplit

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **When `i0` sits between two length-1 segments in `L = 2r + 2`, `r ≥ 4` and `L ≥ 10` (Module #228).** -/
theorem cone_L2r2_both_len1_at_i0_forces_r_ge_4 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    {i0 a1 alast : Fin L}
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hfd_r : fdist i0 a1 = 2)
    (hfd_l : fdist alast i0 = 2) :
    4 ≤ (AttSet G cyc H).card ∧ 10 ≤ L ∧
    cSucc i0 ≠ cPred i0 ∧
    cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) ∧
    cPred i0 ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L) := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let B := (AttSet G cyc H).image (@cSucc L)
  let C := (AttSet G cyc H).image (@cPred L)
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * (AttSet G cyc H).card at hid
  have hsucc_eq_pred : cSucc i0 = cPred a1 := by
    apply pos_injective i0
    rw [pos_cSucc_self hL i0, pos_cPred_of_ne (base := i0) hi0_next.ne]
    change 1 = fdist i0 a1 - 1; omega
  have hpred_eq_succ : cPred i0 = cSucc alast := by
    apply pos_injective alast
    rw [pos_cPred_of_ne (base := alast) hlast_next.ne, pos_cSucc_self hL alast]
    change fdist alast i0 - 1 = 1; omega
  have hmem_succ : cSucc i0 ∈ B ∩ C := Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hi0_next.att_a),
     hsucc_eq_pred ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hi0_next.att_b)⟩
  have hmem_pred : cPred i0 ∈ B ∩ C := Finset.mem_inter.mpr
    ⟨hpred_eq_succ ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hlast_next.att_a),
     Finset.mem_image_of_mem _ (mem_AttSet.mpr hlast_next.att_b)⟩
  have hne : cSucc i0 ≠ cPred i0 := fun he => by
    have := congrArg (pos i0) he
    rw [pos_cSucc_self hL i0, BJCompLemma5.pos_cPred_self hL i0] at this; omega
  have hge2 : 2 ≤ (B ∩ C).card := by
    have hsub : ({cSucc i0, cPred i0} : Finset (Fin L)) ⊆ B ∩ C := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem_succ
      · rw [Finset.mem_singleton.mp hx']; exact hmem_pred
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  exact ⟨by omega, by omega, hne, hmem_succ, hmem_pred⟩

/-- **`r = 3, L = 8` corollary:** Case 4 is impossible (Module #228). -/
theorem cone_L2r2_r3_not_both_len1_at_i0 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr3 : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    {i0 a1 alast : Fin L}
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hfd_r : fdist i0 a1 = 2)
    (hfd_l : fdist alast i0 = 2) :
    False := by
  have ⟨hr4, _⟩ := cone_L2r2_both_len1_at_i0_forces_r_ge_4 hmax hconn hdisj
    (by omega) hshort (by omega) hi0_next hlast_next hfd_r hfd_l
  omega

/-- **Zero-`hsingle`, Case 4 (`L = 2r + 2`, `r ≥ 4`) structural & cross-arc package (Module #228).** -/
theorem cone_L2r2_case4_cross_arc_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 alast u1 u2 w1 w2 : Fin L}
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
     Nonempty (Arc G cyc H (cyc u2) (cyc w1))) := by
  obtain ⟨hr4, hL10, _, hs, hp⟩ :=
    cone_L2r2_both_len1_at_i0_forces_r_ge_4 hmax hconn hdisj hr3 hshort hL2r2
      hi0_next hlast_next hfd_r hfd_l
  have hcross := short_len_2r_add_2_cross_arc_multi hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  exact ⟨hr4, hL10, hs, hp, hcross⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2CaseSplit
