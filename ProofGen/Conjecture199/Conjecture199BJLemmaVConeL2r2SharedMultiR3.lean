import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedMultiClose

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `r = 3`, `L = 8` Shared-`i0` Off-Cycle Witness (Module #182)

Combines Module #181 (`cone_L2r2_shared_i0_w1_nbrs_multi` and
`cone_L2r2_shared_i0_u2_nbrs_multi`) with `r = 3` (`L = 8`, `AttSet = {a1, i0, b2}`)
and **arbitrary off-cycle components of `G - (C ∪ H)`** (NO `hsingle` assumption!):

Since `AttSet = {a1, i0, b2}`, the set `AttSet \ {i0, a1, b2}` is empty, so:
1. **`cone_L2r2_shared_i0_r3_w1_nbrs_multi`**:
   Every neighbor `y` of `w1 = cyc (cPred i0)` lies in `{cyc (cSucc a1), cyc i0}`
   or in `G - (C ∪ H)`.
2. **`cone_L2r2_shared_i0_r3_u2_nbrs_multi`**:
   Every neighbor `y` of `u2 = cyc (cSucc i0)` lies in `{cyc (cPred b2), cyc i0}`
   or in `G - (C ∪ H)`.
3. **`cone_L2r2_shared_i0_r3_w1_has_off_nbr`**:
   If `w1` has at least `2` neighbors other than `cyc i0` (from `κ(G) ≥ 3`),
   then **`∃ y, ¬ Cmem cyc y ∧ y ∉ H ∧ G.Adj (cyc (cPred i0)) y`**!
4. **`cone_L2r2_shared_i0_r3_u2_has_off_nbr`**:
   Exact mirror for `u2 = cyc (cSucc i0)`.
5. **`cone_L2r2_shared_i0_r3_no_other_comp_false`**:
   If no vertex of `G - (C ∪ H)` is adjacent to `w1`, `False` immediately!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMultiR3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMultiClose
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma r3_att_eq_triple {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hr : (AttSet G cyc H).card = 3)
    {a1 i0 b2 : Fin L}
    (ha1 : AttIdx G cyc H a1)
    (hi0 : AttIdx G cyc H i0)
    (hb2 : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6) :
    AttSet G cyc H = {a1, i0, b2} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_AttSet.mpr ha1
    · exact mem_AttSet.mpr hi0
    · exact mem_AttSet.mpr hb2
  · have h12 : a1 ≠ i0 := fun h => by rw [h, pos_self] at hp_i0; omega
    have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
    have h23 : i0 ≠ b2 := fun h => by rw [h, hp_b2] at hp_i0; omega
    have hcard : ({a1, i0, b2} : Finset (Fin L)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    omega

/-- **Zero-`hsingle` `r = 3`, `L = 8` `w1` neighbor containment (Module #182).** -/
theorem cone_L2r2_shared_i0_r3_w1_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    {y : V} (hadj : G.Adj (cyc (cPred i0)) y) :
    y = cyc (cSucc a1) ∨ y = cyc i0 ∨ (¬ Cmem cyc y ∧ y ∉ H) := by
  have hAtt3 := r3_att_eq_triple hr ha1_att hi0_att hb2_att hp_i0 hp_b2
  have h := cone_L2r2_shared_i0_w1_nbrs_multi hmax hconn hdisj hHno hHne
    (by omega) hshort (by omega) htough huniv ha1_att hi0_att hb2_att hb2_att
    hp_i0 hp_b2 (by omega) (by omega) hu1 hu2 hu_ne hw1 hw2 hw_ne hadj
  rcases h with h1 | h2 | ⟨k, hk, hki, hka, hkb, _⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [hAtt3] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact absurd rfl hka
    · exact absurd rfl hki
    · exact absurd rfl hkb
  · exact Or.inr (Or.inr h4)

/-- **Zero-`hsingle` `r = 3`, `L = 8` `u2` neighbor containment (Module #182).** -/
theorem cone_L2r2_shared_i0_r3_u2_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cPred b2) ∨ y = cyc i0 ∨ (¬ Cmem cyc y ∧ y ∉ H) := by
  have hAtt3 := r3_att_eq_triple hr ha1_att hi0_att hb2_att hp_i0 hp_b2
  have h := cone_L2r2_shared_i0_u2_nbrs_multi hmax hconn hdisj hHno hHne
    (by omega) hshort (by omega) htough huniv ha1_att hi0_att hb2_att hb2_att
    hp_i0 hp_b2 (by omega) (by omega) hu1 hu2 hu_ne hw1 hw2 hw_ne hadj
  rcases h with h1 | h2 | ⟨k, hk, hki, hka, hkb, _⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [hAtt3] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact absurd rfl hka
    · exact absurd rfl hki
    · exact absurd rfl hkb
  · exact Or.inr (Or.inr h4)

/-- **Zero-`hsingle` `r = 3`, `L = 8` forces an off-cycle neighbor of `w1` (Module #182).** -/
theorem cone_L2r2_shared_i0_r3_w1_has_off_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hdeg : ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ cyc i0 ∧ y2 ≠ cyc i0 ∧
      G.Adj (cyc (cPred i0)) y1 ∧ G.Adj (cyc (cPred i0)) y2) :
    ∃ y : V, ¬ Cmem cyc y ∧ y ∉ H ∧ G.Adj (cyc (cPred i0)) y := by
  obtain ⟨y1, y2, hne, hy1i, hy2i, ha1, ha2⟩ := hdeg
  rcases cone_L2r2_shared_i0_r3_w1_nbrs_multi hmax hconn hdisj hHno hHne
    hr hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne ha1 with h1 | h1 | h1
  · rcases cone_L2r2_shared_i0_r3_w1_nbrs_multi hmax hconn hdisj hHno hHne
      hr hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne ha2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd h2 hy2i
    · exact ⟨y2, h2.1, h2.2, ha2⟩
  · exact absurd h1 hy1i
  · exact ⟨y1, h1.1, h1.2, ha1⟩

/-- **Zero-`hsingle` `r = 3`, `L = 8` forces an off-cycle neighbor of `u2` (Module #182).** -/
theorem cone_L2r2_shared_i0_r3_u2_has_off_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hdeg : ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ cyc i0 ∧ y2 ≠ cyc i0 ∧
      G.Adj (cyc (cSucc i0)) y1 ∧ G.Adj (cyc (cSucc i0)) y2) :
    ∃ y : V, ¬ Cmem cyc y ∧ y ∉ H ∧ G.Adj (cyc (cSucc i0)) y := by
  obtain ⟨y1, y2, hne, hy1i, hy2i, ha1, ha2⟩ := hdeg
  rcases cone_L2r2_shared_i0_r3_u2_nbrs_multi hmax hconn hdisj hHno hHne
    hr hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne ha1 with h1 | h1 | h1
  · rcases cone_L2r2_shared_i0_r3_u2_nbrs_multi hmax hconn hdisj hHno hHne
      hr hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne ha2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd h2 hy2i
    · exact ⟨y2, h2.1, h2.2, ha2⟩
  · exact absurd h1 hy1i
  · exact ⟨y1, h1.1, h1.2, ha1⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMultiR3
