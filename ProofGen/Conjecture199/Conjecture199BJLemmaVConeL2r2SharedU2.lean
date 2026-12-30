import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedClose

/-!
# WOWII Conjecture 199 — Shared-`i0` `u2` Mirror and `r = 3` Closure (Module #168)

Completes the symmetry of Module #167 (`BJLemmaVConeL2r2SharedClose`) for
**ALL `r ≥ 3`** in `Cone G`, `L = 2r + 2`, when two consecutive length-2
segments `(a1, u1, w1, i0)` and `(i0, u2, w2, b2)` share the universal
attachment `i0`:

1. **`cone_L2r2_shared_i0_u2_nbrs`**:
   Every neighbor of `u2 = cyc (cSucc i0)` lies in
   `{cyc (cPred b2), cyc i0}` or is an attachment `k ∈ AttSet \ {i0, a1, b2}`.
2. **`cone_L2r2_shared_i0_exists_u2_att`**:
   Under `deg_{G - {i0}}(u2) ≥ 2` (from `κ(G) ≥ 2`), there exists
   `k ∈ AttSet \ {i0, a1, b2}` adjacent to `cyc (cSucc i0)`.
3. **`cone_L2r2_shared_i0_r3_false`**:
   When `r = 3` (`L = 8`), `AttSet = {a1, i0, b2}`, so
   `cone_L2r2_shared_i0_exists_w1_att` immediately gives **`False`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedU2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJLemmaVConeL2r2Shared
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedClose
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` `Cone G`, `L = 2r + 2` shared-`i0` `u2` neighbor containment (Module #168).** -/
theorem cone_L2r2_shared_i0_u2_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cPred b2) ∨ y = cyc i0 ∨
      (∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ a1 ∧ k ≠ b2 ∧ cyc k = y) := by
  classical
  have hL6 : 6 ≤ L := by omega
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have ⟨hno_w1u2, hu1w2, hno_u2b2, _⟩ :=
    cone_L2r2_shared_i0_forced hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle htough
      huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
      hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hno_u2a1 : ¬ G.Adj (cyc (cSucc i0)) (cyc a1) :=
    fun h => false_of_adj_len2_u1w2_and_u2a1 hmax hconn hdisj hi0_att hb2_att
      hL6 hp_i0 (Or.inr ⟨by omega, hp_b2⟩) hu1w2 h
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hid := ProofGen.Conjecture199.BJCompLemma13Cards.short_cycle_len_eq
    hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this
    omega
  have hCB_eq : C \ B = {cPred i0, cPred b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw1
      · rw [Finset.mem_singleton.mp hx']; exact hw2
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  by_cases hyH : y ∈ H
  · exact absurd (false_of_att_consec hmax hconn hdisj hi0_att ⟨y, hyH, hadj⟩) id
  · obtain ⟨t, rfl⟩ := hsingle y hyH
    rcases cycle_vertex_classify hmax (by omega) hAtt t with
      htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · by_cases hti : t = i0
      · exact Or.inr (Or.inl (congrArg cyc hti))
      · by_cases hta : t = a1
        · exact absurd (hta ▸ hadj) hno_u2a1
        · by_cases htb : t = b2
          · exact absurd (htb ▸ hadj) hno_u2b2
          · exact Or.inr (Or.inr ⟨t, mem_AttSet.mpr htA, hti, hta, htb, rfl⟩)
    · exfalso
      have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, hi0_att, rfl⟩
      have h2 : cyc (cSucc c) ∈ USucc G cyc H := mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩
      exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
    · have htC : cPred c' ∈ C := Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)
      by_cases htB : cPred c' ∈ B
      · exfalso
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp htB
        have h1 : cyc (cSucc i0) ∈ USucc G cyc H := mem_USucc.mpr ⟨i0, hi0_att, rfl⟩
        have h2 : cyc (cPred c') ∈ USucc G cyc H :=
          mem_USucc.mpr ⟨j, mem_AttSet.mp hj, congrArg cyc hEq⟩
        exact hU_indep h1 h2 (G.ne_of_adj hadj) hadj
      · have hmem : cPred c' ∈ ({cPred i0, cPred b2} : Finset (Fin L)) :=
          hCB_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB⟩
        rcases Finset.mem_insert.mp hmem with he | he
        · exact absurd ((he ▸ hadj).symm) hno_w1u2
        · exact Or.inl (congrArg cyc (Finset.mem_singleton.mp he))
    · have h4 := hkin.1
      have h3 := hshort c c' hnext
      omega

/-- **All-`r` `Cone G`, `L = 2r + 2` shared-`i0` forces a `u2` edge to `AttSet \ {i0, a1, b2}` (Module #168).** -/
theorem cone_L2r2_shared_i0_exists_u2_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hdeg2_u2 : ∃ S : Finset V, 2 ≤ S.card ∧
      ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc (cSucc i0)) y) :
    ∃ k ∈ AttSet G cyc H, k ≠ i0 ∧ k ≠ a1 ∧ k ≠ b2 ∧
      G.Adj (cyc (cSucc i0)) (cyc k) := by
  classical
  obtain ⟨S, hScard, hS⟩ := hdeg2_u2
  have hlt : ({cyc (cPred b2)} : Finset V).card < S.card := by
    rw [Finset.card_singleton]; omega
  obtain ⟨y, hyS, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy_ne_w2 : y ≠ cyc (cPred b2) := by simpa using hy_not
  have ⟨hy_ne_i0, hadj⟩ := hS y hyS
  rcases cone_L2r2_shared_i0_u2_nbrs hmax hconn hdisj hHne hr3 hshort hL2r2 hsingle
    htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
    hu1 hu2 hu_ne hw1 hw2 hw_ne hadj with h1 | h2 | ⟨k, hk, hki, hka, hkb, hEq⟩
  · exact absurd h1 hy_ne_w2
  · exact absurd h2 hy_ne_i0
  · exact ⟨k, hk, hki, hka, hkb, hEq ▸ hadj⟩

/-- **`r = 3` (`L = 8`) shared-`i0` immediate contradiction (Module #168).** -/
theorem cone_L2r2_shared_i0_r3_false {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr3 : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {a1 i0 b2 p : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hdeg2_w1 : ∃ S : Finset V, 2 ≤ S.card ∧
      ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc (cPred i0)) y) :
    False := by
  obtain ⟨k, hk, hki, hka, hkb, _⟩ :=
    cone_L2r2_shared_i0_exists_w1_att hmax hconn hdisj hHne (by omega) hshort hL2r2
      hsingle htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
      hu1 hu2 hu_ne hw1 hw2 hw_ne hdeg2_w1
  have hsub : ({k, i0, a1, b2} : Finset (Fin L)) ⊆ AttSet G cyc H := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk
    · exact mem_AttSet.mpr hi0_att
    · exact mem_AttSet.mpr ha1_att
    · exact mem_AttSet.mpr hb2_att
  have hcard4 : ({k, i0, a1, b2} : Finset (Fin L)).card = 4 := by
    have hne : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → x ≠ y :=
      fun _ _ hxy he => hxy (congrArg (pos a1) he)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hne a1 b2 (by rw [pos_self]; omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hne i0 a1 (by rw [pos_self]; omega), hne i0 b2 (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hki, hka, hkb⟩
  have hle := Finset.card_le_card hsub
  omega

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedU2
