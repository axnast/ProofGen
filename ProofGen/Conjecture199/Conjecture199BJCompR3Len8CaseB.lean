import ProofGen.Conjecture199.Conjecture199BJCompR3Len8NoW1U2

/-!
# WOWII Conjecture 199 — General Zero-`hsingle` `r = 3`, `L = 8` `s`-Isolation (Module #189)

Combines Module #188 (`r3_len8_forces_w1u2_arc_multi`) with Module #179
(`false_of_adj_len2_and_len1_arc`) and Module #169
(`no_walk_BC_inter_to_other_in_delVatt`) for **ALL `r = 3, L = 8` graphs**
(NO `huniv` required, NO `hsingle` required!):

1. **`r3_len8_no_b1_adj_s_multi`**:
   **`¬ G.Adj (cyc b1) (cyc (cSucc b2))`** holds unconditionally (2 lines from
   #188 + #179!).
2. **`r3_len8_s_nbrs_multi`**:
   Every neighbor `y` of `s = cyc (cSucc b2)` lies in **`{cyc a1, cyc b2}`** or in
   **`G - (C ∪ H)`**.
3. **`r3_len8_s_has_off_nbr_multi`**:
   From `κ(G) = 3` (`exists_two_nbrs_ne_of_kappa_ge_three`, #187), **`s` MUST have
   an off-cycle neighbor `y ∈ G - (C ∪ H)`**!
4. **`r3_len8_false_of_hsingle`**:
   Under `hsingle` (`G - (C ∪ H) = ∅`), **`False` unconditionally** for ALL
   `r = 3, L = 8` graphs!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompR3Len8CaseB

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
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJCompLemma13Adj2Arc
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Final
open ProofGen.Conjecture199.BJCompR3Len8NoW1U2
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General zero-`hsingle` `r = 3, L = 8`: `¬ (b1 ~ s)` (Module #189).** -/
theorem r3_len8_no_b1_adj_s_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2) :
    ¬ G.Adj (cyc b1) (cyc (cSucc b2)) := by
  intro hb1_s
  obtain ⟨B⟩ := r3_len8_forces_w1u2_arc_multi hmax hconn hdisj hHno hG hκ
    hHne hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne
  exact false_of_adj_len2_and_len1_arc hmax hconn hdisj hb1_att hb2_att
    (by omega) hp_b1 hp_b2 (by omega) (by omega) B hb1_s

/-- **General zero-`hsingle` `r = 3, L = 8`: every neighbor of `s = cSucc b2` lies in
`{cyc a1, cyc b2}` or in `G - (C ∪ H)` (Module #189).** -/
theorem r3_len8_s_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2)
    {y : V} (hadj : G.Adj (cyc (cSucc b2)) y) :
    y = cyc a1 ∨ y = cyc b2 ∨ (¬ Cmem cyc y ∧ y ∉ H) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hAtt3 : AttSet G cyc H = {a1, b1, b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_AttSet.mpr ha1_att
      · exact mem_AttSet.mpr hb1_att
      · exact mem_AttSet.mpr hb2_att
    · have h12 : a1 ≠ b1 := fun h => by rw [h, pos_self] at hp_b1; omega
      have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
      have h23 : b1 ≠ b2 := fun h => by rw [h, hp_b2] at hp_b1; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h23]
      · simp [h12, h13]
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let s : Fin L := cSucc b2
  have hpos_s : pos a1 s = 7 := by
    have := hsucc_lt b2 (by omega)
    change pos a1 (cSucc b2) = 7; omega
  have hnot_att : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨
      pos a1 t = 5 ∨ pos a1 t = 7 → t ∉ AttSet G cyc H := by
    intro t ht hm
    rw [hAtt3] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> (try rw [pos_self] at ht) <;> omega
  have hnotV : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨
      pos a1 t = 5 ∨ pos a1 t = 7 → cyc t ∉ Vatt G cyc H := by
    intro t ht hv
    obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hv
    exact hnot_att t ht (hcyc hEq ▸ mem_AttSet.mpr hk)
  have hcs_eq : s = cPred a1 := by
    apply pos_injective a1
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  have hs_in_I : s ∈ (AttSet G cyc H).image (@cSucc L) ∩
      (AttSet G cyc H).image (@cPred L) :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hb2_att),
       hcs_eq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr ha1_att)⟩
  have hno_b1_s := r3_len8_no_b1_adj_s_multi hmax hconn hdisj hHno hG hκ
    hHne hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne
  by_cases hyH : y ∈ H
  · exact (hnot_att s (by omega) (mem_AttSet.mpr ⟨y, hyH, hadj⟩)).elim
  · by_cases hyC : Cmem cyc y
    · obtain ⟨t, rfl⟩ := hyC
      have hlt8 : pos a1 t < 8 := by have := pos_lt a1 t; omega
      have hno_s_t : ∀ (ht : pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨ pos a1 t = 5),
          False := fun ht => by
        let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
          ⟨cyc s, hnotV s (by omega)⟩
        let vt : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
          ⟨cyc t, hnotV t (by rcases ht with h | h | h | h <;> omega)⟩
        let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vt :=
          Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vt from hadj)
            Walk.nil
        have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
          (by omega) hAtt hshort hs_in_I w rfl rfl
        have hp := congrArg (pos a1) hEq
        omega
      have hcases : pos a1 t = 0 ∨ pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 3 ∨
          pos a1 t = 4 ∨ pos a1 t = 5 ∨ pos a1 t = 6 ∨ pos a1 t = 7 := by omega
      rcases hcases with h | h | h | h | h | h | h | h
      · exact Or.inl (congrArg cyc (pos_injective a1 (h.trans (pos_self a1).symm)))
      · exact (hno_s_t (Or.inl h)).elim
      · exact (hno_s_t (Or.inr (Or.inl h))).elim
      · have ht : t = b1 := pos_injective a1 (h.trans hp_b1.symm)
        exact absurd (by rw [ht] at hadj; exact hadj.symm) hno_b1_s
      · exact (hno_s_t (Or.inr (Or.inr (Or.inl h)))).elim
      · exact (hno_s_t (Or.inr (Or.inr (Or.inr h)))).elim
      · exact Or.inr (Or.inl (congrArg cyc (pos_injective a1 (h.trans hp_b2.symm))))
      · have ht : t = s := pos_injective a1 (h.trans hpos_s.symm)
        exact absurd (congrArg cyc ht) (G.ne_of_adj hadj).symm
    · exact Or.inr (Or.inr ⟨hyC, hyH⟩)

/-- **General zero-`hsingle` `r = 3, L = 8`: `s = cSucc b2` MUST have an off-cycle
neighbor in `G - (C ∪ H)` (Module #189).** -/
theorem r3_len8_s_has_off_nbr_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2) :
    ∃ y : V, ¬ Cmem cyc y ∧ y ∉ H ∧ G.Adj (cyc (cSucc b2)) y := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpos_s : pos a1 (cSucc b2) = 7 := by
    have h := pos_cSucc_of_ne (base := a1) (a := b2) (by
      intro he
      have hp0 := congrArg (pos a1) (congrArg cPred he)
      rw [cPred_cSucc] at hp0
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hmax.1.1 a1
      omega)
    omega
  have hs_ne_a1 : cyc (cSucc b2) ≠ cyc a1 := fun h => by
    have hp := congrArg (pos a1) (hcyc h); rw [pos_self] at hp; omega
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle : L ≤ Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cyc hcyc
    omega
  obtain ⟨h0, hh0⟩ := hHne
  obtain ⟨z1, z2, hzne, hz1a, hz2a, ha1z, ha2z⟩ :=
    exists_two_nbrs_ne_of_kappa_ge_three hG hκ hcard4 hs_ne_a1
      ⟨h0, hdisj h0 hh0 (cSucc b2), hdisj h0 hh0 a1⟩
  rcases r3_len8_s_nbrs_multi hmax hconn hdisj hHno hG hκ ⟨h0, hh0⟩
    hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
    hu1 hu2 hu_ne hw1 hw2 hw_ne ha1z with h1 | h1 | h1
  · exact absurd h1 hz1a
  · rcases r3_len8_s_nbrs_multi hmax hconn hdisj hHno hG hκ ⟨h0, hh0⟩
      hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne ha2z with h2 | h2 | h2
    · exact absurd h2 hz2a
    · exact absurd (h1.trans h2.symm) hzne
    · exact ⟨z2, h2.1, h2.2, ha2z⟩
  · exact ⟨z1, h1.1, h1.2, ha1z⟩

/-- **Complete `r = 3, L = 8` closure under `hsingle` (zero `huniv`, Module #189).** -/
theorem r3_len8_false_of_hsingle {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2) :
    False := by
  obtain ⟨y, hyC, hyH, _⟩ :=
    r3_len8_s_has_off_nbr_multi hmax hconn hdisj hHno hG hκ
      hHne hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne
  exact hyC (hsingle y hyH)

end ProofGen.Conjecture199.BJCompR3Len8CaseB
