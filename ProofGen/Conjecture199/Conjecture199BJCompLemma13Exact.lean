import ProofGen.Conjecture199.Conjecture199BJCompLemma13Count

/-!
# WOWII Conjecture 199 — Lemma 13 Extremal `L = 3r` Structure (Module #111)

Tightens `BJCompLemma13Count` (Module #110):
1. `len2_of_short_all_and_len_eq`: if every consecutive attachment pair satisfies
   `fdist a b ≤ 3` and `L = 3 * |AttSet|`, then **every** consecutive attachment
   pair satisfies `fdist a b = 3` (`|L_i| = 2` for ALL `i`).
   (Otherwise some pair has `fdist a0 b0 = 2`, forcing `cSucc a0 = cPred b0 ∈
   (cSucc '' A) ∩ (cPred '' A)` and thus `L < 3 * |AttSet|`.)
2. `len2_every_seg_isolated_of_len_eq`: applies `BJCompShortSeg.len2_adj_and_isolated`
   uniformly to every consecutive attachment pair.
3. `lemma13_r3_L9_all_len2`: for `|AttSet| = 3` and `L = 9` (the Petersen
   cycle-length slice!), every segment has length 2 with `u_i ~ w_i`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Exact

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompShortSeg
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every consecutive attachment pair satisfies `fdist a b ≤ 3` and
`L = 3 * |AttSet|`, then every consecutive attachment pair satisfies `fdist a b = 3`. -/
theorem len2_of_short_all_and_len_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL3r : L = 3 * (AttSet G cyc H).card)
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0) :
    fdist a0 b0 = 3 := by
  classical
  have hle : fdist a0 b0 ≤ 3 := hshort a0 b0 hnext0
  rcases fdist_eq_two_or_three_of_le_three hmax hconn hdisj hnext0 hle with h2 | h3
  · exfalso
    have hEq : cSucc a0 = cPred b0 :=
      (len1_eq_and_isolated hmax hconn hdisj hnext0 h2).1
    let A := AttSet G cyc H
    let B := A.image (@cSucc L)
    let C := A.image (@cPred L)
    have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
    have hCcard : C.card = A.card := Finset.card_image_of_injective A
      ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
    have hmemB : cSucc a0 ∈ B := Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext0.att_a)
    have hmemC : cSucc a0 ∈ C := by
      rw [hEq]
      exact Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext0.att_b)
    have hinter_pos : 1 ≤ (B ∩ C).card :=
      Finset.card_pos.mpr ⟨cSucc a0, Finset.mem_inter.mpr ⟨hmemB, hmemC⟩⟩
    have hBC_card : (B ∪ C).card + (B ∩ C).card = B.card + C.card :=
      Finset.card_union_add_card_inter B C
    have hcover : (Finset.univ : Finset (Fin L)) ⊆ A ∪ (B ∪ C) := by
      intro k _
      rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
        hk_att | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
      · exact Finset.mem_union_left _ (mem_AttSet.mpr hk_att)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b)))
      · have h4 : 4 ≤ fdist c c' := hkin.1
        have h3' := hshort c c' hnext
        omega
    have hle_univ := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hle_univ
    have hu := Finset.card_union_le A (B ∪ C)
    change L = 3 * A.card at hL3r
    omega
  · exact h3

/-- In the extremal short-segment case `L = 3 * |AttSet|`, every consecutive
attachment pair satisfies the full length-2 isolation properties. -/
theorem len2_every_seg_isolated_of_len_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL3r : L = 3 * (AttSet G cyc H).card)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b) :
    fdist a b = 3 ∧
    cSucc (cSucc a) = cPred b ∧
    G.Adj (cyc (cSucc a)) (cyc (cPred b)) ∧
    (∀ h ∈ H, ¬ G.Adj (cyc (cSucc a)) h) ∧
    (∀ h ∈ H, ¬ G.Adj (cyc (cPred b)) h) ∧
    (∀ u ∈ USucc G cyc H, u ≠ cyc (cSucc a) → ¬ G.Adj (cyc (cSucc a)) u) ∧
    (∀ w ∈ WPred G cyc H, w ≠ cyc (cPred b) → ¬ G.Adj (cyc (cPred b)) w) := by
  have h3 := len2_of_short_all_and_len_eq hmax hconn hdisj hcard_ne_one hAtt
    hshort hL3r hnext
  exact ⟨h3, len2_adj_and_isolated hmax hconn hdisj hnext h3⟩

/-- Specialization to the Petersen cycle-length slice `|AttSet| = 3, L = 9`:
every segment has length 2 with `u_i ~ w_i`. -/
theorem lemma13_r3_L9_all_len2 {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin 9, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    {a b : Fin 9} (hnext : IsNextAtt G cyc H a b) :
    fdist a b = 3 := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  exact len2_of_short_all_and_len_eq hmax hconn hdisj (by omega) hAtt
    hshort (by omega) hnext

end ProofGen.Conjecture199.BJCompLemma13Exact
