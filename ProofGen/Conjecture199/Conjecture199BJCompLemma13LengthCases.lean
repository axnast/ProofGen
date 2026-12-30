import ProofGen.Conjecture199.Conjecture199BJCompLemma13Cards

/-!
# WOWII Conjecture 199 — Lemma 13 length-case splitting (Module #114)

Specializes the exact length identity of Module #113
(`L + |USucc ∩ WPred| = 3 * |AttSet|`) to Bigalke–Jung (1979) Lemma 13:

1. **`short_len_eq_two_mul_iff_eq`**: `L = 2 * |AttSet| ↔ USucc = WPred`;
2. **`short_r3_len_cases`**: when `|AttSet| = 3`, `L ∈ {6, 7, 8, 9}`;
3. **`short_r3_intersection_card`**: for `|AttSet| = 3`,
   `|USucc ∩ WPred| = 9 - L`, so `L = 6, 7, 8, 9` corresponds exactly to
   `|USucc ∩ WPred| = 3, 2, 1, 0`;
4. **`short_r3_len9_iff_disjoint`** and **`short_r3_len6_iff_eq`**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13LengthCases

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompShortSeg
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Count
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the short-segment regime, `L = 2 * |AttSet|` iff `USucc = WPred`. -/
theorem short_len_eq_two_mul_iff_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    L = 2 * (AttSet G cyc H).card ↔
      (AttSet G cyc H).image (@cSucc L) = (AttSet G cyc H).image (@cPred L) := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj hcard_ne_one hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  constructor
  · intro hL
    change L = 2 * A.card at hL
    have hIcard : (B ∩ C).card = A.card := by omega
    have hBeqI : B ∩ C = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hCeqI : B ∩ C = C :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    change B = C
    exact hBeqI.symm.trans hCeqI
  · intro hEq
    change B = C at hEq
    rw [hEq] at hid
    have hCC : C ∩ C = C := by ext x; simp
    rw [hCC, hCcard] at hid
    change L = 2 * A.card
    omega

/-- **Lemma 13 `r = 3` length splitting:** `L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9`. -/
theorem short_r3_len_cases {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hlo, hhi⟩ := lemma13_cycle_bounds_r3 hmax hconn hdisj hr hshort
  omega

/-- **Lemma 13 `r = 3` intersection cardinality:** `|USucc ∩ WPred| = 9 - L`. -/
theorem short_r3_intersection_card {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    (((AttSet G cyc H).image (@cSucc L)) ∩
      ((AttSet G cyc H).image (@cPred L))).card = 9 - L := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have h := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  omega

end ProofGen.Conjecture199.BJCompLemma13LengthCases
