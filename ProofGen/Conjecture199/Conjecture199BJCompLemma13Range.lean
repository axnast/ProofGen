import ProofGen.Conjecture199.Conjecture199BJCompLemma13No2r1

/-!
# WOWII Conjecture 199 — All-`r` Lemma 13 Range Theorem (`2r + 2 ≤ L ≤ 3r`) (Module #133)

Unites Modules #112 (`L ≠ 2r`), #113 (`L + |B ∩ C| = 3r`), and #116 (`L ≠ 2r + 1`)
into a single **all-`r` (`r ≥ 2`)** structural bound for the short-segment regime
(`∀ a b, IsNextAtt a b → fdist a b ≤ 3`, single off-cycle component `H`, `NotInK G`):

1. **`short_len_range_2r2_to_3r`**: `2 * r + 2 ≤ L ∧ L ≤ 3 * r`.
2. **`short_len_inter_card_le_r_sub_2`**: `(B ∩ C).card ≤ r - 2`.
3. **`short_len_sdiff_card_ge_two`**: `2 ≤ (B \ C).card ∧ 2 ≤ (C \ B).card`
   (i.e. **at least two** length-2 segments exist for every `r ≥ 2`).
4. **`short_r4_len_cases`**: for `r = 4`, `L = 10 ∨ L = 11 ∨ L = 12`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Range

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13AllLen1
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13No2r1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` Lemma 13 cycle-length range (Module #133):**
In the short-segment regime with `r = |AttSet| ≥ 2`, single off-cycle
component `H`, and `1`-toughness (`NotInK G`), we have `2r + 2 ≤ L ≤ 3r`. -/
theorem short_len_range_2r2_to_3r {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    2 * (AttSet G cyc H).card + 2 ≤ L ∧ L ≤ 3 * (AttSet G cyc H).card := by
  classical
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ A.image (@cPred L)).card = 3 * A.card at hid
  have hI_le : (B ∩ A.image (@cPred L)).card ≤ A.card := by
    calc (B ∩ A.image (@cPred L)).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
      _ = A.card := hBcard
  have hge2r : 2 * A.card ≤ L := by omega
  have hle3r : L ≤ 3 * A.card := by omega
  have hne2r : L ≠ 2 * A.card := fun h =>
    all_len1_not_notInK_of_single_comp hmax hconn hdisj hHne hAtt h hsingle htough
  have hne2r1 : L ≠ 2 * A.card + 1 := fun h =>
    short_len_2r_add_1_not_notInK_of_single_comp hmax hconn hdisj hHne hr2 hshort h hsingle htough
  change 2 * A.card + 2 ≤ L ∧ L ≤ 3 * A.card
  exact ⟨by omega, hle3r⟩

/-- **Upper bound on length-1 segments for all `r ≥ 2`:** `|B ∩ C| ≤ r - 2`. -/
theorem short_len_inter_card_le_r_sub_2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    (((AttSet G cyc H).image (@cSucc L)) ∩
      ((AttSet G cyc H).image (@cPred L))).card ≤ (AttSet G cyc H).card - 2 := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  obtain ⟨hlo, _⟩ := short_len_range_2r2_to_3r hmax hconn hdisj hHne hr2 hshort hsingle htough
  omega

/-- **At least two length-2 segments exist for all `r ≥ 2`:**
`2 ≤ |B \ C| ∧ 2 ≤ |C \ B|`. -/
theorem short_len_sdiff_card_ge_two {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    2 ≤ (((AttSet G cyc H).image (@cSucc L)) \ ((AttSet G cyc H).image (@cPred L))).card ∧
    2 ≤ (((AttSet G cyc H).image (@cPred L)) \ ((AttSet G cyc H).image (@cSucc L))).card := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hIle : (B ∩ C).card ≤ A.card - 2 :=
    short_len_inter_card_le_r_sub_2 hmax hconn hdisj hHne hr2 hshort hsingle htough
  have h1 := Finset.card_sdiff_add_card_inter B C
  have h2 := Finset.card_sdiff_add_card_inter C B
  rw [Finset.inter_comm] at h2
  have hrA : 2 ≤ A.card := hr2
  change 2 ≤ (B \ C).card ∧ 2 ≤ (C \ B).card
  exact ⟨by omega, by omega⟩

/-- **Lemma 13 `r = 4` length splitting (Module #133):**
`L = 10 ∨ L = 11 ∨ L = 12` (corresponding to `|B ∩ C| = 2, 1, 0`). -/
theorem short_r4_len_cases {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 4)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G) :
    L = 10 ∨ L = 11 ∨ L = 12 := by
  obtain ⟨hlo, hhi⟩ := short_len_range_2r2_to_3r hmax hconn hdisj hHne (by omega) hshort hsingle htough
  omega

end ProofGen.Conjecture199.BJCompLemma13Range
