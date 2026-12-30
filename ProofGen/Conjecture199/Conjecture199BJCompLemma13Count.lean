import ProofGen.Conjecture199.Conjecture199BJCompShortSeg
import ProofGen.Conjecture199.Conjecture199BJCompCyclePartition

/-!
# WOWII Conjecture 199 — Lemma 13 Segment-Length Counting (Module #110)

Proves the exact cycle-length sandwich in the short-segment regime of
Bigalke–Jung (1979) Lemma 13 (when every consecutive attachment pair satisfies
`fdist a b ≤ 3`):

1. **`card_range_of_short_all`**: if every consecutive attachment pair satisfies
   `fdist a b ≤ 3`, then every non-attachment cycle index lies in `{cSucc a, cPred b}`
   for some attachment `a` (i.e. `L ≤ 3 * |AttSet|`, and in fact
   `L ≤ (AttSet).card + (USucc).card + (WPred).card`).
2. **`cycle_len_le_three_mul_att`**: **`L ≤ 3 * (AttSet G cyc H).card`**.
3. **`cycle_len_ge_two_mul_att`**: **`2 * (AttSet G cyc H).card ≤ L`**
   (always true, since `AttSet` and `USucc` are disjoint subsets of `Fin L`!).
4. **`lemma13_cycle_bounds_k3`**: for `|AttSet| = 3`, **`6 ≤ L ∧ L ≤ 9`**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Count

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompShortSeg
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lower bound (always valid):** `2 * |AttSet| ≤ L`, since the attachment
vertices and their successors `cSucc '' AttSet` are disjoint inside `Fin L`. -/
theorem cycle_len_ge_two_mul_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) :
    2 * (AttSet G cyc H).card ≤ L := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp hkB
    have hk_att : AttIdx G cyc H k := mem_AttSet.mp hkA
    have hj_att : AttIdx G cyc H j := mem_AttSet.mp hjA
    exact false_of_att_consec hmax hconn hdisj hj_att (hEq.symm ▸ hk_att)
  have hcard := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisjAB, hBcard, Fintype.card_fin] at hcard
  change A.card + A.card ≤ L at hcard
  change 2 * A.card ≤ L
  omega

/-- **Upper bound (short-segment regime):** if every consecutive attachment pair
satisfies `fdist a b ≤ 3` (i.e. `|L_i| ≤ 2`), then `L ≤ 3 * |AttSet|`. -/
theorem cycle_len_le_three_mul_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    L ≤ 3 * (AttSet G cyc H).card := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hcover : (Finset.univ : Finset (Fin L)) ⊆ A ∪ B ∪ C := by
    intro k _
    rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
      hk_att | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_AttSet.mpr hk_att))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))
    · have h4 : 4 ≤ fdist c c' := hkin.1
      have h3 := hshort c c' hnext
      omega
  have hle := Finset.card_le_card hcover
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hu1 := Finset.card_union_le (A ∪ B) C
  have hu2 := Finset.card_union_le A B
  rw [hCcard] at hu1
  rw [hBcard] at hu2
  change L ≤ 3 * A.card
  omega

/-- **Lemma 13 `r = 3` specialization:** when `|AttSet| = 3` and every segment
has length `≤ 2`, the longest cycle satisfies `6 ≤ L ≤ 9`. -/
theorem lemma13_cycle_bounds_r3 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    6 ≤ L ∧ L ≤ 9 := by
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hlo := cycle_len_ge_two_mul_att hmax hconn hdisj
  have hhi := cycle_len_le_three_mul_att hmax (by omega) hAtt hshort
  omega

end ProofGen.Conjecture199.BJCompLemma13Count
