import ProofGen.Conjecture199.Conjecture199BJCompLemma13Count

/-!
# WOWII Conjecture 199 — Lemma 13 exact length identity (Module #113)

In the short-segment regime of Bigalke–Jung (1979) Lemma 13 (every consecutive
attachment pair has `fdist a b ≤ 3`, i.e. `|L_i| ≤ 2`), let `A = AttSet`,
`B = A.image cSucc = USucc` and `C = A.image cPred = WPred`.  Then `A, B, C`
cover all of `Fin L`, `A` is disjoint from `B` and from `C`, and the exact
cycle-length identity holds:

    `L + (B ∩ C).card = 3 * A.card`  (equivalently `L = 3 * r - |B ∩ C|`).

Consequently `L = 3 * r` iff `B` and `C` are disjoint, and `L = 2 * r` iff
`B = C`.  For `r = 3` this pins the four possible lengths `6, 7, 8, 9` to
`|B ∩ C| = 3, 2, 1, 0` respectively — the combinatorial backbone of the
Petersen identification in Lemma 13.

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

namespace ProofGen.Conjecture199.BJCompLemma13Cards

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
open ProofGen.Conjecture199.BJCompFinalStep3
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the short-segment regime, `AttSet` is disjoint from `image cPred AttSet`:
the predecessor of an attachment is never itself an attachment. -/
lemma short_disj_A_C {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    Disjoint (AttSet G cyc H) ((AttSet G cyc H).image (@cPred L)) := by
  classical
  rw [Finset.disjoint_left]
  intro k hkA hkC
  obtain ⟨b, hbA, hEq⟩ := Finset.mem_image.mp hkC
  have hk : AttIdx G cyc H k := mem_AttSet.mp hkA
  have hb : AttIdx G cyc H b := mem_AttSet.mp hbA
  obtain ⟨a, hnext⟩ := exists_prev_att hcard_ne_one hAtt b hb
  have hle := hshort a b hnext
  have hge : 2 ≤ fdist a b := IsNextAtt.fdist_ge_two hmax hconn hdisj hnext
  have hEq' : cPred b = k := hEq
  have hbpred : fdist a (cPred b) = fdist a b - 1 := by
    have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have h1 : pos a b = fdist a b := rfl
    have h2 : pos a (cPred b) = fdist a (cPred b) := rfl
    omega
  have hak_pos : 1 ≤ fdist a k := by
    rw [← hEq', hbpred]
    omega
  have hak_le : fdist a k ≤ 2 := by
    rw [← hEq', hbpred]
    omega
  by_cases h1 : fdist a k = 1
  · have hksucc : cSucc a = k := by
      have hiter : (ProofGen.Conjecture199.next^[1]) a = k := by
        simpa [h1] using next_iter_fdist a k
      simpa [cSucc_eq_next] using hiter
    exact false_of_att_consec hmax hconn hdisj hnext.att_a (hksucc ▸ hk)
  · have hdk : fdist a k = 2 := by omega
    have hkfd : fdist a k = fdist a b - 1 := by
      rw [← hEq']
      exact hbpred
    have hpos_lt : pos a k < pos a b := by
      have h1' : pos a k = fdist a k := rfl
      have h2' : pos a b = fdist a b := rfl
      rw [h1', h2']
      omega
    have hOn : OnOpen a b k := ⟨by omega, hpos_lt⟩
    exact hnext.not_att_of_onOpen hOn hk

/-- **Exact length identity in the short-segment regime:**
`L + |(image cSucc AttSet) ∩ (image cPred AttSet)| = 3 * |AttSet|`. -/
theorem short_cycle_len_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    L + (((AttSet G cyc H).image (@cSucc L)) ∩
      ((AttSet G cyc H).image (@cPred L))).card =
      3 * (AttSet G cyc H).card := by
  classical
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hcover : A ∪ B ∪ C = (Finset.univ : Finset (Fin L)) := by
    apply Finset.eq_univ_iff_forall.mpr
    intro k
    rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
      hk | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_AttSet.mpr hk))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))
    · have h4 := hkin.1
      have h3 := hshort c c' hnext
      omega
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp hkB
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hjA)
      (hEq.symm ▸ mem_AttSet.mp hkA)
  have hdisjAC : Disjoint A C := short_disj_A_C hmax hconn hdisj hcard_ne_one
    hAtt hshort
  have hA_BC : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    intro x hxA hxBC
    rcases Finset.mem_union.mp hxBC with hxB | hxC
    · exact Finset.disjoint_left.mp hdisjAB hxA hxB
    · exact Finset.disjoint_left.mp hdisjAC hxA hxC
  have hBCunion : (A ∪ B ∪ C) = A ∪ (B ∪ C) := by
    ext x; simp
  have hBCcard : (B ∪ C).card + (B ∩ C).card = B.card + C.card := by
    rw [Finset.card_union_add_card_inter]
  rw [hBcard, hCcard] at hBCcard
  have hcard_univ : (A ∪ (B ∪ C)).card = L := by
    rw [← hBCunion, hcover, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hA_BC] at hcard_univ
  change A.card + (B ∪ C).card = L at hcard_univ
  change L + (B ∩ C).card = 3 * A.card
  omega

/-- **`L = 3 * r` iff `USucc` and `WPred` are disjoint** in the short-segment
regime. -/
theorem short_len_eq_three_mul_iff_disjoint {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    L = 3 * (AttSet G cyc H).card ↔
      Disjoint ((AttSet G cyc H).image (@cSucc L))
        ((AttSet G cyc H).image (@cPred L)) := by
  classical
  have h := short_cycle_len_eq hmax hconn hdisj hcard_ne_one hAtt hshort
  constructor
  · intro hL
    have hI0 : (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 := by omega
    rw [Finset.card_eq_zero] at hI0
    exact Finset.disjoint_iff_inter_eq_empty.mpr hI0
  · intro hdisjBC
    have hI0 : ((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L)) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hdisjBC
    rw [hI0, Finset.card_empty] at h
    omega

end ProofGen.Conjecture199.BJCompLemma13Cards
