import ProofGen.Conjecture199.Conjecture199BJCompLemma13Len2r2

/-!
# WOWII Conjecture 199 — Explicit Forced Cross-Edge in `L = 2r + 2` (Module #118)

Strengthens Module #117 (`short_len_2r_add_2_same_comp`): in the short-segment
regime with `r = |AttSet| ≥ 2`, `L = 2r + 2`, single off-cycle component `H`,
and `1`-toughness (`NotInK G`), we have `|B \ C| = |C \ B| = 2`.

Writing `B \ C = {u1, u2}` and `C \ B = {w1, w2}` (for any pairing), the
reachability of `cyc u1` and `cyc u2` in `G - Vatt` forces an **explicit
cross-edge** between the two pairs:

    `G.Adj (cyc u1) (cyc w2) ∨ G.Adj (cyc u2) (cyc w1)`.

If neither cross-edge existed, then `{cyc u1, cyc w1}` would be closed under
adjacency in `G - Vatt` (since `H` is unreachable from `B ∪ C`, `B ∩ C` is
isolated in `G - Vatt`, `B` is independent, and `C` is independent), separating
`cyc u1` from `cyc u2`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13CrossEdge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13Len2r2
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Explicit forced cross-edge in `L = 2r + 2` (Module #118):**
Given distinct `u1, u2 ∈ B \ C` and distinct `w1, w2 ∈ C \ B` in the
short-segment regime with `L = 2r + 2`, single off-cycle component `H`, and
`NotInK G`, at least one of the two cross-edges `cyc u1 ~ cyc w2` or
`cyc u2 ~ cyc w1` must exist in `G`. -/
theorem short_len_2r_add_2_cross_edge {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    {u1 u2 w1 w2 : Fin L}
    (hu1 : u1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : u1 ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : w2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ w2) :
    G.Adj (cyc u1) (cyc w2) ∨ G.Adj (cyc u2) (cyc w1) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hno12, hno21⟩ := hno
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let A := AttSet G cyc H
  let B := A.image (@cSucc L)
  let C := A.image (@cPred L)
  let Vset := Vatt G cyc H
  have hBcard : B.card = A.card := Finset.card_image_of_injective A cSucc_injective
  have hCcard : C.card = A.card := Finset.card_image_of_injective A
    ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  change L + (B ∩ C).card = 3 * A.card at hid
  change L = 2 * A.card + 2 at hL2r2
  have hIcard : (B ∩ C).card = A.card - 2 := by omega
  have hBC_sdiff_card : (B \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_inter B C
    omega
  have hCB_sdiff_card : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at this
    omega
  have hBC_eq : B \ C = {u1, u2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu1
      · rw [Finset.mem_singleton.mp hx']; exact hu2
    · rw [Finset.card_pair hu_ne, hBC_sdiff_card]
  have hCB_eq : C \ B = {w1, w2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw1
      · rw [Finset.mem_singleton.mp hx']; exact hw2
    · rw [Finset.card_pair hw_ne, hCB_sdiff_card]
  have hcover : A ∪ B ∪ C = (Finset.univ : Finset (Fin L)) := by
    apply Finset.eq_univ_iff_forall.mpr
    intro k
    rcases cycle_vertex_classify hmax (by omega) hAtt k with
      hk | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_AttSet.mpr hk))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))
    · have h4 := hkin.1; have h3 := hshort c c' hnext; omega
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hmemU : ∀ k ∈ B, cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k ∈ C, cyc k ∈ WPred G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hBC_iso : ∀ s ∈ B ∩ C, ∀ y : V, G.Adj (cyc s) y → y ∈ Vset := by
    intro s hs y hsy
    have hsB : s ∈ B := (Finset.mem_inter.mp hs).1
    have hsC : s ∈ C := (Finset.mem_inter.mp hs).2
    by_cases hyH : y ∈ H
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsB
      exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨y, hyH, hsy⟩) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
      have ht_mem : t ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp ht_mem with htAB | htC
      · rcases Finset.mem_union.mp htAB with htA | htB
        · exact mem_Vatt.mpr ⟨t, mem_AttSet.mp htA, rfl⟩
        · exact (hU_indep (hmemU s hsB) (hmemU t htB) (G.ne_of_adj hsy) hsy).elim
      · exact (hW_indep (hmemW s hsC) (hmemW t htC) (G.ne_of_adj hsy) hsy).elim
  have hu1_notH : ∀ y ∈ H, ¬ G.Adj (cyc u1) y := by
    intro y hyH h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu1).1
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨y, hyH, heq ▸ h⟩
  have hw1_notH : ∀ y ∈ H, ¬ G.Adj (cyc w1) y := by
    intro y hyH h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw1).1
    have hpred : AttIdx G cyc H (cPred j) := ⟨y, hyH, heq ▸ h⟩
    exact false_of_att_consec hmax hconn hdisj hpred
      (by rw [cSucc_cPred]; exact mem_AttSet.mp hj)
  have hclosed : ∀ {p q : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk p q →
      (p.val = cyc u1 ∨ p.val = cyc w1) →
      (q.val = cyc u1 ∨ q.val = cyc w1) := by
    intro p q w hp
    induction w with
    | nil => exact hp
    | @cons x y z hadj _ ih =>
      apply ih
      have hy_notH : y.val ∉ H := by
        intro hyH
        rcases hp with hpx | hpx
        · exact hu1_notH y.val hyH (hpx ▸ hadj)
        · exact hw1_notH y.val hyH (hpx ▸ hadj)
      obtain ⟨t, ht⟩ := hsingle y.val hy_notH
      have hxy : G.Adj x.val (cyc t) := by rw [ht]; exact hadj
      have ht_mem : t ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp ht_mem with htAB | htC
      · rcases Finset.mem_union.mp htAB with htA | htB
        · exact absurd (by rw [← ht]; exact mem_Vatt.mpr ⟨t, mem_AttSet.mp htA, rfl⟩) y.property
        · by_cases htC' : t ∈ C
          · exact absurd (hBC_iso t (Finset.mem_inter.mpr ⟨htB, htC'⟩) x.val hxy.symm) x.property
          · have ht_sdiff : t ∈ ({u1, u2} : Finset (Fin L)) :=
              hBC_eq ▸ Finset.mem_sdiff.mpr ⟨htB, htC'⟩
            rcases Finset.mem_insert.mp ht_sdiff with rfl | ht_u2
            · exact Or.inl ht.symm
            · have heq_u2 : t = u2 := Finset.mem_singleton.mp ht_u2
              subst t
              rcases hp with hpx | hpx
              · exact (hU_indep (hmemU u1 (Finset.mem_sdiff.mp hu1).1)
                  (hmemU u2 (Finset.mem_sdiff.mp hu2).1)
                  (G.ne_of_adj (hpx ▸ hxy)) (hpx ▸ hxy)).elim
              · exact absurd (hpx ▸ hxy).symm hno21
      · by_cases htB' : t ∈ B
        · exact absurd (hBC_iso t (Finset.mem_inter.mpr ⟨htB', htC⟩) x.val hxy.symm) x.property
        · have ht_sdiff : t ∈ ({w1, w2} : Finset (Fin L)) :=
            hCB_eq ▸ Finset.mem_sdiff.mpr ⟨htC, htB'⟩
          rcases Finset.mem_insert.mp ht_sdiff with rfl | ht_w2
          · exact Or.inr ht.symm
          · have heq_w2 : t = w2 := Finset.mem_singleton.mp ht_w2
            subst t
            rcases hp with hpx | hpx
            · exact absurd (hpx ▸ hxy) hno12
            · exact (hW_indep (hmemW w1 (Finset.mem_sdiff.mp hw1).1)
                (hmemW w2 (Finset.mem_sdiff.mp hw2).1)
                (G.ne_of_adj (hpx ▸ hxy)) (hpx ▸ hxy)).elim
  obtain ⟨p, q, hp, hq, hreach⟩ :=
    short_len_2r_add_2_same_comp hmax hconn hdisj hHne hr2 hshort hL2r2 hsingle htough
      hu1 hu2 hu_ne
  obtain ⟨walk⟩ := hreach
  rcases hclosed walk (Or.inl hp) with h1 | h2
  · exact hu_ne (hcyc (hq.symm.trans h1)).symm
  · have hEq : u2 = w1 := hcyc (hq.symm.trans h2)
    exact (Finset.mem_sdiff.mp hu2).2 (hEq ▸ (Finset.mem_sdiff.mp hw1).1)

end ProofGen.Conjecture199.BJCompLemma13CrossEdge