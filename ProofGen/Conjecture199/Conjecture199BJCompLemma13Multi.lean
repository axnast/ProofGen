import ProofGen.Conjecture199.Conjecture199BJCompLemma13No2r1
import ProofGen.Conjecture199.Conjecture199BJCompLemma13AllLen1
import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Elimination of `L = 2r` and `L = 2r + 1` (Module #169)

Eliminates the `hsingle` (single off-cycle component) hypothesis from:
- Module #112 (`BJCompLemma13AllLen1.all_len1_not_notInK_of_single_comp`), and
- Module #116 (`BJCompLemma13No2r1.short_len_2r_add_1_not_notInK_of_single_comp`)!

In the short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`) with
arbitrary off-cycle components of `G - (C ∪ H)`:
For any `s ∈ B ∩ C` (`B = A.image cSucc`, `C = A.image cPred`), NO walk in
`G - Vatt` can go from `cyc s` to ANY `cyc t` with `t ∈ (B ∪ C) \ {s}` or to
ANY vertex of `H`!

Consequences (zero `hsingle` assumption!):
1. **`all_len1_not_notInK_multi`**: eliminates `L = 2r` for all `r ≥ 2`.
2. **`short_len_2r_add_1_not_notInK_multi`**: eliminates `L = 2r + 1` for all `r ≥ 2`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Multi

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13AllLen1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the short-segment regime, `A ∪ B ∪ C` covers `Fin L`. -/
lemma short_cycle_cover_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3) :
    AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) ∪
      (AttSet G cyc H).image (@cPred L) = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro k
  rcases cycle_vertex_classify hmax hcard_ne_one hAtt k with
    hk | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_AttSet.mpr hk))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_a)))
  · exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (mem_AttSet.mpr hnext.att_b))
  · have h4 := hkin.1; have h3 := hshort c c' hnext; omega

/-- In the short-segment regime, any walk in `G - Vatt` starting in `H` stays in `H`. -/
lemma walk_from_H_stays_in_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    {p q : {x : V // x ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ}}
    (w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk p q)
    (hp : p.val ∈ H) : q.val ∈ H := by
  classical
  have hcover := short_cycle_cover_eq hmax hcard_ne_one hAtt hshort
  induction w with
  | nil => exact hp
  | @cons x y z hadj _ ih =>
    apply ih
    by_contra hyH
    obtain ⟨t, ht⟩ := hHno x.val hp y.val hyH hadj
    have hx_adj : G.Adj x.val (cyc t) := by rw [ht]; exact hadj
    have ht_mem : t ∈ AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) ∪
        (AttSet G cyc H).image (@cPred L) := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp ht_mem with htAB | htC
    · rcases Finset.mem_union.mp htAB with htA | htB
      · exact y.property (by rw [← ht]; exact mem_Vatt.mpr ⟨t, mem_AttSet.mp htA, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htB
        exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨x.val, hp, hx_adj.symm⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htC
      have hpred : AttIdx G cyc H (cPred j) := ⟨x.val, hp, hx_adj.symm⟩
      exact false_of_att_consec hmax hconn hdisj hpred
        (by rw [cSucc_cPred]; exact mem_AttSet.mp hj)

/-- Helper: given a simple walk in `G - Vatt` starting outside `C ∪ H`, avoiding
`cyc s`, and ending at a cycle vertex `cyc u` (`u ≠ s`), extract its first hit
on `C` as a clean path avoiding `Vatt`, `C`, and `H` on all earlier vertices. -/
private lemma first_cycle_hit_in_delVatt {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {s : Fin L}
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    {x y : {v : V // v ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ}}
    (r : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk x y)
    (hr : r.IsPath)
    (hns : ∀ v ∈ r.support, v.val ≠ cyc s)
    (hxC : ¬ Cmem cyc x.val) (hxH : x.val ∉ H)
    (hy : ∃ u : Fin L, u ≠ s ∧ y.val = cyc u) :
    ∃ (u : Fin L) (p0 : G.Walk x.val (cyc u)),
      u ≠ s ∧ u ∉ AttSet G cyc H ∧ p0.IsPath ∧
      (∀ z ∈ p0.support, z ∈ r.support.map Subtype.val) ∧
      (∀ z ∈ p0.support, z ≠ cyc u → ¬ Cmem cyc z ∧ z ∉ H) := by
  induction r with
  | nil =>
    obtain ⟨u, _, heq⟩ := hy
    exact (hxC ⟨u, heq.symm⟩).elim
  | @cons x0 y1 z1 h1 r1 ih1 =>
    have h1G : G.Adj x0.val y1.val := h1
    have hr1 : r1.IsPath := ((Walk.cons_isPath_iff h1 r1).mp hr).1
    have hx0_not : x0 ∉ r1.support := ((Walk.cons_isPath_iff h1 r1).mp hr).2
    have hns1 : ∀ v ∈ r1.support, v.val ≠ cyc s :=
      fun v hv => hns v (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
    by_cases hy1H : y1.val ∈ H
    · obtain ⟨u, hu⟩ := hHno y1.val hy1H x0.val hxH h1G.symm
      exact (hxC ⟨u, hu⟩).elim
    · by_cases hy1C : Cmem cyc y1.val
      · obtain ⟨u, hu⟩ := hy1C
        have hus : u ≠ s := fun he =>
          hns1 y1 (Walk.start_mem_support r1) (by rw [← hu, he])
        have huA : u ∉ AttSet G cyc H := fun hA =>
          y1.property (by rw [← hu]; exact mem_Vatt.mpr ⟨u, mem_AttSet.mp hA, rfl⟩)
        have hne_xy : x0.val ≠ cyc u := fun he => hxC ⟨u, he.symm⟩
        let p0 : G.Walk x0.val (cyc u) := Walk.cons (hu ▸ h1G) Walk.nil
        refine ⟨u, p0, hus, huA,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_xy]), ?_, ?_⟩
        · intro z hz
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rw [Walk.support_cons, List.map_cons]
          rcases hz with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (by
              rw [hu]; exact List.mem_map_of_mem (f := Subtype.val) (Walk.start_mem_support r1))
        · intro z hz hzu
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨hxC, hxH⟩
          · exact absurd rfl hzu
      · obtain ⟨u, p1, hus, huA, hp1, hsub1, hclean1⟩ := ih1 hr1 hns1 hy1C hy1H hy
        have hx0_not_p1 : x0.val ∉ p1.support := by
          intro hm
          obtain ⟨v, hv, hveq⟩ := List.mem_map.mp (hsub1 x0.val hm)
          exact hx0_not (Subtype.ext hveq ▸ hv)
        let p0 : G.Walk x0.val (cyc u) := Walk.cons h1G p1
        refine ⟨u, p0, hus, huA, hp1.cons hx0_not_p1, ?_, ?_⟩
        · intro z hz
          simp only [p0, Walk.support_cons, List.mem_cons] at hz
          rw [Walk.support_cons, List.map_cons]
          rcases hz with rfl | hz1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub1 z hz1)
        · intro z hz hzu
          simp only [p0, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz1
          · exact ⟨hxC, hxH⟩
          · exact hclean1 z hz1 hzu

/-- **Key zero-`hsingle` separation lemma (Module #169):**
In the short-segment regime, for any `s ∈ B ∩ C`, NO walk in `G - Vatt` can
connect `cyc s` to any `cyc t` with `t ≠ s`. -/
lemma no_walk_BC_inter_to_other_in_delVatt {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    {s : Fin L}
    (hs : s ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L))
    {p q : {x : V // x ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ}}
    (w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk p q)
    (hp : p.val = cyc s)
    {t : Fin L} (hq : q.val = cyc t) :
    s = t := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcover := short_cycle_cover_eq hmax hcard_ne_one hAtt hshort
  by_contra hst
  have hex_arc : ∃ u : Fin L, u ≠ s ∧ u ∉ AttSet G cyc H ∧
      Nonempty (Arc G cyc H (cyc s) (cyc u)) := by
    have hwp : w.toPath.val.IsPath := w.toPath.property
    cases hpw : w.toPath.val with
    | nil =>
      exact (hst (hcyc (hp.symm.trans hq))).elim
    | cons hadj rest =>
      rename_i y0
      rw [hpw] at hwp
      have hadjG : G.Adj p.val y0.val := hadj
      have hr : rest.IsPath := ((Walk.cons_isPath_iff hadj rest).mp hwp).1
      have ha_not : p ∉ rest.support := ((Walk.cons_isPath_iff hadj rest).mp hwp).2
      have hns : ∀ v ∈ rest.support, v.val ≠ cyc s := fun v hv he =>
        ha_not (Subtype.ext (he.trans hp.symm) ▸ hv)
      by_cases hy0H : y0.val ∈ H
      · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
        exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj)
          ⟨y0.val, hy0H, by rw [hEq, ← hp]; exact hadjG⟩) id
      · by_cases hy0C : Cmem cyc y0.val
        · obtain ⟨u, hu⟩ := hy0C
          have hus : u ≠ s := fun he =>
            hns y0 (Walk.start_mem_support rest) (by rw [← hu, he])
          have huA : u ∉ AttSet G cyc H := fun hA =>
            y0.property (by rw [← hu]; exact mem_Vatt.mpr ⟨u, mem_AttSet.mp hA, rfl⟩)
          exact ⟨u, hus, huA, ⟨Arc.of_adj (by rw [← hp, hu]; exact hadjG)⟩⟩
        · obtain ⟨u, p0, hus, huA, _, _, hclean⟩ :=
            first_cycle_hit_in_delVatt hHno rest hr hns hy0C hy0H ⟨t, Ne.symm hst, hq⟩
          refine ⟨u, hus, huA, ⟨Arc.ofWalk (Walk.cons (hp ▸ hadjG) p0) ?_⟩⟩
          intro z hz hzs hzu
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz1
          · exact absurd rfl hzs
          · exact hclean z hz1 hzu
  obtain ⟨u, hus, huA, ⟨Barc⟩⟩ := hex_arc
  have hu_mem : u ∈ AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) ∪
      (AttSet G cyc H).image (@cPred L) := by rw [hcover]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hu_mem with huAB | huC
  · rcases Finset.mem_union.mp huAB with huA' | huB
    · exact huA huA'
    · obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
      obtain ⟨j, hj, huj⟩ := Finset.mem_image.mp huB
      have hij : i ≠ j := fun h => hus (by rw [← hsi, ← huj, h])
      exact no_arc_USucc_distinct hmax hconn hdisj hij (mem_AttSet.mp hi) (mem_AttSet.mp hj)
        (by rw [hsi, huj]; exact Barc)
  · obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).2
    obtain ⟨j, hj, huj⟩ := Finset.mem_image.mp huC
    have hij : i ≠ j := fun h => hus (by rw [← hsi, ← huj, h])
    exact no_arc_WPred_distinct hmax hconn hdisj hij (mem_AttSet.mp hi) (mem_AttSet.mp hj)
      (by rw [hsi, huj]; exact Barc)

/-- **Zero-`hsingle` elimination of `L = 2r` (Module #169):**
Generalizes Module #112 to arbitrary off-cycle components of `G - (C ∪ H)`. -/
theorem all_len1_not_notInK_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hL2r : L = 2 * (AttSet G cyc H).card) :
    ¬ NotInK G := by
  classical
  intro hnt
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hcover := all_len1_cover hmax hconn hdisj hL2r
  have hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3 := by
    intro a b hnext
    by_contra hgt
    have h4 : 4 ≤ fdist a b := by omega
    have hpos2 : pos a (cSucc (cSucc a)) = 2 := by
      have h1 : pos a (cSucc a) = 1 := pos_cSucc_self hmax.1.1 a
      have h2 := pos_cSucc_of_ne (base := a) (a := cSucc a) (by
        intro he
        have hp := congrArg (pos a) (congrArg cPred he)
        rw [cPred_cSucc] at hp
        have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hmax.1.1 a
        have hlt := pos_lt a b
        omega)
      omega
    have hmem : cSucc (cSucc a) ∈ AttSet G cyc H ∪ (AttSet G cyc H).image (@cSucc L) := by
      rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with hA | hB
    · have hmin := hnext.min (mem_AttSet.mp hA) (by
        intro he; rw [he, pos_self] at hpos2; omega)
      have hf2 : fdist a (cSucc (cSucc a)) = 2 := hpos2
      omega
    · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hB
      have hj_eq : j = cSucc a := cSucc_injective hEq
      rw [hj_eq] at hj
      exact false_of_att_consec hmax hconn hdisj hnext.att_a (mem_AttSet.mp hj)
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  have hIcard : ((AttSet G cyc H).image (@cSucc L) ∩
      (AttSet G cyc H).image (@cPred L)).card = (AttSet G cyc H).card := by omega
  let I : Finset (Fin L) :=
    (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L)
  obtain ⟨h0, hh0⟩ := hHne
  let Vset : Finset V := Vatt G cyc H
  have hVcard : Vset.card = (AttSet G cyc H).card := card_Vatt_eq_AttSet hcyc
  let S : Finset V := insert h0 (I.image cyc)
  have hS_notV : ∀ x ∈ S, x ∉ Vset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact not_mem_Vatt_of_mem_H hdisj hh0
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx1
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := mem_Vatt.mp hm
      have hjs : j = s := hcyc hj_eq
      subst hjs
      obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
      exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi) (hEq ▸ hj)
  have hh0_not_img : h0 ∉ I.image cyc := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    exact hdisj h0 hh0 s hs.symm
  have hScard : S.card = (AttSet G cyc H).card + 1 := by
    rw [Finset.card_insert_of_notMem hh0_not_img,
        Finset.card_image_of_injective _ hcyc, hIcard]
  let f : {x : V // x ∈ S} → (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
    fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, hS_notV x hx⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
      (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
    rw [SimpleGraph.ConnectedComponent.eq] at hxy
    obtain ⟨w⟩ := hxy
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · have hyH := walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega) hAtt hshort w hh0
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · rfl
      · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hy1
        exact absurd (heq ▸ hyH) (fun h => hdisj (cyc s) h s rfl)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx1
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · have hsH := walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega) hAtt hshort w.reverse hh0
        exact absurd hsH (fun h => hdisj (cyc s) h s rfl)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy1
        exact congrArg cyc (no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
          (by omega) hAtt hshort hs w rfl rfl)
  have hcard_cc : (AttSet G cyc H).card + 1 ≤
      Nat.card (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent := by
    have h1 := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at h1
    omega
  have hVne : Vset.Nonempty := by
    obtain ⟨a, ha⟩ := hAtt
    exact ⟨cyc a, mem_Vatt.mpr ⟨a, mem_AttSet.mp ha, rfl⟩⟩
  have hle := hnt Vset hVne
  omega

/-- **Zero-`hsingle` elimination of `L = 2r + 1` (Module #169):**
Generalizes Module #116 to arbitrary off-cycle components of `G - (C ∪ H)`. -/
theorem short_len_2r_add_1_not_notInK_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hL2r1 : L = 2 * (AttSet G cyc H).card + 1) :
    ¬ NotInK G := by
  classical
  intro hnt
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  let B := (AttSet G cyc H).image (@cSucc L)
  let C := (AttSet G cyc H).image (@cPred L)
  have hBcard : B.card = (AttSet G cyc H).card :=
    Finset.card_image_of_injective (AttSet G cyc H) cSucc_injective
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega) hAtt hshort
  have hIcard : (B ∩ C).card = (AttSet G cyc H).card - 1 := by
    change L + (B ∩ C).card = 3 * (AttSet G cyc H).card at hid
    omega
  have hBC_sdiff_card : (B \ C).card = 1 := by
    have := Finset.card_sdiff_add_card_inter B C
    omega
  obtain ⟨uIdx, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (B \ C).card)
  have huB : uIdx ∈ B := (Finset.mem_sdiff.mp hu_mem).1
  have hu_notC : uIdx ∉ C := (Finset.mem_sdiff.mp hu_mem).2
  obtain ⟨h0, hh0⟩ := hHne
  let Vset : Finset V := Vatt G cyc H
  have hVcard : Vset.card = (AttSet G cyc H).card := card_Vatt_eq_AttSet hcyc
  let S : Finset V := insert h0 (insert (cyc uIdx) ((B ∩ C).image cyc))
  have hS_notV : ∀ x ∈ S, x ∉ Vset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact not_mem_Vatt_of_mem_H hdisj hh0
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · intro hm
        obtain ⟨j, hj, hj_eq⟩ := mem_Vatt.mp hm
        have hju : j = uIdx := hcyc hj_eq
        subst hju
        obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp huB
        exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi) (hEq ▸ hj)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
        intro hm
        obtain ⟨j, hj, hj_eq⟩ := mem_Vatt.mp hm
        have hjs : j = s := hcyc hj_eq
        subst hjs
        obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
        exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hi) (hEq ▸ hj)
  have hh0_not_img : h0 ∉ (B ∩ C).image cyc := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    exact hdisj h0 hh0 s hs.symm
  have hu_not_img : cyc uIdx ∉ (B ∩ C).image cyc := by
    intro hm
    obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hm
    have := hcyc hEq
    subst this
    exact hu_notC (Finset.mem_inter.mp hs).2
  have hh0_ne_u : h0 ≠ cyc uIdx := hdisj h0 hh0 uIdx
  have hScard : S.card = (AttSet G cyc H).card + 1 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert]
          rintro (he | hm)
          · exact hh0_ne_u he
          · exact hh0_not_img hm),
        Finset.card_insert_of_notMem hu_not_img,
        Finset.card_image_of_injective _ hcyc, hIcard]
    omega
  let f : {x : V // x ∈ S} → (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
    fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, hS_notV x hx⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
      (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
    rw [SimpleGraph.ConnectedComponent.eq] at hxy
    obtain ⟨w⟩ := hxy
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · have hyH := walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega) hAtt hshort w hh0
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · rfl
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact absurd hyH (fun h => hdisj (cyc uIdx) h uIdx rfl)
        · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hy2
          exact absurd (heq ▸ hyH) (fun h => hdisj (cyc s) h s rfl)
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact absurd (walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega)
            hAtt hshort w.reverse hh0) (fun h => hdisj (cyc uIdx) h uIdx rfl)
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · rfl
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
            have hsu := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
              (by omega) hAtt hshort hs w.reverse rfl rfl
            exact absurd (hsu ▸ (Finset.mem_inter.mp hs).2) hu_notC
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact absurd (walk_from_H_stays_in_H hmax hconn hdisj hHno (by omega)
            hAtt hshort w.reverse hh0) (fun h => hdisj (cyc s) h s rfl)
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · have hsu := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
              (by omega) hAtt hshort hs w rfl rfl
            exact absurd (hsu ▸ (Finset.mem_inter.mp hs).2) hu_notC
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy2
            exact congrArg cyc (no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
              (by omega) hAtt hshort hs w rfl rfl)
  have hcard_cc : (AttSet G cyc H).card + 1 ≤
      Nat.card (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent := by
    have h1 := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at h1
    omega
  have hVne : Vset.Nonempty := by
    obtain ⟨a, ha⟩ := hAtt
    exact ⟨cyc a, mem_Vatt.mpr ⟨a, mem_AttSet.mp ha, rfl⟩⟩
  have hle := hnt Vset hVne
  omega

end ProofGen.Conjecture199.BJCompLemma13Multi
