import ProofGen.Conjecture199.Conjecture199BJCompOffJoined
import ProofGen.Conjecture199.Conjecture199BJCompLemma9VPred
import ProofGen.Conjecture199.Conjecture199BJCompIsolatedSep

/-!
# WOWII Conjecture 199 — Lemma 8B closedness assembly (Module #152)

Discharge of separator closedness for `A = inInnerFinset a b ∪ offJoinedFinset`
in the Lemma 8 Case B configuration: segment `(a, b)` with chord `B0`
(edge form), arcs `B1 : u_a → y0`, `B2 : w_b → z0` (edge forms) on a later
segment `(i, jn)`, and separator

  `S = (Vatt \ {cyc i, cyc jn, cyc a}) ∪ {u_a, w_b}`   (`|S| = r - 1 < r`).

Cycle neighbours: `inInner_cycle_boundary` (Module #150) plus att-pair
exclusions (Module #97 for edges from the interior, `lemma7_succ`/
`lemma7_pred` for arcs from joined vertices).  Off-cycle neighbours:
Module #151.  Neighbours in `H`: segment-interior vertices by
`no_edge_leftOpenSeg_to_H`, joined vertices by the component property
`hHno`.  The exclusion of arcs/edges from the interior to the segment's own
attachment `a` (an (1)-type exclusion) is an explicit hypothesis.

Conclusion: `False` via the closed-set criterion (Module #63), missed
witness from `H.Nonempty`.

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

namespace ProofGen.Conjecture199.BJCompLemma8Closed

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma7Succ
open ProofGen.Conjecture199.BJCompLemma7Pred
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompLemma9VPred
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompSegBoundary
open ProofGen.Conjecture199.BJCompOffJoined
open ProofGen.Conjecture199.BJCompIsolatedSep
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 8B closedness assembly:** the separated side attached to segment
`(a, b)` cannot exist in the configuration above. -/
theorem lemma8B_closed_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a) (hjb : jn ≠ b)
    (hja : jn ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hno_att_a_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc a))
    (hno_att_a_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a), False) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := ⟨a, mem_AttSet.mpr hnext.att_a⟩
  set A : Finset V := inInnerFinset cyc a b ∪ offJoinedFinset G cyc H a b with hAdef
  set S : Finset V := insert (cyc (cSucc a)) (insert (cyc (cPred b))
    ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc a))) with hSdef
  have hB0arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)) := Arc.of_adj hB0
  have hVcard : (Vatt G cyc H).card = r := by
    rw [card_Vatt_eq_AttSet hcyc, hr]
  have hmem_i : cyc i ∈ Vatt G cyc H := mem_Vatt.mpr ⟨i, hnexti.att_a, rfl⟩
  have hmem_jn : cyc jn ∈ Vatt G cyc H := mem_Vatt.mpr ⟨jn, hnexti.att_b, rfl⟩
  have hmem_a : cyc a ∈ Vatt G cyc H := mem_Vatt.mpr ⟨a, hnext.att_a, rfl⟩
  have hne_ij : cyc jn ≠ cyc i := fun h => hnexti.ne (hcyc h).symm
  have hne_ia : cyc a ≠ cyc i := fun h => (Ne.symm hia) (hcyc h)
  have hne_ja : cyc a ≠ cyc jn := fun h => hja (hcyc h).symm
  have hcardS : S.card < r := by
    rw [hSdef]
    have h2 : cyc jn ∈ (Vatt G cyc H).erase (cyc i) :=
      Finset.mem_erase.mpr ⟨hne_ij, hmem_jn⟩
    have h3 : cyc a ∈ ((Vatt G cyc H).erase (cyc i)).erase (cyc jn) :=
      Finset.mem_erase.mpr ⟨hne_ja, Finset.mem_erase.mpr ⟨hne_ia, hmem_a⟩⟩
    have e1 := Finset.card_erase_of_mem hmem_i
    have e2 := Finset.card_erase_of_mem h2
    have e3 := Finset.card_erase_of_mem h3
    rw [hVcard] at e1
    have hle1 := Finset.card_insert_le (cyc (cPred b))
      ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc a))
    have hle2 := Finset.card_insert_le (cyc (cSucc a))
      (insert (cyc (cPred b))
        ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc a)))
    have hr3 : 3 ≤ r := by
      have hsub : ({cyc a, cyc i, cyc jn} : Finset V) ⊆ Vatt G cyc H := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hmem_a
        · exact hmem_i
        · exact hmem_jn
      have hcard3 := Finset.card_le_card hsub
      have htriple : ({cyc a, cyc i, cyc jn} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact fun h => hne_ij h.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          push Not
          exact ⟨fun h => hne_ia h, fun h => hne_ja h⟩
      omega
    omega
  have hAne : A.Nonempty := by
    obtain ⟨z, hz⟩ := inInnerFinset_nonempty hmax.1.1 cyc hfdist4
    exact ⟨z, Finset.mem_union_left _ hz⟩
  have hAdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro z hzA hzS
    rcases Finset.mem_union.mp hzA with hzIn | hzOff
    · obtain ⟨t, htIn, rfl⟩ := mem_inInnerFinset.mp hzIn
      have hpos_sa : pos a (cSucc a) = 1 := pos_cSucc_self hmax.1.1 a
      rcases Finset.mem_insert.mp hzS with hEq | hzS1
      · have hp := congrArg (pos a) (hcyc hEq)
        rw [hpos_sa] at hp
        have h1 : pos a t = fdist a t := rfl
        have ht2le := htIn.2.1
        omega
      · rcases Finset.mem_insert.mp hzS1 with hEq | hzS2
        · have hpb : fdist a (cPred b) = fdist a b - 1 := by
            have h := pos_cPred_of_ne (base := a) (a := b) hnext.ne
            have h1 : pos a b = fdist a b := rfl
            have h2 : pos a (cPred b) = fdist a (cPred b) := rfl
            omega
          have hp := congrArg (pos a) (hcyc hEq)
          have h1 : pos a t = fdist a t := rfl
          have h2 : pos a (cPred b) = fdist a (cPred b) := rfl
          have ht2le2 := htIn.2.2
          rw [h2, hpb] at hp
          omega
        · have hzVatt : cyc t ∈ Vatt G cyc H :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase hzS2))
          obtain ⟨u, hu_att, hu_eq⟩ := mem_Vatt.mp hzVatt
          have hut : u = t := hcyc hu_eq
          subst hut
          exact hnext.not_att_of_onOpen htIn.onOpen hu_att
    · have hzC : ¬ Cmem cyc z := not_Cmem_of_mem_offJoined hzOff
      rcases Finset.mem_insert.mp hzS with hEq | hzS1
      · exact hzC (hEq ▸ ⟨cSucc a, rfl⟩)
      · rcases Finset.mem_insert.mp hzS1 with hEq | hzS2
        · exact hzC (hEq ▸ ⟨cPred b, rfl⟩)
        · have hzVatt : z ∈ Vatt G cyc H :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase hzS2))
          obtain ⟨u, _, hu_eq⟩ := mem_Vatt.mp hzVatt
          exact hzC ⟨u, hu_eq⟩
  obtain ⟨h0, hh0⟩ := hHne
  have hh_notS : h0 ∉ S := by
    intro hm
    rcases Finset.mem_insert.mp hm with hEq | hm1
    · exact hdisj h0 hh0 (cSucc a) hEq
    · rcases Finset.mem_insert.mp hm1 with hEq | hm2
      · exact hdisj h0 hh0 (cPred b) hEq
      · exact not_mem_Vatt_of_mem_H hdisj hh0
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hm2)))
  have hh_notA : h0 ∉ A := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact Finset.disjoint_left.mp (inInnerFinset_disjoint_H hdisj a b) hm1 hh0
    · exact not_mem_H_of_mem_offJoined hm2 hh0
  have hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∉ S → y ∈ A := by
    intro x hxA y hadj hyS
    rcases Finset.mem_union.mp hxA with hxIn | hxOff
    · obtain ⟨s, hsIn, rfl⟩ := mem_inInnerFinset.mp hxIn
      by_cases hyH : y ∈ H
      · exact (no_edge_leftOpenSeg_to_H hnext (inLeftOpenSeg_of_inInner hsIn)
          hyH hadj).elim
      by_cases hyC : Cmem cyc y
      · obtain ⟨t, ht_eq⟩ := hyC
        rw [← ht_eq] at hadj hyS ⊢
        by_cases htIn : InInner a b t
        · exact Finset.mem_union_left _ (mem_inInnerFinset.mpr ⟨t, htIn, rfl⟩)
        · have hbd := inInner_cycle_boundary hmax hconn hdisj hcard_ne_one hAtt
            hnext halpha hB0arc hsIn hadj (fun h =>
              htIn (by
                obtain ⟨k, hkIn, hk_eq⟩ := mem_inInnerFinset.mp h
                have hkt : k = t := hcyc hk_eq
                exact hkt ▸ hkIn))
          rcases Finset.mem_insert.mp hbd with hEq | hbd1
          · exact absurd (hEq.symm ▸ Finset.mem_insert_self _ _) hyS
          · rcases Finset.mem_insert.mp hbd1 with hEq | hbd2
            · exact absurd (hEq.symm ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_self _ _)) hyS
            · obtain ⟨u, hu_att, hu_eq⟩ := mem_Vatt.mp hbd2
              have hut : u = t := hcyc hu_eq
              have ht_att : AttIdx G cyc H t := hut ▸ hu_att
              by_cases hti : t = i
              · rw [hti] at hadj
                exact ((no_edge_inInner_to_att_pair hmax hconn hdisj hnext
                  hnexti hia hjb halpha hB0 hB1 hB2 hy0 hz0 hsIn).1 hadj).elim
              by_cases htjn : t = jn
              · rw [htjn] at hadj
                exact ((no_edge_inInner_to_att_pair hmax hconn hdisj hnext
                  hnexti hia hjb halpha hB0 hB1 hB2 hy0 hz0 hsIn).2.1 hadj).elim
              by_cases hta : t = a
              · rw [hta] at hadj
                exact (hno_att_a_adj s hsIn hadj).elim
              · have hmemS : cyc t ∈ S := by
                  rw [hSdef]
                  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                    Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩
                  · exact fun h => hta (hcyc h)
                  · exact fun h => htjn (hcyc h)
                  · exact fun h => hti (hcyc h)
                  · exact mem_Vatt.mpr ⟨t, ht_att, rfl⟩
                exact absurd hmemS hyS
      · exact Finset.mem_union_right _ (mem_offJoinedFinset.mpr ⟨hyC, s, hsIn,
          Walk.cons hadj Walk.nil, (Arc.of_adj (cyc := cyc) (H := H)
            hadj).isPath, fun w hw hwne => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact absurd rfl hwne
            · exact ⟨hyC, hyH⟩⟩)
    · by_cases hyH : y ∈ H
      · obtain ⟨t, ht_eq⟩ := hHno y hyH x (not_mem_H_of_mem_offJoined hxOff)
          hadj.symm
        exact (not_Cmem_of_mem_offJoined hxOff ⟨t, ht_eq⟩).elim
      by_cases hyC : Cmem cyc y
      · obtain ⟨t, ht_eq⟩ := hyC
        rw [← ht_eq] at hadj
        obtain ⟨s, hsIn, ⟨Barc⟩⟩ := arc_of_offJoined_adj_cycle hxOff hadj
        have hgoal : cyc t ∈ A := by
          rcases cycle_vertex_classify hmax hcard_ne_one hAtt t with
            ht_att | ⟨c, c', hnextc, rfl⟩ | ⟨c, c', hnextc, rfl⟩ |
            ⟨c, c', hnextc, hkin⟩
          · by_cases hti : t = i
            · rw [hti] at Barc
              exact (lemma7_pred hmax hconn hdisj hnext hnexti hjb halpha
                (Arc.of_adj (cyc := cyc) (H := H) hB0).symm
                (Arc.of_adj (cyc := cyc) (H := H) hB2) hz0 Barc
                (inRightOpenSeg_of_inInner hsIn) rfl).elim
            · by_cases htjn : t = jn
              · rw [htjn] at Barc
                exact (lemma7_succ hmax hconn hdisj hnext hnexti hia halpha
                  hB0arc (Arc.of_adj (cyc := cyc) (H := H) hB1) hy0 Barc
                  (inLeftOpenSeg_of_inInner hsIn) rfl).elim
              · by_cases hta : t = a
                · rw [hta] at Barc
                  exact (hno_att_a_arc s hsIn Barc).elim
                · have hmemS : cyc t ∈ S := by
                    rw [hSdef]
                    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                      Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩
                    · exact fun h => hta (hcyc h)
                    · exact fun h => htjn (hcyc h)
                    · exact fun h => hti (hcyc h)
                    · exact mem_Vatt.mpr ⟨t, ht_att, rfl⟩
                  exact absurd hmemS (by
                    rw [ht_eq]
                    exact hyS)
          · by_cases hca : c = a
            · have hmemS : cyc (cSucc c) ∈ S := by
                rw [hca]
                exact Finset.mem_insert_self _ _
              exact absurd hmemS (by
                rw [ht_eq]
                exact hyS)
            · have hne : cyc (cSucc c) ≠ cyc (cSucc a) :=
                fun h => hca (cSucc_injective (hcyc h))
              exact (no_arc_inner_to_USucc_other hmax hconn hdisj hnext halpha
                hB0arc hsIn (mem_USucc.mpr ⟨c, hnextc.att_a, rfl⟩) hne
                Barc).elim
          · by_cases hcb : c' = b
            · have hmemS : cyc (cPred c') ∈ S := by
                rw [hcb]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              exact absurd hmemS (by
                rw [ht_eq]
                exact hyS)
            · have hne : cyc (cPred c') ≠ cyc (cPred b) :=
                fun h => hcb (ProofGen.Conjecture199.BJCompLemma4.cPred_injective'
                  (hcyc h))
              exact (no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha
                hB0arc hsIn (mem_WPred.mpr ⟨c', hnextc.att_b, rfl⟩) hne
                Barc).elim
          · by_cases hca : c = a
            · subst hca
              have hb_eq : c' = b := by
                have h1 : fdist c c' ≤ fdist c b :=
                  hnextc.min hnext.att_b hnext.ne.symm
                have h2 : fdist c b ≤ fdist c c' :=
                  hnext.min hnextc.att_b hnextc.ne.symm
                exact pos_injective c (show fdist c c' = fdist c b by omega)
              subst hb_eq
              exact Finset.mem_union_left _
                (mem_inInnerFinset.mpr ⟨t, hkin, rfl⟩)
            · exact (no_arc_inner_to_other_inner hmax hconn hdisj hnext hnextc
                hca halpha hB0arc hsIn hkin Barc).elim
        rw [← ht_eq]
        exact hgoal
      · exact Finset.mem_union_right _
          (offJoined_closed_edge_offcycle hxOff hadj hyC hyH)
  exact false_of_closed_finset_of_sep_lt hG hκ hcardS hAne hAdisj
    ⟨h0, hh_notS, hh_notA⟩ hclosed

end ProofGen.Conjecture199.BJCompLemma8Closed
