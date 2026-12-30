import ProofGen.Conjecture199.Conjecture199BJCompLemma8Closed
import ProofGen.Conjecture199.Conjecture199BJCompLemma9CaseB2

/-!
# WOWII Conjecture 199 — Lemma 9 Case (II) Closedness Assembly (Module #153)

Discharges closedness and witness hypotheses of Module #148
(`lemma9_caseB2_separator_false`) for `A = inInnerFinset a b ∪ offJoinedFinset`
under the four-erasure separator

  `S = (Vatt \ {cyc a, cyc a2, cyc i, cyc jn}) ∪ {u_a, w_b}`   (`|S| ≤ r - 2 < r`),

mirroring Module #152 (`lemma8B_closed_false`) verbatim using Module #150
(`inInner_cycle_boundary`), Module #151 (`offJoinedFinset`), Module #97
(`no_edge_inInner_to_att_pair`), and `lemma7_succ`/`lemma7_pred`.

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

namespace ProofGen.Conjecture199.BJCompLemma9CaseB2Closed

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
open ProofGen.Conjecture199.BJCompLemma9CaseB2
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompSegBoundary
open ProofGen.Conjecture199.BJCompOffJoined
open ProofGen.Conjecture199.BJCompIsolatedSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 9 Case (II) closedness assembly (Module #153):**
With four pairwise distinct attachments `a, a2, i, jn`, the separated side
`A = inInnerFinset a b ∪ offJoinedFinset` cannot exist under the four-erasure
separator `(Vatt \ {cyc a, cyc a2, cyc i, cyc jn}) ∪ {u_a, w_b}`. -/
theorem lemma9B2_closed_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b a2 i jn y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (ha2 : AttIdx G cyc H a2)
    (hnexti : IsNextAtt G cyc H i jn)
    (h2a : a2 ≠ a) (hia : i ≠ a) (hi2 : i ≠ a2)
    (hjna : jn ≠ a) (hjni : jn ≠ i) (hjn2 : jn ≠ a2)
    (hjb : jn ≠ b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hno_att_a_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc a))
    (hno_att_a_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a), False)
    (hno_att_a2_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc a2))
    (hno_att_a2_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a2), False) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := ⟨a, mem_AttSet.mpr hnext.att_a⟩
  set A : Finset V := inInnerFinset cyc a b ∪ offJoinedFinset G cyc H a b with hAdef
  set S : Finset V := insert (cyc (cSucc a)) (insert (cyc (cPred b))
    ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn)))
    with hSdef
  have hB0arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)) := Arc.of_adj hB0
  have hAne : A.Nonempty := by
    obtain ⟨z, hz⟩ := inInnerFinset_nonempty hmax.1.1 cyc hfdist4
    exact ⟨z, Finset.mem_union_left _ hz⟩
  have hA_disj_H : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro z hzA hzH
    rcases Finset.mem_union.mp hzA with hzIn | hzOff
    · exact Finset.disjoint_left.mp (inInnerFinset_disjoint_H hdisj a b) hzIn hzH
    · exact not_mem_H_of_mem_offJoined hzOff hzH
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
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS2)))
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
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS2)))
          obtain ⟨u, _, hu_eq⟩ := mem_Vatt.mp hzVatt
          exact hzC ⟨u, hu_eq⟩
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
              by_cases hta2 : t = a2
              · rw [hta2] at hadj
                exact (hno_att_a2_adj s hsIn hadj).elim
              · have hmemS : cyc t ∈ S := by
                  rw [hSdef]
                  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                  refine Finset.mem_erase.mpr ⟨fun h => htjn (hcyc h),
                    Finset.mem_erase.mpr ⟨fun h => hti (hcyc h),
                    Finset.mem_erase.mpr ⟨fun h => hta2 (hcyc h),
                    Finset.mem_erase.mpr ⟨fun h => hta (hcyc h),
                      mem_Vatt.mpr ⟨t, ht_att, rfl⟩⟩⟩⟩⟩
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
                · by_cases hta2 : t = a2
                  · rw [hta2] at Barc
                    exact (hno_att_a2_arc s hsIn Barc).elim
                  · have hmemS : cyc t ∈ S := by
                      rw [hSdef]
                      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                      refine Finset.mem_erase.mpr ⟨fun h => htjn (hcyc h),
                        Finset.mem_erase.mpr ⟨fun h => hti (hcyc h),
                        Finset.mem_erase.mpr ⟨fun h => hta2 (hcyc h),
                        Finset.mem_erase.mpr ⟨fun h => hta (hcyc h),
                          mem_Vatt.mpr ⟨t, ht_att, rfl⟩⟩⟩⟩⟩
                    exact absurd hmemS (by rw [ht_eq]; exact hyS)
          · by_cases hca : c = a
            · have hmemS : cyc (cSucc c) ∈ S := by
                rw [hca]; exact Finset.mem_insert_self _ _
              exact absurd hmemS (by rw [ht_eq]; exact hyS)
            · have hne : cyc (cSucc c) ≠ cyc (cSucc a) :=
                fun h => hca (cSucc_injective (hcyc h))
              exact (no_arc_inner_to_USucc_other hmax hconn hdisj hnext halpha
                hB0arc hsIn (mem_USucc.mpr ⟨c, hnextc.att_a, rfl⟩) hne
                Barc).elim
          · by_cases hcb : c' = b
            · have hmemS : cyc (cPred c') ∈ S := by
                rw [hcb]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              exact absurd hmemS (by rw [ht_eq]; exact hyS)
            · have hne : cyc (cPred c') ≠ cyc (cPred b) :=
                fun h => hcb (cPred_injective' (hcyc h))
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
  exact lemma9_caseB2_separator_false hmax hG hκ hr hHne hdisj
    hnext.att_a ha2 hnexti.att_a hnexti.att_b
    h2a hia hi2 hjna hjni hjn2
    hAne hA_disj_H hAdisj hclosed

end ProofGen.Conjecture199.BJCompLemma9CaseB2Closed
