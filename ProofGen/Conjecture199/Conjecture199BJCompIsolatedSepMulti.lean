import ProofGen.Conjecture199.Conjecture199BJCompLemma8Closed

/-!
# WOWII Conjecture 199 — Multi-Component Isolated Clique Segment Closure (Module #163)

Eliminates the `hsingle` (single off-cycle component) hypothesis from Module #100
(`BJCompIsolatedSep.isolatedClique_sep_false_of_single_comp`) using Module #150
(`inInner_cycle_boundary`) and Module #151 (`offJoinedFinset`):

Given ANY `IsIsolatedCliqueSegment G cyc H a0 b0` with chord `B0 : u_{a0} → w_{b0}`,
arcs `B1 : u_{a0} → y0` and `B2 : w_{b0} → z0` on a later segment `(i, jn)`
(`i ≠ a0`, `jn ≠ b0`), and a third attachment `k` distinct from `i, jn` with
no edge/arc from `inInner a0 b0` to `cyc k`:

- **NO `hsingle` assumption!** Arbitrary off-cycle components of `G - (C ∪ H)`
  are absorbed into `A = inInnerFinset a0 b0 ∪ offJoinedFinset G cyc H a0 b0`.
- `S = (Vatt \ {cyc i, cyc jn, cyc k}) ∪ {cyc (cSucc a0), cyc (cPred b0)}`
  has cardinality `< r = κ(G)`, and `A` is closed under `S` and misses `h0 ∈ H`.
- Concludes **`False`** unconditionally via Module #63 (`false_of_closed_finset_of_sep_lt`).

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

namespace ProofGen.Conjecture199.BJCompIsolatedSepMulti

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

/-- **Multi-component isolated-segment separator closure (Module #163):**
Generalizes Module #100 (`isolatedClique_sep_false_of_single_comp`) to arbitrary
off-cycle components of `G - (C ∪ H)` (zero `hsingle` assumption!). -/
theorem isolated_sep_false_multi {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn k y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hk : AttIdx G cyc H k)
    (hia : i ≠ a) (hjb : jn ≠ b)
    (hki : k ≠ i) (hkjn : k ≠ jn)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfdist4 : 4 ≤ fdist a b)
    (hno_att_k_adj : ∀ s : Fin L, InInner a b s → ¬ G.Adj (cyc s) (cyc k))
    (hno_att_k_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc k), False) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := ⟨a, mem_AttSet.mpr hnext.att_a⟩
  set A : Finset V := inInnerFinset cyc a b ∪ offJoinedFinset G cyc H a b with hAdef
  set S : Finset V := insert (cyc (cSucc a)) (insert (cyc (cPred b))
    ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc k))) with hSdef
  have hB0arc : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)) := Arc.of_adj hB0
  have hVcard : (Vatt G cyc H).card = r := by
    rw [card_Vatt_eq_AttSet hcyc, hr]
  have hmem_i : cyc i ∈ Vatt G cyc H := mem_Vatt.mpr ⟨i, hnexti.att_a, rfl⟩
  have hmem_jn : cyc jn ∈ Vatt G cyc H := mem_Vatt.mpr ⟨jn, hnexti.att_b, rfl⟩
  have hmem_k : cyc k ∈ Vatt G cyc H := mem_Vatt.mpr ⟨k, hk, rfl⟩
  have hne_ij : cyc jn ≠ cyc i := fun h => hnexti.ne (hcyc h).symm
  have hne_ik : cyc k ≠ cyc i := fun h => hki (hcyc h)
  have hne_jk : cyc k ≠ cyc jn := fun h => hkjn (hcyc h)
  have hcardS : S.card < r := by
    rw [hSdef]
    have h2 : cyc jn ∈ (Vatt G cyc H).erase (cyc i) :=
      Finset.mem_erase.mpr ⟨hne_ij, hmem_jn⟩
    have h3 : cyc k ∈ ((Vatt G cyc H).erase (cyc i)).erase (cyc jn) :=
      Finset.mem_erase.mpr ⟨hne_jk, Finset.mem_erase.mpr ⟨hne_ik, hmem_k⟩⟩
    have e1 := Finset.card_erase_of_mem hmem_i
    have e2 := Finset.card_erase_of_mem h2
    have e3 := Finset.card_erase_of_mem h3
    rw [hVcard] at e1
    have hle1 := Finset.card_insert_le (cyc (cPred b))
      ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc k))
    have hle2 := Finset.card_insert_le (cyc (cSucc a))
      (insert (cyc (cPred b))
        ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc k)))
    have hr3 : 3 ≤ r := by
      have hsub : ({cyc k, cyc i, cyc jn} : Finset V) ⊆ Vatt G cyc H := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hmem_k
        · exact hmem_i
        · exact hmem_jn
      have hcard3 := Finset.card_le_card hsub
      have htriple : ({cyc k, cyc i, cyc jn} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact fun h => hne_ij h.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          exact ⟨hne_ik, hne_jk⟩
      omega
    omega
  have hAne : A.Nonempty := by
    obtain ⟨z, hz⟩ := inInnerFinset_nonempty hmax.1.1 cyc hfdist4
    exact ⟨z, Finset.mem_union_left _ hz⟩
  have hAdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro z hzA hzS
    rcases Finset.mem_union.mp hzA with hzIn | hzOff
    · exact Finset.disjoint_left.mp (inInnerFinset_disjoint_sep hmax hnext) hzIn hzS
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
                obtain ⟨q, hqIn, hq_eq⟩ := mem_inInnerFinset.mp h
                have hqt : q = t := hcyc hq_eq
                exact hqt ▸ hqIn))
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
              by_cases htk : t = k
              · rw [htk] at hadj
                exact (hno_att_k_adj s hsIn hadj).elim
              · have hmemS : cyc t ∈ S := by
                  rw [hSdef]
                  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                  refine Finset.mem_erase.mpr ⟨fun h => htk (hcyc h),
                    Finset.mem_erase.mpr ⟨fun h => htjn (hcyc h),
                    Finset.mem_erase.mpr ⟨fun h => hti (hcyc h),
                      mem_Vatt.mpr ⟨t, ht_att, rfl⟩⟩⟩⟩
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
              · by_cases htk : t = k
                · rw [htk] at Barc
                  exact (hno_att_k_arc s hsIn Barc).elim
                · have hmemS : cyc t ∈ S := by
                    rw [hSdef]
                    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                    refine Finset.mem_erase.mpr ⟨fun h => htk (hcyc h),
                      Finset.mem_erase.mpr ⟨fun h => htjn (hcyc h),
                      Finset.mem_erase.mpr ⟨fun h => hti (hcyc h),
                        mem_Vatt.mpr ⟨t, ht_att, rfl⟩⟩⟩⟩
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
  exact false_of_closed_finset_of_sep_lt hG hκ hcardS hAne hAdisj
    ⟨h0, hh_notS, hh_notA⟩ hclosed

end ProofGen.Conjecture199.BJCompIsolatedSepMulti
