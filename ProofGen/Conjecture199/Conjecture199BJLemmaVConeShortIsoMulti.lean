import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoOffWLast
import ProofGen.Conjecture199.Conjecture199BJCompAttach

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL Short-Segment `L` (`fdist ≤ 3`): Universal `u0` & `w_last` Isolation (Module #203)

Generalizes Modules #126, #128, #129, #201, and #202 to the **ENTIRE short-segment
regime** (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`, **ALL `r ≥ 3`**, **ALL `L ∈ [2r+2, 3r]`**,
arbitrary off-cycle components of `G - (C ∪ H)`, **ZERO `hsingle` assumption**)!

Whenever segment 0 has length 2 (`fdist i0 a1 = 3`):
1. **`cone_short_seg0_u0_no_off_nbr`**: `cyc (cSucc i0)` has **NO off-cycle neighbor** `y ∉ C ∪ H`!
2. **`cone_short_seg0_u0_nbrs_multi`**: EVERY neighbor of `cyc (cSucc i0)` lies in
   `insert (cyc (cSucc (cSucc i0))) (Vatt G cyc H)`!

Whenever the last segment has length 2 (`fdist a_last i0 = 3`):
3. **`cone_short_segLast_wlast_no_off_nbr`**: `cyc (cPred i0)` has **NO off-cycle neighbor** `y ∉ C ∪ H`!
4. **`cone_short_segLast_wlast_nbrs_multi`**: EVERY neighbor of `cyc (cPred i0)` lies in
   `insert (cyc (cPred (cPred i0))) (Vatt G cyc H)`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompAttach
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private def arc_len2_of_off {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : Fin L}
    (huv : u ≠ v) (hcyc : Function.Injective cyc)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (huy : G.Adj (cyc u) y) (hyv : G.Adj y (cyc v)) :
    Arc G cyc H (cyc u) (cyc v) :=
  { p := Walk.cons huy (Walk.cons hyv Walk.nil)
    isPath := by
      rw [Walk.isPath_def]
      change ([cyc u, y, cyc v] : List V).Nodup
      simp [show cyc u ≠ y from fun h => hyC ⟨u, h⟩,
            show y ≠ cyc v from fun h => hyC ⟨v, h.symm⟩,
            hcyc.ne huv]
    interior := fun z hz hzu hzv => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact ⟨hyC, hyH⟩
      · exact absurd rfl hzv }

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL short-segment `L` (`fdist ≤ 3`):**
Whenever `i0` starts a length-2 segment (`fdist i0 a1 = 3`, `u0 ∈ B \ C`),
`cyc (cSucc i0)` has **NO off-cycle neighbor** `y ∉ C ∪ H` (Module #203)! -/
theorem cone_short_seg0_u0_no_off_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    {i0 a1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hseg0 : fdist i0 a1 = 3)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc (cSucc i0)) y := by
  classical
  intro hadj
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hp_a1 : pos i0 a1 = 3 := hseg0
  have hp_u0 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hL i0
  have hcu0_ne_i0 : cSucc (cSucc i0) ≠ i0 := fun he => by
    have : cSucc i0 = cPred i0 := by rw [← cPred_cSucc (cSucc i0), he]
    have := congrArg (pos i0) this
    have := BJCompLemma5.pos_cPred_self hL i0
    have := hmax.1.1; omega
  have hp_w0 : pos i0 (cSucc (cSucc i0)) = 2 := by
    rw [pos_cSucc_of_ne (base := i0) hcu0_ne_i0, hp_u0]
  have hu0_not_C : cSucc i0 ∉ (AttSet G cyc H).image (@cPred L) := by
    intro hm
    obtain ⟨j, hjA, hEq⟩ := Finset.mem_image.mp hm
    have hj_ne_i0 : j ≠ i0 := fun he => by
      subst j; have := congrArg (pos i0) hEq
      rw [BJCompLemma5.pos_cPred_self hL i0, hp_u0] at this; omega
    have hj_pos : 1 ≤ pos i0 j := by
      by_contra h0; exact hj_ne_i0 (pos_injective i0 (by rw [pos_self]; omega))
    have hpred_j : pos i0 (cPred j) = pos i0 j - 1 := pos_cPred_of_ne (base := i0) hj_ne_i0.symm
    have hp_j2 : pos i0 j = 2 := by have := congrArg (pos i0) hEq; omega
    have hle := hi0_next.min (mem_AttSet.mp hjA) hj_ne_i0
    change fdist i0 a1 ≤ fdist i0 j at hle
    change fdist i0 j = 2 at hp_j2
    omega
  obtain ⟨w, ⟨hwW, hyw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hyC hyH
  obtain ⟨b, hb_att, rfl⟩ := mem_WPred.mp hwW
  obtain ⟨a, hnext_ab⟩ := exists_prev_isNextAtt (mem_AttSet.mpr hb_att) (by omega)
  have hfd_ab : fdist a b ≤ 3 := hshort a b hnext_ab
  have hge_ab : 2 ≤ fdist a b := hnext_ab.fdist_ge_two hmax hconn hdisj
  by_cases ha_i0 : a = i0
  · subst a
    have hba1 : b = a1 := by
      have h1 : fdist i0 b ≤ fdist i0 a1 := hnext_ab.min hi0_next.att_b hi0_next.ne.symm
      have h2 : fdist i0 a1 ≤ fdist i0 b := hi0_next.min hb_att hnext_ab.ne.symm
      exact pos_injective i0 (by change fdist i0 b = fdist i0 a1; omega)
    subst b
    have hpred_a1 : cPred a1 = cSucc (cSucc i0) := pos_injective i0 (by
      rw [pos_cPred_of_ne (base := i0) hi0_next.ne, hp_a1, hp_w0])
    exact false_of_insert_adj_cSucc hmax hyC hadj (by rwa [← hpred_a1])
  · by_cases hb_i0 : b = i0
    · subst b
      have hne_ui : cSucc i0 ≠ cPred i0 := fun he => by
        have := congrArg (pos i0) he
        rw [hp_u0, BJCompLemma5.pos_cPred_self hL i0] at this; omega
      have hp_a : pos i0 a = L - fdist a i0 := by
        have := fdist_add_fdist_eq (i := i0) (j := a) (Ne.symm ha_i0)
        change pos i0 a + fdist a i0 = L at this; omega
      by_cases hfd2 : fdist a i0 = 2
      · have heq : cSucc a = cPred i0 := pos_injective i0 (by
          have hne_sa : cSucc a ≠ i0 := fun he => by
            have : a = cPred i0 := by rw [← cPred_cSucc a, he]
            have := congrArg (pos i0) this
            rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
          rw [pos_cSucc_of_ne (base := i0) hne_sa, hp_a, BJCompLemma5.pos_cPred_self hL i0]; omega)
        have harc := arc_len2_of_off hne_ui hcyc hyC hyH hadj hyw
        exact (no_arc_between_succs_of_component hmax hconn hdisj (Ne.symm ha_i0)
          hi0_next.att_a hnext_ab.att_a).false (by rwa [← heq] at harc)
      · exfalso
        have hfd3 : fdist a i0 = 3 := by omega
        have hp_al : pos i0 a = L - 3 := by omega
        have hL6 : 6 ≤ L := by
          have hle := hi0_next.min hnext_ab.att_a ha_i0
          change fdist i0 a1 ≤ fdist i0 a at hle
          change fdist i0 a = L - 3 at hp_al; omega
        have hne_sa : cSucc a ≠ i0 := fun he => by
          have : a = cPred i0 := by rw [← cPred_cSucc a, he]
          have := congrArg (pos i0) this
          rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
        have hp_ul : pos i0 (cSucc a) = L - 2 := by
          rw [pos_cSucc_of_ne (base := i0) hne_sa]; omega
        have h_ul_wl : G.Adj (cyc (cSucc a)) (cyc (cPred i0)) := by
          have he : cSucc (cSucc a) = cPred i0 := pos_injective i0 (by
            have hne_s2 : cSucc (cSucc a) ≠ i0 := fun he => by
              have : cSucc a = cPred i0 := by rw [← cPred_cSucc (cSucc a), he]
              have := congrArg (pos i0) this
              rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
            rw [pos_cSucc_of_ne (base := i0) hne_s2, hp_ul, BJCompLemma5.pos_cPred_self hL i0]; omega)
          exact he ▸ hmax.1.2.2 (cSucc a)
        have h_i0_ul : G.Adj (cyc i0) (cyc (cSucc a)) := huniv (cSucc a) hne_sa
        obtain ⟨hp_ai, hmid_ai⟩ := exists_HPath hcyc hconn hdisj hnext_ab.att_a hi0_next.att_a ha_i0
        let s : G.Walk (cyc (cSucc i0)) (cyc a) := cycSegWalk hmax.1 (cSucc i0) a
        let P : G.Walk (cyc i0) (cyc a) :=
          Walk.cons h_i0_ul (Walk.cons h_ul_wl (Walk.cons hyw.symm (Walk.cons hadj.symm s)))
        have hs_len : s.length = L - 4 := by
          rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 (cSucc i0) a (by omega), hp_u0]; omega
        have hP_len : P.length = L := by
          dsimp only [P]; simp only [Walk.length_cons]; omega
        have hQ_len : 2 ≤ hp_ai.p.length := by
          obtain ⟨z, hz, hza, hzi, _⟩ := hmid_ai
          have hsub : ({cyc a, cyc i0, z} : Finset V) ⊆ hp_ai.p.support.toFinset := by
            intro w' hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
            rw [List.mem_toFinset]
            rcases hw' with rfl | rfl | rfl
            · exact Walk.start_mem_support _
            · exact Walk.end_mem_support _
            · exact hz
          have hcard3 : ({cyc a, cyc i0, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hcyc.ne ha_i0, hza.symm]),
                Finset.card_insert_of_notMem (by simp [hzi.symm]), Finset.card_singleton]
          have hle : 3 ≤ hp_ai.p.support.length :=
            calc 3 = ({cyc a, cyc i0, z} : Finset V).card := hcard3.symm
              _ ≤ hp_ai.p.support.toFinset.card := Finset.card_le_card hsub
              _ ≤ hp_ai.p.support.length := List.toFinset_card_le _
          have := hp_ai.p.length_support; omega
        have hpos_iter : ∀ (x : Fin L) (k : ℕ), pos i0 x + k < L → pos i0 (next^[k] x) = pos i0 x + k := by
          intro x k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hlt; rw [Function.iterate_succ_apply']
            have hprev := ih (by omega)
            have hne_i : next (next^[k] x) ≠ i0 := fun he => by
              have : next^[k] x = cPred i0 := by
                have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
              have := congrArg (pos i0) this
              have := BJCompLemma5.pos_cPred_self hL i0; omega
            rw [show next (next^[k] x) = cSucc (next^[k] x) from (cSucc_eq_next _).symm,
                pos_cSucc_of_ne (base := i0) hne_i, hprev]; omega
        have hs_sup : ∀ z ∈ s.support, ∃ k : Fin L, cyc k = z ∧ 1 ≤ pos i0 k ∧ pos i0 k ≤ L - 3 := by
          intro z hz; rw [cycSegWalk_support] at hz
          obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
          have hfd : fdist (cSucc i0) a = L - 4 := by
            rw [fdist_eq_sub_of_pos_le i0 (cSucc i0) a (by omega), hp_u0]; omega
          have hm_le : m ≤ L - 4 := by have := List.mem_range.mp hm_lt; omega
          have hpk := hpos_iter (cSucc i0) m (by omega)
          exact ⟨next^[m] (cSucc i0), rfl, by omega, by omega⟩
        have hP_path : P.IsPath := by
          rw [Walk.isPath_def]; dsimp only [P]
          simp only [Walk.support_cons]
          have hs_nd : s.support.Nodup := (cycSegWalk_isPath hmax.1 (cSucc i0) a).support_nodup
          have hnot_y : y ∉ s.support := fun hm => by
            obtain ⟨k, hk, _⟩ := hs_sup y hm; exact hyC ⟨k, hk⟩
          have hnot_wl : cyc (cPred i0) ∉ s.support := fun hm => by
            obtain ⟨k, hk, _, hle⟩ := hs_sup _ hm
            have hp : pos i0 k = pos i0 (cPred i0) := congrArg (pos i0) (hcyc hk)
            rw [BJCompLemma5.pos_cPred_self hL i0] at hp; omega
          have hnot_ul : cyc (cSucc a) ∉ s.support := fun hm => by
            obtain ⟨k, hk, _, hle⟩ := hs_sup _ hm
            have hp : pos i0 k = pos i0 (cSucc a) := congrArg (pos i0) (hcyc hk); omega
          have hnot_i0 : cyc i0 ∉ s.support := fun hm => by
            obtain ⟨k, hk, hge, _⟩ := hs_sup _ hm
            have hp : pos i0 k = pos i0 i0 := congrArg (pos i0) (hcyc hk)
            rw [pos_self] at hp; omega
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
            List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hs_nd⟩⟩⟩⟩
          · simp only [List.mem_cons, not_or]
            refine ⟨hcyc.ne hne_sa.symm, hcyc.ne (fun he => by
              have := congrArg (pos i0) he
              rw [pos_self, BJCompLemma5.pos_cPred_self hL i0] at this; omega),
              fun he => hyC ⟨i0, he⟩, hnot_i0⟩
          · simp only [List.mem_cons, not_or]
            refine ⟨hcyc.ne (fun he => by
              have := congrArg (pos i0) he
              rw [hp_ul, BJCompLemma5.pos_cPred_self hL i0] at this; omega),
              fun he => hyC ⟨cSucc a, he⟩, hnot_ul⟩
          · simp only [List.mem_cons, not_or]
            exact ⟨fun he => hyC ⟨cPred i0, he⟩, hnot_wl⟩
          · exact hnot_y
        have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
          intro z hz hzH
          dsimp only [P] at hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | rfl | rfl | rfl | hs
          · exact hdisj _ hzH i0 rfl
          · exact hdisj _ hzH (cSucc a) rfl
          · exact hdisj _ hzH (cPred i0) rfl
          · exact hyH hzH
          · obtain ⟨k, rfl, _⟩ := hs_sup z hs; exact hdisj _ hzH k rfl
        have hdisj_PQ : P.support.tail.Disjoint hp_ai.p.support.tail := by
          intro z hzP hzQ
          have hQm : z ∈ hp_ai.p.support := List.mem_of_mem_tail hzQ
          by_cases hza : z = cyc a
          · subst hza; exact start_not_mem_tail hp_ai.isPath hzQ
          · by_cases hzi : z = cyc i0
            · subst hzi; exact start_not_mem_tail hP_path hzP
            · exact hP_not_H z (List.mem_of_mem_tail hzP) (hp_ai.interior_H z hQm hza hzi)
        exact false_of_two_paths' hmax hP_path hp_ai.isPath hdisj_PQ
          (by omega) (by change 2 ≤ hp_ai.p.length at hQ_len; omega)
          (by change 2 ≤ hp_ai.p.length at hQ_len; omega)
    · -- `a ≠ i0` and `b ≠ i0`: length 1 gives `Arc u0 → u_a` (#200); length 2 gives `Arc u0 → w_b` (#198)!
      have hpos_a_gt1 : 1 < pos i0 a := by
        have hle := hi0_next.min hnext_ab.att_a ha_i0
        change fdist i0 a1 ≤ pos i0 a at hle; omega
      have hpos_ab_ord : pos i0 a < pos i0 b := by
        by_contra hge
        have hgt : pos i0 b < pos i0 a := by
          have hne_ab : pos i0 a ≠ pos i0 b := fun he => hnext_ab.ne (pos_injective i0 he)
          omega
        have hle : fdist a b ≤ fdist a i0 := hnext_ab.min hi0_next.att_a (Ne.symm ha_i0)
        have hsum := fdist_add_fdist_eq (i := i0) (j := a) (Ne.symm ha_i0)
        have hfd_w := fdist_eq_wrap_of_pos_gt i0 a b hgt
        change pos i0 a + fdist a i0 = L at hsum
        have : 1 ≤ pos i0 b := by
          by_contra h0; exact hb_i0 (pos_injective i0 (by rw [pos_self]; omega))
        omega
      by_cases hfd2 : fdist a b = 2
      · have heq : cSucc a = cPred b := pos_injective i0 (by
          have hne_sa : cSucc a ≠ i0 := fun he => by
            have : a = cPred i0 := by rw [← cPred_cSucc a, he]
            have := congrArg (pos i0) this
            have := BJCompLemma5.pos_cPred_self hL i0
            have := pos_lt i0 b; omega
          have hfd_eq := fdist_eq_sub_of_pos_le i0 a b (le_of_lt hpos_ab_ord)
          rw [pos_cSucc_of_ne (base := i0) hne_sa, pos_cPred_of_ne (base := i0) (Ne.symm hb_i0)]; omega)
        have hne_uu : cSucc i0 ≠ cSucc a := fun he => ha_i0 (cSucc_injective he).symm
        have harc := arc_len2_of_off hne_uu hcyc hyC hyH hadj (by rwa [← heq] at hyw)
        exact (no_arc_between_succs_of_component hmax hconn hdisj (Ne.symm ha_i0)
          hi0_next.att_a hnext_ab.att_a).false harc
      · have hfd3 : fdist a b = 3 := by omega
        have hne_uw : cSucc i0 ≠ cPred b := fun he =>
          hu0_not_C (he ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr hb_att))
        have harc := arc_len2_of_off hne_uw hcyc hyC hyH hadj hyw
        exact (cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv hnext_ab.att_a hb_att
          ha_i0 hb_i0 hfd3 hpos_ab_ord hpos_a_gt1).false harc

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL short-segment `L` (`fdist ≤ 3`):**
Whenever `i0` starts a length-2 segment (`fdist i0 a1 = 3`), every neighbor of
`cyc (cSucc i0)` lies in `insert (cyc (cSucc (cSucc i0))) (Vatt G cyc H)` (Module #203)! -/
theorem cone_short_seg0_u0_nbrs_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    {i0 a1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hseg0 : fdist i0 a1 = 3)
    {y : V} (hadj : G.Adj (cyc (cSucc i0)) y) :
    y = cyc (cSucc (cSucc i0)) ∨ y ∈ Vatt G cyc H := by
  classical
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hp_a1 : pos i0 a1 = 3 := hseg0
  have hp_u0 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hL i0
  have hcu0_ne_i0 : cSucc (cSucc i0) ≠ i0 := fun he => by
    have : cSucc i0 = cPred i0 := by rw [← cPred_cSucc (cSucc i0), he]
    have := congrArg (pos i0) this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  have hp_w0 : pos i0 (cSucc (cSucc i0)) = 2 := by
    rw [pos_cSucc_of_ne (base := i0) hcu0_ne_i0, hp_u0]
  by_cases hyH : y ∈ H
  · exact absurd (false_of_att_consec hmax hconn hdisj hi0_next.att_a ⟨y, hyH, hadj⟩) id
  · by_cases hyC : Cmem cyc y
    · obtain ⟨t, rfl⟩ := hyC
      rcases cycle_vertex_classify hmax (by omega) hAtt t with
        htA | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, rfl⟩ | ⟨c, c', hnext, hkin⟩
      · exact Or.inr (mem_Vatt.mpr ⟨t, htA, rfl⟩)
      · exfalso
        exact hU_indep (mem_USucc.mpr ⟨i0, hi0_next.att_a, rfl⟩)
          (mem_USucc.mpr ⟨c, hnext.att_a, rfl⟩) (G.ne_of_adj hadj) hadj
      · have hfd_cc' : fdist c c' ≤ 3 := hshort c c' hnext
        have hge_cc' : 2 ≤ fdist c c' := hnext.fdist_ge_two hmax hconn hdisj
        by_cases hc_i0 : c = i0
        · subst c
          have hc'a1 : c' = a1 := pos_injective i0 (by
            have h1 : fdist i0 c' ≤ fdist i0 a1 := hnext.min hi0_next.att_b hi0_next.ne.symm
            have h2 : fdist i0 a1 ≤ fdist i0 c' := hi0_next.min hnext.att_b hnext.ne.symm
            change fdist i0 c' = fdist i0 a1; omega)
          subst c'
          exact Or.inl (congrArg cyc (pos_injective i0 (by
            rw [pos_cPred_of_ne (base := i0) hi0_next.ne, hp_a1, hp_w0])))
        · by_cases hc'_i0 : c' = i0
          · subst c'
            exfalso
            have hp_c : pos i0 c = L - fdist c i0 := by
              have := fdist_add_fdist_eq (i := i0) (j := c) (Ne.symm hc_i0)
              change pos i0 c + fdist c i0 = L at this; omega
            by_cases hfd2 : fdist c i0 = 2
            · have heq : cSucc c = cPred i0 := pos_injective i0 (by
                have hne_sc : cSucc c ≠ i0 := fun he => by
                  have : c = cPred i0 := by rw [← cPred_cSucc c, he]
                  have := congrArg (pos i0) this
                  rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
                rw [pos_cSucc_of_ne (base := i0) hne_sc, hp_c, BJCompLemma5.pos_cPred_self hL i0]; omega)
              exact hU_indep (mem_USucc.mpr ⟨i0, hi0_next.att_a, rfl⟩)
                (mem_USucc.mpr ⟨c, hnext.att_a, congrArg cyc heq⟩) (G.ne_of_adj hadj) hadj
            · have hfd3 : fdist c i0 = 3 := by omega
              have hne_sc : cSucc c ≠ i0 := fun he => by
                have : c = cPred i0 := by rw [← cPred_cSucc c, he]
                have := congrArg (pos i0) this
                rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
              have hp_ul : pos i0 (cSucc c) = L - 2 := by
                rw [pos_cSucc_of_ne (base := i0) hne_sc]; omega
              have hle_a1c := hi0_next.min hnext.att_a hc_i0
              change fdist i0 a1 ≤ pos i0 c at hle_a1c
              have hL6 : 6 ≤ L := by omega
              have h_ul_wl : G.Adj (cyc (cSucc c)) (cyc (cPred i0)) := by
                have he : cSucc (cSucc c) = cPred i0 := pos_injective i0 (by
                  have hne_s2 : cSucc (cSucc c) ≠ i0 := fun he => by
                    have : cSucc c = cPred i0 := by rw [← cPred_cSucc (cSucc c), he]
                    have := congrArg (pos i0) this
                    rw [BJCompLemma5.pos_cPred_self hL i0] at this; omega
                  rw [pos_cSucc_of_ne (base := i0) hne_s2, hp_ul, BJCompLemma5.pos_cPred_self hL i0]; omega)
                exact he ▸ hmax.1.2.2 (cSucc c)
              obtain ⟨hp_ci, hmid_ci⟩ := exists_HPath hcyc hconn hdisj hnext.att_a hi0_next.att_a hc_i0
              let s : G.Walk (cyc (cSucc i0)) (cyc c) := cycSegWalk hmax.1 (cSucc i0) c
              let P : G.Walk (cyc i0) (cyc c) :=
                Walk.cons (huniv (cSucc c) hne_sc) (Walk.cons h_ul_wl (Walk.cons hadj.symm s))
              have hs_len : s.length = L - 4 := by
                rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 (cSucc i0) c (by omega), hp_u0]; omega
              have hP_len : P.length = L - 1 := by
                dsimp only [P]; simp only [Walk.length_cons]; omega
              have hQ_len : 2 ≤ hp_ci.p.length := by
                obtain ⟨z, hz, hzc, hzi, _⟩ := hmid_ci
                have hsub : ({cyc c, cyc i0, z} : Finset V) ⊆ hp_ci.p.support.toFinset := by
                  intro w' hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
                  rw [List.mem_toFinset]
                  rcases hw' with rfl | rfl | rfl
                  · exact Walk.start_mem_support _
                  · exact Walk.end_mem_support _
                  · exact hz
                have hcard3 : ({cyc c, cyc i0, z} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hc_i0, hzc.symm]),
                      Finset.card_insert_of_notMem (by simp [hzi.symm]), Finset.card_singleton]
                have hle : 3 ≤ hp_ci.p.support.length :=
                  calc 3 = ({cyc c, cyc i0, z} : Finset V).card := hcard3.symm
                    _ ≤ hp_ci.p.support.toFinset.card := Finset.card_le_card hsub
                    _ ≤ hp_ci.p.support.length := List.toFinset_card_le _
                have := hp_ci.p.length_support; omega
              have hpos_iter : ∀ (x : Fin L) (k : ℕ), pos i0 x + k < L → pos i0 (next^[k] x) = pos i0 x + k := by
                intro x k; induction k with
                | zero => intro _; simp
                | succ k ih =>
                  intro hlt; rw [Function.iterate_succ_apply']
                  have hprev := ih (by omega)
                  have hne_i : next (next^[k] x) ≠ i0 := fun he => by
                    have : next^[k] x = cPred i0 := by
                      have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
                    have := congrArg (pos i0) this
                    have := BJCompLemma5.pos_cPred_self hL i0; omega
                  rw [show next (next^[k] x) = cSucc (next^[k] x) from (cSucc_eq_next _).symm,
                      pos_cSucc_of_ne (base := i0) hne_i, hprev]; omega
              have hs_sup : ∀ z ∈ s.support, ∃ k : Fin L, cyc k = z ∧ 1 ≤ pos i0 k ∧ pos i0 k ≤ L - 3 := by
                intro z hz; rw [cycSegWalk_support] at hz
                obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
                have hfd : fdist (cSucc i0) c = L - 4 := by
                  rw [fdist_eq_sub_of_pos_le i0 (cSucc i0) c (by omega), hp_u0]; omega
                have hm_le : m ≤ L - 4 := by have := List.mem_range.mp hm_lt; omega
                have hpk := hpos_iter (cSucc i0) m (by omega)
                exact ⟨next^[m] (cSucc i0), rfl, by omega, by omega⟩
              have hP_path : P.IsPath := by
                rw [Walk.isPath_def]; dsimp only [P]; simp only [Walk.support_cons]
                refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
                  List.nodup_cons.mpr ⟨?_, (cycSegWalk_isPath hmax.1 (cSucc i0) c).support_nodup⟩⟩⟩
                · simp only [List.mem_cons, not_or]
                  refine ⟨hcyc.ne hne_sc.symm, hcyc.ne (fun he => by
                    have := congrArg (pos i0) he
                    rw [pos_self, BJCompLemma5.pos_cPred_self hL i0] at this; omega),
                    fun hm => by
                      obtain ⟨k, hk, hge, _⟩ := hs_sup _ hm
                      have hp : pos i0 k = pos i0 i0 := congrArg (pos i0) (hcyc hk)
                      rw [pos_self] at hp; omega⟩
                · simp only [List.mem_cons, not_or]
                  refine ⟨hcyc.ne (fun he => by
                    have := congrArg (pos i0) he
                    rw [hp_ul, BJCompLemma5.pos_cPred_self hL i0] at this; omega),
                    fun hm => by
                      obtain ⟨k, hk, _, hle⟩ := hs_sup _ hm
                      have hp : pos i0 k = pos i0 (cSucc c) := congrArg (pos i0) (hcyc hk); omega⟩
                · intro hm
                  obtain ⟨k, hk, _, hle⟩ := hs_sup _ hm
                  have hp : pos i0 k = pos i0 (cPred i0) := congrArg (pos i0) (hcyc hk)
                  rw [BJCompLemma5.pos_cPred_self hL i0] at hp; omega
              have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
                intro z hz hzH
                dsimp only [P] at hz; simp only [Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | rfl | rfl | hs
                · exact hdisj _ hzH i0 rfl
                · exact hdisj _ hzH (cSucc c) rfl
                · exact hdisj _ hzH (cPred i0) rfl
                · obtain ⟨k, rfl, _⟩ := hs_sup z hs; exact hdisj _ hzH k rfl
              have hdisj_PQ : P.support.tail.Disjoint hp_ci.p.support.tail := by
                intro z hzP hzQ
                have hQm : z ∈ hp_ci.p.support := List.mem_of_mem_tail hzQ
                by_cases hzc : z = cyc c
                · subst hzc; exact start_not_mem_tail hp_ci.isPath hzQ
                · by_cases hzi : z = cyc i0
                  · subst hzi; exact start_not_mem_tail hP_path hzP
                  · exact hP_not_H z (List.mem_of_mem_tail hzP) (hp_ci.interior_H z hQm hzc hzi)
              exact false_of_two_paths' hmax hP_path hp_ci.isPath hdisj_PQ
                (by omega) (by change 2 ≤ hp_ci.p.length at hQ_len; omega)
                (by change 2 ≤ hp_ci.p.length at hQ_len; omega)
          · exfalso
            have hpos_c_gt1 : 1 < pos i0 c := by
              have hle := hi0_next.min hnext.att_a hc_i0
              change fdist i0 a1 ≤ pos i0 c at hle; omega
            have hpos_ord : pos i0 c < pos i0 c' := by
              by_contra hge
              have hgt : pos i0 c' < pos i0 c := by
                have hne' : pos i0 c ≠ pos i0 c' := fun he => hnext.ne (pos_injective i0 he)
                omega
              have hle := hnext.min hi0_next.att_a (Ne.symm hc_i0)
              have hsum := fdist_add_fdist_eq (i := i0) (j := c) (Ne.symm hc_i0)
              have hfd_w := fdist_eq_wrap_of_pos_gt i0 c c' hgt
              change pos i0 c + fdist c i0 = L at hsum
              have : 1 ≤ pos i0 c' := by
                by_contra h0; exact hc'_i0 (pos_injective i0 (by rw [pos_self]; omega))
              omega
            by_cases hfd2 : fdist c c' = 2
            · have heq : cSucc c = cPred c' := pos_injective i0 (by
                have hne_sc : cSucc c ≠ i0 := fun he => by
                  have : c = cPred i0 := by rw [← cPred_cSucc c, he]
                  have := congrArg (pos i0) this
                  have := BJCompLemma5.pos_cPred_self hL i0
                  have := pos_lt i0 c'; omega
                have hfd_eq := fdist_eq_sub_of_pos_le i0 c c' (le_of_lt hpos_ord)
                rw [pos_cSucc_of_ne (base := i0) hne_sc, pos_cPred_of_ne (base := i0) (Ne.symm hc'_i0)]; omega)
              exact hU_indep (mem_USucc.mpr ⟨i0, hi0_next.att_a, rfl⟩)
                (mem_USucc.mpr ⟨c, hnext.att_a, congrArg cyc heq⟩) (G.ne_of_adj hadj) hadj
            · have hfd3 : fdist c c' = 3 := by omega
              have hne_uw : cSucc i0 ≠ cPred c' := fun he => by
                have hp : pos i0 (cSucc i0) = pos i0 (cPred c') := congrArg (pos i0) he
                have := pos_cPred_of_ne (base := i0) (Ne.symm hc'_i0); omega
              let B : Arc G cyc H (cyc (cSucc i0)) (cyc (cPred c')) :=
                { p := Walk.cons hadj Walk.nil
                  isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hcyc.ne hne_uw])
                  interior := fun z hz h1 h2 => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl <;> [exact absurd rfl h1; exact absurd rfl h2] }
              exact (cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv hnext.att_a hnext.att_b
                hc_i0 hc'_i0 hfd3 hpos_ord hpos_c_gt1).false B
      · have h4 := hkin.1
        have h3 := hshort c c' hnext
        omega
    · exact absurd hadj (cone_short_seg0_u0_no_off_nbr hmax hconn hdisj hHno hHne
        hr3 halpha hshort huniv hi0_next hseg0 hyC hyH)

end ProofGen.Conjecture199.BJLemmaVConeShortIsoMulti
