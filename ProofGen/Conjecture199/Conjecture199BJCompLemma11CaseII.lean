import ProofGen.Conjecture199.Conjecture199BJCompLemma11CaseI
import ProofGen.Conjecture199.Conjecture199BJCompLemma11
import ProofGen.Conjecture199.Conjecture199BJCompLemma14

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 11, Case II propagation (Module #77)

The propagation half of Lemma 11 Case II: starting from an edge `x^+ u_d`
(`x` the maximal arc target of `u_a` on `C(c,d]`, `x ≠ d`, `x ≠ w_d`), iterated
application of Lemma 2(1) shows every vertex of `C[x^+, w_d]` is adjacent to
`u_d`, in particular `w_d = cyc (cPred d)` is adjacent to `u_d`.

The base adjacency `x^+ u_d` is taken as an explicit hypothesis: in the paper
it comes from Lemma 2(1) applied to the independence-bound adjacency of `x^+`,
whose side condition `cSucc k ≠ x` degenerates when `x = u_c`.  The first-vertex
`q` argument concluding Case II is not in this module.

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

namespace ProofGen.Conjecture199.BJCompLemma11CaseII

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma11
open ProofGen.Conjecture199.BJCompLemma14
open ProofGen.Conjecture199.BJCompLemma11CaseI
open ProofGen.Conjecture199.BJCompAlphaKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Forward propagation step for Lemma 11 Case II: if `t` (past `u_c`) in the
segment `C(c,d)` is adjacent to `u_d`, so is `t^+`. -/
theorem adj_succ_of_adj_us {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d t : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (ht0 : pos a c + 1 < pos a t) (ht1 : pos a t < pos a d)
    (ht2 : pos a t + 1 < pos a d)
    (hadj_t : G.Adj (cyc t) (cyc (cSucc d))) :
    G.Adj (cyc (cSucc t)) (cyc (cSucc d)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  -- helper: base-`a` position inequalities give membership in the open segment
  have onOpen_of_pos : ∀ {s : Fin L}, pos a c < pos a s → pos a s < pos a d →
      OnOpen c d s := by
    intro s hs1 hs2
    have e1 : pos a s = pos a c + fdist c s :=
      pos_eq_add_fdist_of_le (le_of_lt hs1)
    have e2 : pos a d = pos a c + fdist c d :=
      pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
    exact ⟨by omega, by omega⟩
  have hOn_t : OnOpen c d t := onOpen_of_pos (by omega) ht1
  have ht_ne_a : t ≠ a := by
    intro hEq
    rw [hEq, pos_self] at ht0
    omega
  have hcsucc_t_ne_a : cSucc t ≠ a := by
    intro hEq
    have ht_eq : t = cPred a := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hpos : pos a t = L - 1 := by
      rw [ht_eq]
      exact pos_cPred_self hmax.1.1 a
    have hlt := pos_lt a d
    omega
  have hpos_succ_t : pos a (cSucc t) = pos a t + 1 :=
    pos_cSucc_of_ne (base := a) (a := t) hcsucc_t_ne_a
  have hOn_succ_t : OnOpen c d (cSucc t) := onOpen_of_pos (by omega) (by omega)
  have hpos_succ_d : pos a (cSucc d) = pos a d + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hd_att).1
  -- independence adjacency for `t^+`
  obtain ⟨h0, hh0H, _⟩ := hd_att
  have h0_notin : h0 ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨i, _, hEq⟩ := hm
    exact hdisj h0 hh0H (cSucc i) hEq.symm
  have hx_notin : cyc (cSucc t) ∉ insert h0 (USucc G cyc H) := by
    intro hm
    rw [Finset.mem_insert] at hm
    rcases hm with h1 | h1
    · exact hdisj h0 hh0H (cSucc t) h1.symm
    · rw [mem_USucc] at h1
      obtain ⟨j, hj, hEq⟩ := h1
      have hjt : j = t := cSucc_injective (hcyc hEq)
      subst hjt
      exact hcd.not_att_of_onOpen hOn_t hj
  have hcardS : (insert h0 (USucc G cyc H)).card = (AttSet G cyc H).card + 1 := by
    rw [Finset.card_insert_of_notMem h0_notin, card_USucc_eq_AttSet hcyc]
  obtain ⟨z, hzS, hadj2⟩ := exists_adj_of_alphaLe_of_notMem_of_indep halpha
    (comp_S1_indep hmax hconn hdisj hh0H) hcardS hx_notin
  rw [Finset.mem_insert] at hzS
  rcases hzS with hz_eq | hzU
  · rw [hz_eq] at hadj2
    exact (hcd.not_att_of_onOpen hOn_succ_t ⟨h0, hh0H, hadj2⟩).elim
  · rw [mem_USucc] at hzU
    obtain ⟨j, hj_att, hl_eq⟩ := hzU
    rw [← hl_eq] at hadj2
    by_cases hj_eq : j = d
    · subst hj_eq
      exact hadj2
    · exfalso
      -- Lemma 2(1) positioning, then contradiction
      have h_i1j1 : cSucc d ≠ t := by
        intro hEq
        have hp := congrArg (pos a) hEq
        omega
      have h_j1i2 : cSucc d ≠ cSucc t := by
        intro hEq
        have hp := congrArg (pos a) hEq
        omega
      have h_i1j2 : cSucc j ≠ t := by
        intro hEq
        have hj_eq2 : j = cPred t := by
          have h := congrArg cPred hEq
          simpa [cPred_cSucc] using h
        have hpos_j : pos a j = pos a t - 1 := by
          rw [hj_eq2]
          exact pos_cPred_of_ne (base := a) (a := t) (Ne.symm ht_ne_a)
        have hOn_j : OnOpen c d j := onOpen_of_pos (by omega) (by omega)
        exact hcd.not_att_of_onOpen hOn_j hj_att
      have h_j2i2 : cSucc j ≠ cSucc t := by
        intro hEq
        have hjt : j = t := cSucc_injective hEq
        subst hjt
        exact hcd.not_att_of_onOpen hOn_t hj_att
      have h_j12 : cSucc d ≠ cSucc j := by
        intro hEq
        exact hj_eq (cSucc_injective hEq).symm
      have hOn2 : OnOpen (cSucc t) (cSucc d) (cSucc j) :=
        lemma2_UU hmax hconn hdisj rfl ⟨d, hda.att_a, rfl⟩ ⟨j, hj_att, rfl⟩
          h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 (Arc.of_adj hadj_t) (Arc.of_adj hadj2)
      have hpos_succ_j : pos a (cSucc j) = pos a j + 1 :=
        (pos_cSucc_att hmax hconn hdisj ha_att hj_att).1
      have hle_cd : pos a (cSucc t) ≤ pos a (cSucc d) := by omega
      have hfd2 : fdist (cSucc t) (cSucc d) =
          pos a (cSucc d) - pos a (cSucc t) := by
        have h := pos_eq_add_fdist_of_le hle_cd
        omega
      have hle_cj : pos a (cSucc t) ≤ pos a (cSucc j) := by
        by_contra hlt
        push_neg at hlt
        have hwrap : fdist (cSucc t) (cSucc j) =
            L - pos a (cSucc t) + pos a (cSucc j) :=
          fdist_eq_wrap_of_pos_gt a (cSucc t) (cSucc j) hlt
        have hltL : pos a (cSucc d) < L := pos_lt a (cSucc d)
        have h2 := hOn2.2
        omega
      have hfd1 : fdist (cSucc t) (cSucc j) =
          pos a (cSucc j) - pos a (cSucc t) := by
        have h := pos_eq_add_fdist_of_le hle_cj
        omega
      have hOn21 := hOn2.1
      have hOn22 := hOn2.2
      have hOn_j : OnOpen c d j := onOpen_of_pos (by omega) (by omega)
      exact hcd.not_att_of_onOpen hOn_j hj_att

/-- **Propagation for Lemma 11 Case II:** from the base adjacency `x^+ u_d`,
every vertex of `C[x^+, w_d]` is adjacent to `u_d`; in particular
`w_d = cyc (cPred d)` is adjacent to `u_d`. -/
theorem adj_on_segment_to_us {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos a c < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d))) :
    G.Adj (cyc (cPred d)) (cyc (cSucc d)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have hpos_succ_x : pos a (cSucc x) = pos a x + 1 := by
    have hcx_ne_a : cSucc x ≠ a := by
      intro hEq
      have hx_eq : x = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      have hpos : pos a x = L - 1 := by
        rw [hx_eq]
        exact pos_cPred_self hmax.1.1 a
      have hpos_pd : pos a (cPred d) = pos a d - 1 :=
        pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
      have hlt := pos_lt a d
      omega
    exact pos_cSucc_of_ne (base := a) (a := x) hcx_ne_a
  have hpos_pd : pos a (cPred d) = pos a d - 1 :=
    pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
  have key : ∀ k : ℕ, ∀ t : Fin L, pos a t = pos a (cSucc x) + k →
      pos a t ≤ pos a (cPred d) → G.Adj (cyc t) (cyc (cSucc d)) := by
    intro k
    induction k with
    | zero =>
        intro t ht _
        have ht_eq : t = cSucc x :=
          pos_injective a (by omega)
        rw [ht_eq]
        exact hbase
    | succ k ih =>
        intro t ht ht2
        have ht_ne_a : t ≠ a := by
          intro hEq
          rw [hEq, pos_self] at ht
          omega
        have hpred : pos a (cPred t) = pos a (cSucc x) + k := by
          have h1 : pos a (cPred t) = pos a t - 1 :=
            pos_cPred_of_ne (base := a) (a := t) (Ne.symm ht_ne_a)
          omega
        have hadj_pred := ih (cPred t) hpred (by omega)
        have hstep := adj_succ_of_adj_us hmax hconn hdisj hcd hda halpha
          (t := cPred t) (by omega) (by omega) (by omega) hadj_pred
        rwa [cSucc_cPred] at hstep
  exact key (pos a (cPred d) - pos a (cSucc x)) (cPred d) (by omega) (le_refl _)

/-- `∀`-form propagation: every vertex of `C[x^+, w_d]` is adjacent to `u_d`. -/
theorem adj_all_on_segment_to_us {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos a c < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d)))
    {t : Fin L} (ht1 : pos a (cSucc x) ≤ pos a t) (ht2 : pos a t ≤ pos a (cPred d)) :
    G.Adj (cyc t) (cyc (cSucc d)) := by
  classical
  have hpos_succ_x : pos a (cSucc x) = pos a x + 1 := by
    have hcx_ne_a : cSucc x ≠ a := by
      intro hEq
      have hx_eq : x = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      have hpos : pos a x = L - 1 := by
        rw [hx_eq]
        exact pos_cPred_self hmax.1.1 a
      have hpos_pd : pos a (cPred d) = pos a d - 1 :=
        pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
      have hlt := pos_lt a d
      omega
    exact pos_cSucc_of_ne (base := a) (a := x) hcx_ne_a
  have hpos_pd : pos a (cPred d) = pos a d - 1 :=
    pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
  have key : ∀ k : ℕ, ∀ t : Fin L, pos a t = pos a (cSucc x) + k →
      pos a t ≤ pos a (cPred d) → G.Adj (cyc t) (cyc (cSucc d)) := by
    intro k
    induction k with
    | zero =>
        intro t ht _
        have ht_eq : t = cSucc x :=
          pos_injective a (by omega)
        rw [ht_eq]
        exact hbase
    | succ k ih =>
        intro t ht ht2
        have ht_ne_a : t ≠ a := by
          intro hEq
          rw [hEq, pos_self] at ht
          omega
        have hpred : pos a (cPred t) = pos a (cSucc x) + k := by
          have h1 : pos a (cPred t) = pos a t - 1 :=
            pos_cPred_of_ne (base := a) (a := t) (Ne.symm ht_ne_a)
          omega
        have hadj_pred := ih (cPred t) hpred (by omega)
        have hstep := adj_succ_of_adj_us hmax hconn hdisj hcd hda halpha
          (t := cPred t) (by omega) (by omega) (by omega) hadj_pred
        rwa [cSucc_cPred] at hstep
  exact key (pos a t - pos a (cSucc x)) t (by omega) ht2

/-- **First non-neighbour selection:** on the open segment `L_r = C(d,a)` there
is a first vertex `q` (in forward distance from `d`) not adjacent to
`w_d = cyc (cPred d)`; every earlier vertex of the segment is adjacent to it. -/
theorem exists_first_nonadj_w {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a d : Fin L} (hda : IsNextAtt G cyc H d a) :
    ∃ q : Fin L, OnOpen d a q ∧ ¬ G.Adj (cyc q) (cyc (cPred d)) ∧
      ∀ t : Fin L, OnOpen d a t → fdist d t < fdist d q →
        G.Adj (cyc t) (cyc (cPred d)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hge2 : 2 ≤ fdist d a := hda.fdist_ge_two hmax hconn hdisj
  have hOn_w : OnOpen d a (cPred a) := by
    have h1 : fdist d (cPred a) = fdist d a - 1 :=
      pos_cPred_of_ne (base := d) (a := a) hda.ne
    exact ⟨by omega, by omega⟩
  have hnotadj_w : ¬ G.Adj (cyc (cPred a)) (cyc (cPred d)) := by
    intro hadj
    exact no_arc_WPred_distinct hmax hconn hdisj (Ne.symm hda.ne) hda.att_b
      hda.att_a (Arc.of_adj hadj)
  set S : Finset (Fin L) := Finset.univ.filter
    (fun t => OnOpen d a t ∧ ¬ G.Adj (cyc t) (cyc (cPred d))) with hSdef
  have hS_nonempty : S.Nonempty :=
    ⟨cPred a, by simp [hSdef, hOn_w, hnotadj_w]⟩
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image S (fun t => fdist d t) hS_nonempty
  have hq_props : OnOpen d a q ∧ ¬ G.Adj (cyc q) (cyc (cPred d)) := by
    have h := hqS
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  refine ⟨q, hq_props.1, hq_props.2, ?_⟩
  intro t htOn htlt
  by_contra hnotadj
  have htS : t ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨htOn, hnotadj⟩
  have hle := hqmin t htS
  omega

set_option maxHeartbeats 800000 in
/-- **`w_d` is not adjacent to `U \ {u_d}`** (in the case `fdist c d ≥ 4`):
the predecessor step of Lemma 2(1) propagates the non-adjacency from
`C[x^+, w_d]`; the endpoint subcase `x = w_d^-` uses Lemma 2(1) with `B.symm`
and maximality of `x`. -/
theorem not_adj_w_us_of_ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x j : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos a c < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hfdist4 : 4 ≤ fdist c d)
    (hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d)))
    (hB : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x)
    (hj_att : AttIdx G cyc H j) (hjd : j ≠ d) :
    ¬ G.Adj (cyc (cPred d)) (cyc (cSucc j)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have onOpen_of_pos : ∀ {s : Fin L}, pos a c < pos a s → pos a s < pos a d →
      OnOpen c d s := by
    intro s hs1 hs2
    have e1 : pos a s = pos a c + fdist c s :=
      pos_eq_add_fdist_of_le (le_of_lt hs1)
    have e2 : pos a d = pos a c + fdist c d :=
      pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
    exact ⟨by omega, by omega⟩
  have hpos_succ_d : pos a (cSucc d) = pos a d + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hd_att).1
  have hpos_succ_j : pos a (cSucc j) = pos a j + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hj_att).1
  have hpos_succ_a : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_aa : pos a a = 0 := pos_self a
  have hpos_pd : pos a (cPred d) = pos a d - 1 :=
    pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
  have hpos_pd2 : pos a (cPred (cPred d)) = pos a d - 2 := by
    have hne : cPred d ≠ a := by
      intro hEq
      have h1 : pos a (cPred d) = 0 := by rw [hEq, pos_self]
      omega
    have h := pos_cPred_of_ne (base := a) (a := cPred d) (Ne.symm hne)
    omega
  have hpos_d_eq : pos a d = pos a c + fdist c d :=
    pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
  have hpos_d_pos : 0 < pos a d := pos_lt_pos_of_ne (Ne.symm hda.ne)
  have hpos_succ_x : pos a (cSucc x) = pos a x + 1 := by
    have hcx_ne_a : cSucc x ≠ a := by
      intro hEq
      have hx_eq : x = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      have hpos : pos a x = L - 1 := by
        rw [hx_eq]
        exact pos_cPred_self hL a
      have hlt := pos_lt a d
      omega
    exact pos_cSucc_of_ne (base := a) (a := x) hcx_ne_a
  intro hadj
  -- common side condition: `j` cannot lie three steps before `d`
  have hOn_j_of : pos a j = pos a d - 3 → False := by
    intro hs
    have hOn : OnOpen c d j := onOpen_of_pos (by omega) (by omega)
    exact hcd.not_att_of_onOpen hOn hj_att
  by_cases hxwp : x = cPred (cPred d)
  · -- Case `x = w_d^-`: Lemma 2(1) with `B.symm`, plus maximality for `j = a`
    have hpos_x_wp : pos a x = pos a d - 2 := by
      rw [hxwp]
      exact hpos_pd2
    by_cases hja : j = a
    · subst hja
      have hle := hmax_x (cPred d) (by omega) (by omega)
        ⟨(Arc.of_adj hadj).symm⟩
      omega
    · have h_i1j1 : cSucc a ≠ x := by
        intro hEq
        have hp := congrArg (pos a) hEq
        omega
      have h_j1i2 : cSucc a ≠ cSucc x := by
        intro hEq
        have hax : a = x := cSucc_injective hEq
        have h1 : pos a x = 0 := by rw [← hax, pos_self]
        omega
      have h_i1j2 : cSucc j ≠ x := by
        intro hEq
        have hj_eq : j = cPred x := by
          have h := congrArg cPred hEq
          simpa [cPred_cSucc] using h
        apply hOn_j_of
        rw [hj_eq]
        have h1 : pos a (cPred x) = pos a x - 1 := by
          have hx_ne_a : x ≠ a := by
            intro hEq2
            rw [hEq2, pos_self] at hx1
            omega
          exact pos_cPred_of_ne (base := a) (a := x) (Ne.symm hx_ne_a)
        omega
      have h_j2i2 : cSucc j ≠ cSucc x := by
        intro hEq
        have hjx : j = x := cSucc_injective hEq
        subst hjx
        exact hcd.not_att_of_onOpen (onOpen_of_pos hx1 (by omega)) hj_att
      have h_j12 : cSucc a ≠ cSucc j := by
        intro hEq
        exact hja (cSucc_injective hEq).symm
      have hadj' : G.Adj (cyc (cSucc x)) (cyc (cSucc j)) := by
        rw [hxwp, cSucc_cPred]
        exact hadj
      have hOn2 : OnOpen (cSucc x) (cSucc a) (cSucc j) :=
        lemma2_UU hmax hconn hdisj rfl ⟨a, ha_att, rfl⟩ ⟨j, hj_att, rfl⟩
          h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 hB.symm (Arc.of_adj hadj')
      -- position contradiction: `cSucc j` is not on the open arc `(x^+, u_a)`
      have hcsx_eq : cSucc x = cPred d := by rw [hxwp, cSucc_cPred]
      have hfd_cd : fdist (cSucc x) (cSucc a) =
          L - pos a (cSucc x) + pos a (cSucc a) :=
        fdist_eq_wrap_of_pos_gt a (cSucc x) (cSucc a) (by
          rw [hpos_succ_a]; omega)
      have hltL : pos a (cSucc x) < L := pos_lt a (cSucc x)
      by_cases hge : pos a (cSucc x) ≤ pos a (cSucc j)
      · have hfd_cj : fdist (cSucc x) (cSucc j) =
            pos a (cSucc j) - pos a (cSucc x) := by
          have h := pos_eq_add_fdist_of_le hge
          omega
        have hOn21 := hOn2.1
        have hle1 : pos a (cSucc j) ≤ pos a (cSucc d) := by
          by_contra hlt
          push_neg at hlt
          have h1 : pos a j ≤ pos a d := pos_att_le_d hda hj_att
          omega
        have hne1 : pos a (cSucc j) ≠ pos a (cSucc d) := by
          intro hEq
          exact hjd (cSucc_injective (pos_injective a hEq))
        have hOn_j : OnOpen c d j := onOpen_of_pos (by omega) (by omega)
        exact hcd.not_att_of_onOpen hOn_j hj_att
      · push_neg at hge
        have hwrap : fdist (cSucc x) (cSucc j) =
            L - pos a (cSucc x) + pos a (cSucc j) :=
          fdist_eq_wrap_of_pos_gt a (cSucc x) (cSucc j) hge
        have h2 := hOn2.2
        have hjpa : cSucc j = a := by
          apply pos_injective a
          omega
        have hj_eq : j = cPred a := by
          have h := congrArg cPred hjpa
          simpa [cPred_cSucc] using h
        subst hj_eq
        exact false_of_att_consec hmax hconn hdisj hj_att (by
          rw [cSucc_cPred]; exact ha_att)
  · -- Case `x ≠ w_d^-`: predecessor step of Lemma 2(1)
    have hxwp_pos : pos a x ≠ pos a d - 2 := by
      intro hpos
      exact hxwp (pos_injective a (hpos.trans hpos_pd2.symm))
    have hadj_pred : G.Adj (cyc (cPred (cPred d))) (cyc (cSucc d)) :=
      adj_all_on_segment_to_us hmax hconn hdisj hcd hda halpha hx1 hx2 hbase
        (t := cPred (cPred d)) (by omega) (by omega)
    have h_i1j1 : cSucc d ≠ cPred (cPred d) := by
      intro hEq
      have hp := congrArg (pos a) hEq
      omega
    have h_j1i2 : cSucc d ≠ cPred d := by
      intro hEq
      have hp := congrArg (pos a) hEq
      omega
    have h_i1j2 : cSucc j ≠ cPred (cPred d) := by
      intro hEq
      have hj_eq : j = cPred (cPred (cPred d)) := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      apply hOn_j_of
      rw [hj_eq]
      have h1 : pos a (cPred (cPred (cPred d))) = pos a d - 3 := by
        have hne1 : cPred (cPred d) ≠ a := by
          intro hEq2
          have hh : pos a (cPred (cPred d)) = 0 := by rw [hEq2, pos_self]
          omega
        have hh := pos_cPred_of_ne (base := a) (a := cPred (cPred d)) (Ne.symm hne1)
        omega
      exact h1
    have h_j2i2 : cSucc j ≠ cPred d := by
      intro hEq
      have hj_eq : j = cPred (cPred d) := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      subst hj_eq
      exact hcd.not_att_of_onOpen (onOpen_of_pos (by omega) (by omega)) hj_att
    have h_j12 : cSucc d ≠ cSucc j := by
      intro hEq
      exact hjd (cSucc_injective hEq).symm
    have hOn2 : OnOpen (cPred d) (cSucc d) (cSucc j) :=
      lemma2_UU hmax hconn hdisj (cSucc_cPred (cPred d)).symm ⟨d, hda.att_a, rfl⟩
        ⟨j, hj_att, rfl⟩ h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12
        (Arc.of_adj hadj_pred) (Arc.of_adj hadj)
    have hfd_d : fdist (cPred d) (cSucc d) = 2 := by
      have h := fdist_eq_sub_of_pos_le a (cPred d) (cSucc d) (by omega)
      omega
    have h1 := hOn2.1
    have h2 := hOn2.2
    have hf1 : fdist (cPred d) (cSucc j) = 1 := by omega
    have htarget : cSucc j = d := by
      have h := next_iter_fdist (cPred d) (cSucc j)
      rw [hf1] at h
      have h1' : (ProofGen.Conjecture199.next^[1]) (cPred d) = cSucc (cPred d) := by
        rw [Function.iterate_one, cSucc_eq_next]
      rw [h1', cSucc_cPred] at h
      exact h.symm
    have hj_eq : j = cPred d := by
      have h := congrArg cPred htarget
      simpa [cPred_cSucc] using h
    subst hj_eq
    exact false_of_att_consec hmax hconn hdisj hj_att (by
      rw [cSucc_cPred]; exact hda.att_a)

/-- **`q` is not adjacent to `U \ {u_d}`:** the first vertex of `L_r` not
adjacent to `w_d` is nonadjacent to every other successor `u_j`, by Lemma 2(3)
applied to the edge `q^- w_d`, plus the distance bound `fdist d a ≤ L - 4`
(valid since there are at least three segments). -/
theorem not_adj_q_us_of_ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d q j : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (hfdist4 : 4 ≤ fdist c d)
    (hqOn : OnOpen d a q) (hq_notadj : ¬ G.Adj (cyc q) (cyc (cPred d)))
    (hqfirst : ∀ t : Fin L, OnOpen d a t → fdist d t < fdist d q →
      G.Adj (cyc t) (cyc (cPred d)))
    (hw_adj : G.Adj (cyc (cPred d)) (cyc (cSucc d)))
    (hj_att : AttIdx G cyc H j) (hjd : j ≠ d) :
    ¬ G.Adj (cyc q) (cyc (cSucc j)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hc_att : AttIdx G cyc H c := hcd.att_a
  intro hadj
  -- basic facts about `q`
  have hq_ne_d : q ≠ d := by
    intro hEq
    have h1 := hqOn.1
    rw [hEq, fdist_eq_zero_iff.mpr rfl] at h1
    exact Nat.lt_irrefl 0 h1
  have hq_ne_succ_d : q ≠ cSucc d := by
    intro hEq
    subst hEq
    exact hq_notadj hw_adj.symm
  have hfdist_dq : 2 ≤ fdist d q := by
    have hpos : 0 < fdist d q := hqOn.1
    by_contra hlt
    push_neg at hlt
    have h1 : fdist d q = 1 := by omega
    have h2 : q = cSucc d := by
      have h := next_iter_fdist d q
      rw [h1] at h
      rw [Function.iterate_one, ← cSucc_eq_next] at h
      exact h.symm
    exact hq_ne_succ_d h2
  have hposd_w : pos d (cPred d) = L - 1 := by
    have h := fdist_cSucc_self hL (cPred d)
    rwa [cSucc_cPred] at h
  have hposd_predq : pos d (cPred q) = fdist d q - 1 :=
    pos_cPred_of_ne (base := d) (a := q) (Ne.symm hq_ne_d)
  have hfd_predq : fdist d (cPred q) = fdist d q - 1 := hposd_predq
  have hq1 := hqOn.1
  have hq2 := hqOn.2
  have hOn_pred_q : OnOpen d a (cPred q) := by
    exact ⟨by omega, by omega⟩
  have hadj_pred_q : G.Adj (cyc (cPred q)) (cyc (cPred d)) :=
    hqfirst (cPred q) hOn_pred_q (by omega)
  have hj_ne_cpredd : j ≠ cPred d := by
    intro hEq
    subst hEq
    exact false_of_att_consec hmax hconn hdisj hj_att (by
      rw [cSucc_cPred]; exact hda.att_a)
  -- Lemma 2(3) side conditions
  have h_i1j1 : cPred d ≠ cPred q := by
    intro hEq
    have hqd : q = d := by
      have h := congrArg cSucc hEq
      simpa [cSucc_cPred] using h.symm
    exact hq_ne_d hqd
  have h_j1i2 : cPred d ≠ q := by
    intro hEq
    have hfd : fdist d q = L - 1 := by
      rw [← hEq]
      exact hposd_w
    have hlt : fdist d a < L := fdist_lt d a
    have h2 := hqOn.2
    omega
  have h_i1j2 : cSucc j ≠ cPred q := by
    intro hEq
    have hj_eq : j = cPred (cPred q) := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hfd_j : fdist d j = fdist d q - 2 := by
      have hne1 : cPred q ≠ d := by
        intro hEq2
        have hh : fdist d (cPred q) = 0 := by
          rw [hEq2, fdist_eq_zero_iff.mpr rfl]
        omega
      have h1 : fdist d (cPred (cPred q)) = fdist d (cPred q) - 1 :=
        pos_cPred_of_ne (base := d) (a := cPred q) (Ne.symm hne1)
      rw [hj_eq]
      omega
    by_cases hf2 : fdist d q = 2
    · have h0 : fdist d j = 0 := by omega
      exact hjd (fdist_eq_zero_iff.mp h0).symm
    · have hOn_j : OnOpen d a j := ⟨by omega, by omega⟩
      exact hda.not_att_of_onOpen hOn_j hj_att
  have h_j2i2 : cSucc j ≠ q := by
    intro hEq
    have hj_eq : j = cPred q := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hfd_j : fdist d j = fdist d q - 1 := by
      rw [hj_eq]
      exact hfd_predq
    have hOn_j : OnOpen d a j := ⟨by omega, by omega⟩
    exact hda.not_att_of_onOpen hOn_j hj_att
  have h_j12 : cPred d ≠ cSucc j := by
    intro hEq
    have hp : pos a (cPred d) = pos a (cSucc j) := congrArg (pos a) hEq
    have hpos_succ_j : pos a (cSucc j) = pos a j + 1 :=
      (pos_cSucc_att hmax hconn hdisj ha_att hj_att).1
    have hpos_pd : pos a (cPred d) = pos a d - 1 :=
      pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
    have hpos_d_eq : pos a d = pos a c + fdist c d :=
      pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
    have hOn_j : OnOpen c d j := by
      have e1 : pos a j = pos a c + fdist c j :=
        pos_eq_add_fdist_of_le (s := c) (by omega)
      have e2 : pos a d = pos a c + fdist c d := hpos_d_eq
      exact ⟨by omega, by omega⟩
    exact hcd.not_att_of_onOpen hOn_j hj_att
  have hOn2 : OnOpen (cPred d) (cPred q) (cSucc j) :=
    lemma2_WU hmax hconn hdisj (cSucc_cPred q).symm ⟨d, hda.att_a, rfl⟩
      ⟨j, hj_att, rfl⟩ h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12
      (Arc.of_adj hadj_pred_q) (Arc.of_adj hadj)
  -- distance bound `fdist d a ≤ L - 4`
  have hpos_d_eq : pos a d = pos a c + fdist c d :=
    pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
  have hfd_da : fdist d a = L - pos a d := by
    have h := fdist_eq_wrap_of_pos_gt a d a (by
      rw [pos_self]
      exact pos_lt_pos_of_ne (Ne.symm hda.ne))
    simpa [pos_self] using h
  have hfda_le : fdist d a ≤ L - 4 := by
    have hlt := pos_lt a d
    omega
  have hfd_wq : fdist (cPred d) (cPred q) = fdist d q := by
    have h := fdist_eq_wrap_of_pos_gt d (cPred d) (cPred q) (by
      rw [hposd_w, hposd_predq]
      have := fdist_lt d q
      omega)
    rw [hposd_w, hposd_predq] at h
    have h2 : fdist d q < L := fdist_lt d q
    omega
  -- the conclusion `OnOpen (cPred d) (cPred q) (cSucc j)` is impossible
  have hposd_succ_j : pos d (cSucc j) = fdist d j + 1 :=
    pos_cSucc_of_ne (base := d) (a := j) (by
      intro hEq
      exact hj_ne_cpredd (by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h))
  by_cases hwrap : pos d (cSucc j) < pos d (cPred d)
  · have hfd_wj : fdist (cPred d) (cSucc j) = fdist d j + 2 := by
      have h := fdist_eq_wrap_of_pos_gt d (cPred d) (cSucc j) hwrap
      rw [hposd_w] at h
      omega
    have h2 := hOn2.2
    by_cases hf0 : fdist d j = 0
    · exact hjd (fdist_eq_zero_iff.mp hf0).symm
    · have hOn_j : OnOpen d a j := ⟨by omega, by omega⟩
      exact hda.not_att_of_onOpen hOn_j hj_att
  · push_neg at hwrap
    have hpos_eq : pos d (cSucc j) = pos d (cPred d) := by
      have h1 : pos d (cSucc j) < L := pos_lt d (cSucc j)
      have h2 : pos d (cPred d) = L - 1 := hposd_w
      omega
    have hcsj_eq : cSucc j = cPred d := pos_injective d hpos_eq
    have h1 := hOn2.1
    rw [← hcsj_eq] at h1
    have h0 : fdist (cPred d) (cPred d) = 0 := fdist_eq_zero_iff.mpr rfl
    omega

/-- **Lemma 11, Case II assembly** (given the base adjacency `x^+ u_d`): the
independent set `{q, h, w_d} ∪ (U \ {u_d})` has `r + 2` vertices, contradicting
`u(G) ≤ r + 1`. -/
theorem lemma11_caseII_of_base {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx1 : pos a c < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hfdist4 : 4 ≤ fdist c d)
    (hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d)))
    (hB : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have hw_adj : G.Adj (cyc (cPred d)) (cyc (cSucc d)) :=
    adj_on_segment_to_us hmax hconn hdisj hcd hda halpha hx1 hx2 hbase
  obtain ⟨q, hqOn, hq_notadj, hqfirst⟩ :=
    exists_first_nonadj_w hmax hconn hdisj hda
  have hqOn1 := hqOn.1
  have hqOn2 := hqOn.2
  have hpos_d_eq : pos a d = pos a c + fdist c d :=
    pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
  have hfd_da : fdist d a = L - pos a d := by
    have h := fdist_eq_wrap_of_pos_gt a d a (by
      rw [pos_self]
      exact pos_lt_pos_of_ne (Ne.symm hda.ne))
    simpa [pos_self] using h
  have hfda_le : fdist d a ≤ L - 4 := by
    have hlt := pos_lt a d
    omega
  have hposd_w : pos d (cPred d) = L - 1 := by
    have h := fdist_cSucc_self hL (cPred d)
    rwa [cSucc_cPred] at h
  have hq_ne_w : q ≠ cPred d := by
    intro hEq
    have hfd : fdist d q = L - 1 := by rw [hEq]; exact hposd_w
    have h2 := hqOn.2
    omega
  obtain ⟨h0, hh0H, _⟩ := hd_att
  have h0_notin : h0 ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨i, _, hEq⟩ := hm
    exact hdisj h0 hh0H (cSucc i) hEq.symm
  have hw_notin : cyc (cPred d) ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨j, hj, hEq⟩ := hm
    have hj_eq : j = cPred (cPred d) := by
      have h1 : cyc (cSucc j) = cyc (cPred d) := hEq
      have h2 : cSucc j = cPred d := hcyc h1
      have h := congrArg cPred h2
      simpa [cPred_cSucc] using h
    have hpos_pd : pos a (cPred d) = pos a d - 1 :=
      pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
    have hpos_pd2 : pos a (cPred (cPred d)) = pos a d - 2 := by
      have hne : cPred d ≠ a := by
        intro hEq2
        have hh : pos a (cPred d) = 0 := by rw [hEq2, pos_self]
        omega
      have h := pos_cPred_of_ne (base := a) (a := cPred d) (Ne.symm hne)
      omega
    have hpos_j : pos a j = pos a d - 2 := by
      rw [hj_eq]
      exact hpos_pd2
    have hOn_j : OnOpen c d j := by
      have e1 : pos a j = pos a c + fdist c j :=
        pos_eq_add_fdist_of_le (s := c) (by omega)
      have e2 : pos a d = pos a c + fdist c d := hpos_d_eq
      exact ⟨by omega, by omega⟩
    exact hcd.not_att_of_onOpen hOn_j hj
  have hq_notin : cyc q ∉ USucc G cyc H := by
    intro hm
    rw [mem_USucc] at hm
    obtain ⟨j, hj, hEq⟩ := hm
    have hjq : j = cPred q := by
      have h2 : cSucc j = q := hcyc hEq
      have h := congrArg cPred h2
      simpa [cPred_cSucc] using h
    have hfd_j : fdist d j = fdist d q - 1 := by
      have h1 : pos d (cPred q) = fdist d q - 1 := by
        have hq_ne_d : q ≠ d := by
          intro hEq2
          have hh := hqOn.1
          rw [hEq2, fdist_eq_zero_iff.mpr rfl] at hh
          exact Nat.lt_irrefl 0 hh
        exact pos_cPred_of_ne (base := d) (a := q) (Ne.symm hq_ne_d)
      rw [hjq]
      exact h1
    have hf2 : 2 ≤ fdist d q := by
      have hne : q ≠ cSucc d := by
        intro hEq2
        rw [hEq2] at hq_notadj
        exact hq_notadj hw_adj.symm
      have hpos : 0 < fdist d q := hqOn.1
      by_contra hlt
      push_neg at hlt
      have h1 : fdist d q = 1 := by omega
      have h2 : q = cSucc d := by
        have h := next_iter_fdist d q
        rw [h1, Function.iterate_one, ← cSucc_eq_next] at h
        exact h.symm
      exact hne h2
    have hOn_j : OnOpen d a j := ⟨by omega, by omega⟩
    exact hda.not_att_of_onOpen hOn_j hj
  have hue_mem : cyc (cSucc d) ∈ USucc G cyc H := mem_USucc.mpr ⟨d, hda.att_a, rfl⟩
  have hcard_att_pos : 0 < (AttSet G cyc H).card := by
    rw [Finset.card_pos]
    exact ⟨d, mem_AttSet.mpr hda.att_a⟩
  have hcardS : (insert (cyc q) (insert h0 (insert (cyc (cPred d))
        (USucc G cyc H \ {cyc (cSucc d)})))).card =
      (AttSet G cyc H).card + 2 := by
    have h1 : (USucc G cyc H \ {cyc (cSucc d)}).card =
        (AttSet G cyc H).card - 1 := by
      simp [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hue_mem,
        card_USucc_eq_AttSet hcyc]
    rw [Finset.card_insert_of_notMem (by
        intro hm
        simp only [Finset.mem_insert, Finset.mem_sdiff] at hm
        rcases hm with h1 | h1 | h1 <;>
          first
            | exact hdisj h0 hh0H q h1.symm
            | exact hq_ne_w (hcyc h1)
            | exact hq_notin h1.1),
      Finset.card_insert_of_notMem (by
        intro hm
        rw [Finset.mem_insert] at hm
        rcases hm with h1 | h1
        · exact hdisj h0 hh0H (cPred d) h1
        · rw [Finset.mem_sdiff] at h1
          exact h0_notin h1.1),
      Finset.card_insert_of_notMem (by
        intro hm
        rw [Finset.mem_sdiff] at hm
        exact hw_notin hm.1), h1]
    omega
  obtain ⟨p, hpS, qv, hqS, hpq, hadj⟩ :=
    exists_adj_of_alphaLe_of_card_lt halpha (show (AttSet G cyc H).card + 1 <
      (insert (cyc q) (insert h0 (insert (cyc (cPred d))
        (USucc G cyc H \ {cyc (cSucc d)})))).card by omega)
  -- classify members of the finset
  have classify : ∀ {z : V}, z ∈ insert (cyc q) (insert h0 (insert (cyc (cPred d))
        (USucc G cyc H \ {cyc (cSucc d)}))) →
      z = cyc q ∨ z = h0 ∨ z = cyc (cPred d) ∨
        (∃ j : Fin L, AttIdx G cyc H j ∧ j ≠ d ∧ cyc (cSucc j) = z) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | ⟨hzU, hzne⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [mem_USucc] at hzU
      obtain ⟨j, hj, hj_eq⟩ := hzU
      refine Or.inr (Or.inr (Or.inr ⟨j, hj, ?_, hj_eq⟩))
      intro hjd
      subst hjd
      exact hzne hj_eq.symm
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hS1_indep : G.IsIndepSet
      (((insert h0 (USucc G cyc H) : Finset V) : Finset V) : Set V) :=
    comp_S1_indep hmax hconn hdisj hh0H
  rcases classify hpS with rfl | hp_h0 | hp_w | ⟨jp, hjp_att, hjp_ne, hp_eq⟩ <;>
    rcases classify hqS with rfl | hq_h0 | hq_w | ⟨jq, hjq_att, hjq_ne, hq_eq⟩
  · exact absurd rfl hpq
  · rw [hq_h0] at hadj
    exact (hda.not_att_of_onOpen hqOn ⟨h0, hh0H, hadj⟩).elim
  · rw [hq_w] at hadj
    exact hq_notadj hadj
  · rw [← hq_eq] at hadj
    exact (not_adj_q_us_of_ne hmax hconn hdisj hcd hda hfdist4 hqOn hq_notadj
      hqfirst hw_adj hjq_att hjq_ne hadj).elim
  · rw [hp_h0] at hadj
    exact (hda.not_att_of_onOpen hqOn ⟨h0, hh0H, hadj.symm⟩).elim
  · exact hpq (hp_h0.trans hq_h0.symm)
  · rw [hp_h0, hq_w] at hadj
    exact false_of_att_consec hmax hconn hdisj ⟨h0, hh0H, hadj.symm⟩ (by
      rw [cSucc_cPred]; exact hda.att_a)
  · rw [hp_h0, ← hq_eq] at hadj hpq
    exact (hS1_indep (Finset.mem_coe.mpr (Finset.mem_insert_self h0 _))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (mem_USucc.mpr ⟨jq, hjq_att, rfl⟩))) hpq hadj).elim
  · rw [hp_w] at hadj
    exact hq_notadj hadj.symm
  · rw [hp_w, hq_h0] at hadj
    exact false_of_att_consec hmax hconn hdisj ⟨h0, hh0H, hadj⟩ (by
      rw [cSucc_cPred]; exact hda.att_a)
  · exact hpq (hp_w.trans hq_w.symm)
  · rw [hp_w, ← hq_eq] at hadj
    exact (not_adj_w_us_of_ne hmax hconn hdisj hcd hda halpha hx1 hx2 hfdist4
      hbase hB hmax_x hjq_att hjq_ne hadj).elim
  · rw [← hp_eq] at hadj
    exact (not_adj_q_us_of_ne hmax hconn hdisj hcd hda hfdist4 hqOn hq_notadj
      hqfirst hw_adj hjp_att hjp_ne hadj.symm).elim
  · rw [← hp_eq, hq_h0] at hadj hpq
    exact (hS1_indep (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (mem_USucc.mpr ⟨jp, hjp_att, rfl⟩)))
      (Finset.mem_coe.mpr (Finset.mem_insert_self h0 _)) hpq hadj).elim
  · rw [← hp_eq, hq_w] at hadj
    exact (not_adj_w_us_of_ne hmax hconn hdisj hcd hda halpha hx1 hx2 hfdist4
      hbase hB hmax_x hjp_att hjp_ne hadj.symm).elim
  · rw [← hp_eq, ← hq_eq] at hadj hpq
    exact (hU_indep (Finset.mem_coe.mpr (mem_USucc.mpr ⟨jp, hjp_att, rfl⟩))
      (Finset.mem_coe.mpr (mem_USucc.mpr ⟨jq, hjq_att, rfl⟩)) hpq hadj).elim

end ProofGen.Conjecture199.BJCompLemma11CaseII